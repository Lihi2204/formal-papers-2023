module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Yu Sang, Bin Li, Bo Ji, "A
   Worst-Case Approximate Analysis of Peak Age-of-Information Via Robust Queueing Approach",
   arXiv:2302.06719 (v1), https://arxiv.org/abs/2302.06719. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06719.SystemModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum

/-!
# Two-Source FCFS Worst-Case System Time and PAoI Upper Bound

Formalizes the two-source symmetric First-Come-First-Served (FCFS) information-update system
model, source index projections, source-specific Generalized Central Limit Theorem (GCLT)
interarrival uncertainty sets, symmetric convex minimax lower bound on merged interarrival partial
sums, and the closed-form worst-case system-time upper bound.

## Main declarations

- `Papers.arxiv_2302_06719.sourceCount`, `Papers.arxiv_2302_06719.sourceStartIdx`,
  `Papers.arxiv_2302_06719.sourceEndIdx`: source update counting and arrival-time index
  projections $b_s(k)$ and $e_s(k)$.
- `Papers.arxiv_2302_06719.twoSourceInterarrivalUncertaintySet`: source-specific GCLT
  interarrival uncertainty set $\mathcal{U}_a^s$.
- `Papers.arxiv_2302_06719.twoSource_interarrival_convex_minimax`,
  `Papers.arxiv_2302_06719.twoSource_suffix_interarrival_lower_bound`: symmetric convex minimax
  lower bound on suffix merged interarrival sums across all source splits.
- `Papers.arxiv_2302_06719.twoSourceObjective`,
  `Papers.arxiv_2302_06719.twoSourceThreshold`,
  `Papers.arxiv_2302_06719.twoSourceCandidateGrid`,
  `Papers.arxiv_2302_06719.twoSourceBound`: objective function $f(m)$, continuous derivative
  threshold $l$, half-integer candidate grid $\mathcal{D} \cap [0, n/2 - 1]$, and closed-form
  two-source worst-case system-time bound.
- `Papers.arxiv_2302_06719.twoSource_systemTime_le_bound`,
  `Papers.arxiv_2302_06719.twoSource_worstCase_le_bound`: main upper-bound theorems for
  two-source FCFS system time and worst-case system time $\hat{S}_n$.
- `Papers.arxiv_2302_06719.twoSourceObjective_raw_negHalf_counterexample`,
  `Papers.arxiv_2302_06719.twoSource_systemTime_nonvacuous_witness`: source erratum
  counterexample at $m = -1/2$ and intended-domain non-vacuity witness.

## Source correspondence

All references below are to `main.tex` (`arXiv:2302.06719v1`):
- `\label{sec:multiple}`, `\label{eq:set_multi_interarrival}` (`main.tex:624-693`): `sourceCount`,
  `sourceStartIdx`, `sourceEndIdx`, `sourceStartIdx_eq_sourceCount`, `sourceEndIdx_eq_sourceCount`,
  `twoSource_suffix_count_conservation`, `twoSourceInterarrivalUncertaintySet`.
- `\label{eq:two}`,
  `\label{eq:tkbound}` (`main.tex:769-804`): `twoSource_partialSum_domination`,
  `twoSource_interarrival_convex_minimax`, `twoSource_suffix_interarrival_lower_bound`.
- `\label{theo:multibound}`, `\label{eq:multibound}` (`main.tex:699-854`): `twoSourceObjective`,
  `twoSourceThreshold`, `twoSourceCandidateGrid`, `twoSourceBound`,
  `twoSource_systemTime_le_bound`, `twoSource_worstCase_le_bound`.

## Formalization Notes

At $k = n$ ($m = (n - k - 1)/2 = -1/2$), evaluating the raw formula $f(m)$ with $m^{1/\alpha} =
(-1/2)^{1/\alpha}$ places the base outside $[0, \infty)$ and can make the unguarded expression
strictly smaller than $S(n) = 1/\mu + \Gamma_s$ (see
`twoSourceObjective_raw_negHalf_counterexample` and `README.md#formalization-notes`). Using
$(\max m\; 0)^{1/\alpha}$ agrees identically with $m^{1/\alpha}$ for all $m \ge 0$ and preserves
$S(n) \le f(-1/2)$ when the empty interarrival sum $\sum_{i=n+1}^n T_i = 0$.
-/

public section

open Finset

namespace Papers.arxiv_2302_06719

/-! ### Two-Source Stream Projections and Source Uncertainty Sets -/

section TwoSourceModel

/-- Number of updates from source `s : Bool` (`true` for source 1, `false` for source 2) among
merged arrival indices `1 ≤ i ≤ k`. -/
def sourceCount (src : ℕ → Bool) (s : Bool) (k : ℕ) : ℕ :=
  ((Icc 1 k).filter (fun i ↦ src i = s)).card

lemma sourceCount_apply (src : ℕ → Bool) (s : Bool) (k : ℕ) :
    sourceCount src s k = ((Icc 1 k).filter (fun i ↦ src i = s)).card := by
  simp [sourceCount]

@[simp, grind =]
lemma sourceCount_zero (src : ℕ → Bool) (s : Bool) : sourceCount src s 0 = 0 := by
  simp [sourceCount]

lemma sourceCount_monotone (src : ℕ → Bool) (s : Bool) : Monotone (sourceCount src s) := by
  intro a b hab
  rw [sourceCount_apply, sourceCount_apply]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Icc_subset_Icc_right hab))

lemma sourceCount_le_self (src : ℕ → Bool) (s : Bool) (k : ℕ) : sourceCount src s k ≤ k := by
  rw [sourceCount_apply]
  calc ((Icc 1 k).filter (fun i ↦ src i = s)).card ≤ (Icc 1 k).card := Finset.card_filter_le _ _
    _ = k := by simp

private lemma sourceCount_succ (src : ℕ → Bool) (s : Bool) (m : ℕ) :
    sourceCount src s (m + 1) = sourceCount src s m + if src (m + 1) = s then 1 else 0 := by
  by_cases hms : src (m + 1) = s
  · have hset : (Icc 1 (m + 1)).filter (fun i ↦ src i = s) =
        insert (m + 1) ((Icc 1 m).filter (fun i ↦ src i = s)) := by
      ext x
      simp only [mem_filter, mem_Icc, mem_insert]
      constructor
      · rintro ⟨⟨hx1, hxm1⟩, hxs⟩
        by_cases hxeq : x = m + 1
        · exact Or.inl hxeq
        · exact Or.inr ⟨⟨hx1, by omega⟩, hxs⟩
      · rintro (rfl | ⟨⟨hx1, hxm⟩, hxs⟩)
        · exact ⟨⟨by omega, le_rfl⟩, hms⟩
        · exact ⟨⟨hx1, by omega⟩, hxs⟩
    have hnot : m + 1 ∉ (Icc 1 m).filter (fun i ↦ src i = s) := by
      simp [mem_filter, mem_Icc]
    rw [sourceCount_apply, hset, Finset.card_insert_of_notMem hnot, sourceCount_apply]
    simp only [hms, ↓reduceIte]
  · have hset : (Icc 1 (m + 1)).filter (fun i ↦ src i = s) =
        (Icc 1 m).filter (fun i ↦ src i = s) := by
      ext x
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hx1, hxm1⟩, hxs⟩
        refine ⟨⟨hx1, ?_⟩, hxs⟩
        by_cases hxeq : x = m + 1
        · subst hxeq; exact False.elim (hms hxs)
        · omega
      · rintro ⟨⟨hx1, hxm⟩, hxs⟩
        exact ⟨⟨hx1, by omega⟩, hxs⟩
    rw [sourceCount_apply, hset, sourceCount_apply]
    simp [hms]

lemma sourceCount_true_add_false (src : ℕ → Bool) (k : ℕ) :
    sourceCount src true k + sourceCount src false k = k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [sourceCount_succ, sourceCount_succ]
    cases src (m + 1) <;> simp <;> omega

private lemma icc_one_split {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Icc 1 n = Icc 1 (k - 1) ∪ Icc k n := by
  ext x
  simp only [mem_Icc, mem_union]
  omega

private lemma icc_one_disjoint {k n : ℕ} (hk : 1 ≤ k) :
    Disjoint (Icc 1 (k - 1)) (Icc k n) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_Icc] at hx1 hx2
  omega

lemma sourceCount_sub_eq_filter_card (src : ℕ → Bool) (s : Bool) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    sourceCount src s n - sourceCount src s (k - 1) =
      ((Icc k n).filter (fun i ↦ src i = s)).card := by
  have hsplit : (Icc 1 n).filter (fun i ↦ src i = s) =
      (Icc 1 (k - 1)).filter (fun i ↦ src i = s) ∪ (Icc k n).filter (fun i ↦ src i = s) := by
    rw [icc_one_split hk hkn, Finset.filter_union]
  have hdisj : Disjoint ((Icc 1 (k - 1)).filter (fun i ↦ src i = s))
      ((Icc k n).filter (fun i ↦ src i = s)) :=
    Finset.disjoint_filter_filter (icc_one_disjoint hk)
  have hcard : sourceCount src s n =
      sourceCount src s (k - 1) + ((Icc k n).filter (fun i ↦ src i = s)).card := by
    rw [sourceCount_apply, hsplit, Finset.card_union_of_disjoint hdisj, sourceCount_apply]
  omega

/-- Index $b_s(t) = \min \{ j \in [1, m] \mid a^{(s)}_j \ge t \}$ of the first update from source
`s` arriving at or after time `t`, defaulting to `m + 1` if none exists (`main.tex:656`). -/
noncomputable def sourceStartIdx (aSrc : Bool → ℕ → ℝ) (m : ℕ) (s : Bool) (t : ℝ) : ℕ :=
  if h : ((Icc 1 m).filter (fun j ↦ t ≤ aSrc s j)).Nonempty then
    ((Icc 1 m).filter (fun j ↦ t ≤ aSrc s j)).inf' h id
  else m + 1

/-- Index $e_s(t) = \max \{ j \in [1, m] \mid a^{(s)}_j \le t \}$ of the last update from source
`s` arriving at or before time `t`, defaulting to `0` if none exists (`main.tex:656`). -/
noncomputable def sourceEndIdx (aSrc : Bool → ℕ → ℝ) (m : ℕ) (s : Bool) (t : ℝ) : ℕ :=
  ((Icc 1 m).filter (fun j ↦ aSrc s j ≤ t)).sup id

lemma sourceEndIdx_apply (aSrc : Bool → ℕ → ℝ) (m : ℕ) (s : Bool) (t : ℝ) :
    sourceEndIdx aSrc m s t = ((Icc 1 m).filter (fun j ↦ aSrc s j ≤ t)).sup id := by
  simp [sourceEndIdx]

private lemma sourceCount_eq_at_min_suffix {src : ℕ → Bool} {s : Bool} {k n : ℕ}
    (hk : 1 ≤ k) (hne : ((Icc k n).filter (fun i ↦ src i = s)).Nonempty) :
    let imin := ((Icc k n).filter (fun i ↦ src i = s)).min' hne
    sourceCount src s imin = sourceCount src s (k - 1) + 1 := by
  intro imin
  have himin_mem : imin ∈ (Icc k n).filter (fun i ↦ src i = s) := Finset.min'_mem _ hne
  rw [mem_filter, mem_Icc] at himin_mem
  have hset : (Icc 1 imin).filter (fun i ↦ src i = s) =
      insert imin ((Icc 1 (k - 1)).filter (fun i ↦ src i = s)) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨⟨hx1, hximin⟩, hxs⟩
      by_cases hxk : k ≤ x
      · left
        have hx_in : x ∈ (Icc k n).filter (fun i ↦ src i = s) :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hxk, le_trans hximin himin_mem.1.2⟩, hxs⟩
        exact le_antisymm hximin (Finset.min'_le _ _ hx_in)
      · right
        exact ⟨⟨hx1, by omega⟩, hxs⟩
    · rintro (rfl | ⟨⟨hx1, hxk1⟩, hxs⟩)
      · exact ⟨⟨by omega, le_rfl⟩, himin_mem.2⟩
      · exact ⟨⟨hx1, by omega⟩, hxs⟩
  have hnotmem : imin ∉ (Icc 1 (k - 1)).filter (fun i ↦ src i = s) := by
    simp only [mem_filter, mem_Icc]
    omega
  rw [sourceCount_apply, hset, Finset.card_insert_of_notMem hnotmem, sourceCount_apply]

private lemma sourceCount_eq_at_max_suffix {src : ℕ → Bool} {s : Bool} {k n : ℕ}
    (hne : ((Icc k n).filter (fun i ↦ src i = s)).Nonempty) :
    let imax := ((Icc k n).filter (fun i ↦ src i = s)).max' hne
    sourceCount src s imax = sourceCount src s n := by
  intro imax
  have himax_mem : imax ∈ (Icc k n).filter (fun i ↦ src i = s) := Finset.max'_mem _ hne
  rw [mem_filter, mem_Icc] at himax_mem
  have hset : (Icc 1 imax).filter (fun i ↦ src i = s) =
      (Icc 1 n).filter (fun i ↦ src i = s) := by
    ext x
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hx1, hximax⟩, hxs⟩
      exact ⟨⟨hx1, le_trans hximax himax_mem.1.2⟩, hxs⟩
    · rintro ⟨⟨hx1, hxn⟩, hxs⟩
      refine ⟨⟨hx1, ?_⟩, hxs⟩
      by_cases hxk : k ≤ x
      · exact Finset.le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hxk, hxn⟩, hxs⟩)
      · omega
  rw [sourceCount_apply, hset, sourceCount_apply]

private lemma exists_merged_idx_of_le_sourceCount {src : ℕ → Bool} {s : Bool} {n j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ sourceCount src s n) :
    ∃ i ∈ Icc 1 n, src i = s ∧ sourceCount src s i = j := by
  induction n with
  | zero =>
    simp at hjn
    omega
  | succ m ih =>
    have hsplit := sourceCount_succ src s m
    by_cases hjm : j ≤ sourceCount src s m
    · obtain ⟨i, hi, his, hic⟩ := ih hjm
      rw [mem_Icc] at hi
      exact ⟨i, mem_Icc.mpr ⟨hi.1, by omega⟩, his, hic⟩
    · by_cases hms : src (m + 1) = s
      · simp only [hms, ↓reduceIte] at hsplit
        exact ⟨m + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, hms, by omega⟩
      · simp only [hms, ↓reduceIte] at hsplit
        omega

/-- Under strictly increasing merged arrival times $a_1 < \dots < a_n$, the arrival-time index
projection $b_s(k)$ (`\label{sec:multiple}`, `main.tex:656`) coincides with the cumulative
source update count `sourceCount src s (k - 1) + 1`. -/
theorem sourceStartIdx_eq_sourceCount {a : ℕ → ℝ} {src : ℕ → Bool} {aSrc : Bool → ℕ → ℝ}
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ha : StrictMonoOn a (Icc 1 n))
    (haSrc : ∀ i ∈ Icc 1 n, aSrc (src i) (sourceCount src (src i) i) = a i) (s : Bool) :
    sourceStartIdx aSrc (sourceCount src s n) s (a k) = sourceCount src s (k - 1) + 1 := by
  set m := sourceCount src s n
  set S := (Icc 1 m).filter (fun j ↦ a k ≤ aSrc s j)
  by_cases hne : ((Icc k n).filter (fun i ↦ src i = s)).Nonempty
  · set imin := ((Icc k n).filter (fun i ↦ src i = s)).min' hne
    have himin_mem := Finset.min'_mem _ hne
    rw [mem_filter, mem_Icc] at himin_mem
    have hcnt : sourceCount src s imin = sourceCount src s (k - 1) + 1 :=
      sourceCount_eq_at_min_suffix hk hne
    have hmem_S : sourceCount src s (k - 1) + 1 ∈ S := by
      rw [mem_filter, mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [← hcnt]
        exact sourceCount_monotone src s himin_mem.1.2
      · rw [← hcnt, ← himin_mem.2, haSrc imin (mem_Icc.mpr ⟨by omega, himin_mem.1.2⟩)]
        exact ha.monotoneOn (mem_Icc.mpr ⟨hk, hkn⟩) (mem_Icc.mpr ⟨by omega, himin_mem.1.2⟩)
          himin_mem.1.1
    have hSne : S.Nonempty := ⟨_, hmem_S⟩
    rw [sourceStartIdx, dite_eq_left hSne]
    refine le_antisymm (Finset.inf'_le _ hmem_S) ?_
    refine Finset.le_inf' hSne _ fun j hj ↦ ?_
    rw [mem_filter, mem_Icc] at hj
    obtain ⟨i, hi, his, hic⟩ := exists_merged_idx_of_le_sourceCount hj.1.1 hj.1.2
    have hai : aSrc s j = a i := by
      rw [← hic, ← his]
      exact haSrc i hi
    have hki : k ≤ i := by
      by_contra hlt
      have hik : a i < a k := ha hi (mem_Icc.mpr ⟨hk, hkn⟩) (by omega)
      linarith [hj.2]
    have hxi : i ∈ (Icc k n).filter (fun r ↦ src r = s) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hki, (mem_Icc.mp hi).2⟩, his⟩
    have himin_le : imin ≤ i := Finset.min'_le _ _ hxi
    have hcnt_le : sourceCount src s imin ≤ sourceCount src s i :=
      sourceCount_monotone src s himin_le
    rw [hcnt, hic] at hcnt_le
    exact hcnt_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub := sourceCount_sub_eq_filter_card src s hk hkn
    rw [hne, Finset.card_empty] at hsub
    have hmeq : m = sourceCount src s (k - 1) := by
      have hle := sourceCount_monotone src s (by omega : k - 1 ≤ n)
      omega
    have hSempty : ¬ S.Nonempty := by
      rintro ⟨j, hj⟩
      rw [mem_filter, mem_Icc] at hj
      obtain ⟨i, hi, his, hic⟩ := exists_merged_idx_of_le_sourceCount hj.1.1 hj.1.2
      have hki : k ≤ i := by
        by_contra hlt
        have hik : a i < a k := ha hi (mem_Icc.mpr ⟨hk, hkn⟩) (by omega)
        have hai : aSrc s j = a i := by rw [← hic, ← his]; exact haSrc i hi
        linarith [hj.2]
      have hxi : i ∈ (Icc k n).filter (fun r ↦ src r = s) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hki, (mem_Icc.mp hi).2⟩, his⟩
      rw [hne] at hxi
      exact Finset.notMem_empty i hxi
    rw [sourceStartIdx, dite_eq_right hSempty]
    omega

/-- Under strictly increasing merged arrival times $a_1 < \dots < a_n$, the arrival-time index
projection $e_s(k)$ (`\label{sec:multiple}`, `main.tex:656`) coincides with the cumulative
source update count `sourceCount src s k`. -/
theorem sourceEndIdx_eq_sourceCount {a : ℕ → ℝ} {src : ℕ → Bool} {aSrc : Bool → ℕ → ℝ}
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ha : StrictMonoOn a (Icc 1 n))
    (haSrc : ∀ i ∈ Icc 1 n, aSrc (src i) (sourceCount src (src i) i) = a i) (s : Bool) :
    sourceEndIdx aSrc (sourceCount src s n) s (a k) = sourceCount src s k := by
  set m := sourceCount src s n
  set S := (Icc 1 m).filter (fun j ↦ aSrc s j ≤ a k)
  rw [sourceEndIdx_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j hj ↦ ?_
    rw [mem_filter, mem_Icc] at hj
    obtain ⟨i, hi, his, hic⟩ := exists_merged_idx_of_le_sourceCount hj.1.1 hj.1.2
    have hai : aSrc s j = a i := by rw [← hic, ← his]; exact haSrc i hi
    have hik : i ≤ k := by
      by_contra hlt
      have hki : a k < a i := ha (mem_Icc.mpr ⟨hk, hkn⟩) hi (by omega)
      linarith [hj.2]
    rw [← hic]
    exact sourceCount_monotone src s hik
  · by_cases hcnt0 : sourceCount src s k = 0
    · simp [hcnt0]
    · have hk_pos : 1 ≤ sourceCount src s k := by omega
      have hk_le_m : sourceCount src s k ≤ m := sourceCount_monotone src s hkn
      obtain ⟨i, hi, his, hic⟩ := exists_merged_idx_of_le_sourceCount hk_pos hk_le_m
      have hik : i ≤ k := by
        by_contra hlt
        have hlt_cnt : sourceCount src s k ≤ sourceCount src s i :=
          sourceCount_monotone src s (by omega)
        have hne_i : ((Icc (k + 1) i).filter (fun r ↦ src r = s)).Nonempty := by
          have hmem_i : i ∈ (Icc (k + 1) i).filter (fun r ↦ src r = s) :=
            mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, his⟩
          exact ⟨i, hmem_i⟩
        have hpos_card := Finset.card_pos.mpr hne_i
        have hsub := sourceCount_sub_eq_filter_card src s
          (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ i)
        have hidx : k + 1 - 1 = k := by omega
        rw [hidx] at hsub
        omega
      have hai : aSrc s (sourceCount src s k) ≤ a k := by
        rw [← hic, ← his, haSrc i hi]
        exact ha.monotoneOn hi (mem_Icc.mpr ⟨hk, hkn⟩) hik
      have hmem_S : sourceCount src s k ∈ S :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hk_pos, hk_le_m⟩, hai⟩
      exact Finset.le_sup (f := id) hmem_S

/-- Update count conservation on suffix $\{k, \dots, n\}$ (`main.tex:774-776`):
$$(e_1(n) - b_1(k) + 1) + (e_2(n) - b_2(k) + 1) = n - k + 1.$$
Written over $\mathbb{Z}$ so that a source with zero updates in $\{k, \dots, n\}$ (where
$b_s(k) = e_s(n) + 1$) contributes $0$ rather than triggering truncated natural subtraction. -/
theorem twoSource_suffix_count_conservation {a : ℕ → ℝ} {src : ℕ → Bool} {aSrc : Bool → ℕ → ℝ}
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ha : StrictMonoOn a (Icc 1 n))
    (haSrc : ∀ i ∈ Icc 1 n, aSrc (src i) (sourceCount src (src i) i) = a i) :
    (((sourceEndIdx aSrc (sourceCount src true n) true (a n) : ℤ) -
        (sourceStartIdx aSrc (sourceCount src true n) true (a k) : ℤ) + 1) +
      ((sourceEndIdx aSrc (sourceCount src false n) false (a n) : ℤ) -
        (sourceStartIdx aSrc (sourceCount src false n) false (a k) : ℤ) + 1)) =
      (n : ℤ) - (k : ℤ) + 1 := by
  have hn : 1 ≤ n := le_trans hk hkn
  rw [sourceEndIdx_eq_sourceCount hn le_rfl ha haSrc true,
    sourceStartIdx_eq_sourceCount hk hkn ha haSrc true,
    sourceEndIdx_eq_sourceCount hn le_rfl ha haSrc false,
    sourceStartIdx_eq_sourceCount hk hkn ha haSrc false]
  set a1 := sourceCount src true n
  set b1 := sourceCount src true (k - 1)
  set a2 := sourceCount src false n
  set b2 := sourceCount src false (k - 1)
  have h1 : a1 + a2 = n := sourceCount_true_add_false src n
  have h2 : b1 + b2 = k - 1 := sourceCount_true_add_false src (k - 1)
  push_cast
  omega

/-- Source-specific interarrival-time uncertainty set $\mathcal{U}_a^s$
(`\label{eq:set_multi_interarrival}`, `main.tex:689`): sequences $\mathbf{T}^{(s)}$ of length
$m = e_s(n)$ satisfying
$$\frac{\sum_{i=k}^l T^{(s)}_i - (l - k + 1)/\lambda}{(l - k + 1)^{1/\alpha}} \ge -\Gamma_a$$
for all $1 \le k \le l \le m$. -/
def twoSourceInterarrivalUncertaintySet (m : ℕ) (lam α Γa : ℝ) : Set (ℕ → ℝ) :=
  { T | ∀ l ∈ Icc 1 m, ∀ k ∈ Icc 1 l,
      -Γa ≤ ((∑ i ∈ Icc k l, T i) - ((l - k + 1 : ℕ) : ℝ) / lam) /
        (((l - k + 1 : ℕ) : ℝ) ^ (1 / α)) }

lemma mem_twoSourceInterarrivalUncertaintySet_iff {m : ℕ} {lam α Γa : ℝ} {T : ℕ → ℝ} :
    T ∈ twoSourceInterarrivalUncertaintySet m lam α Γa ↔
      ∀ l ∈ Icc 1 m, ∀ k ∈ Icc 1 l,
        -Γa ≤ ((∑ i ∈ Icc k l, T i) - ((l - k + 1 : ℕ) : ℝ) / lam) /
          (((l - k + 1 : ℕ) : ℝ) ^ (1 / α)) := by
  simp [twoSourceInterarrivalUncertaintySet]

private lemma sum_Icc_sub_eq {f g : ℕ → ℝ} {p q : ℕ} (hpq : p ≤ q)
    (hg : ∀ i ∈ Icc (p + 1) q, g i = f i - f (i - 1)) :
    ∑ i ∈ Icc (p + 1) q, g i = f q - f p := by
  induction q, hpq using Nat.le_induction with
  | base =>
    simp
  | succ r hpr ih =>
    have hsplit : Icc (p + 1) (r + 1) = insert (r + 1) (Icc (p + 1) r) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : r + 1 ∉ Icc (p + 1) r := by simp [mem_Icc]
    rw [hsplit, sum_insert hnot, hg (r + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩),
      ih (fun i hi ↦ by
        rcases mem_Icc.mp hi with ⟨hip, hir⟩
        exact hg i (mem_Icc.mpr ⟨hip, by omega⟩))]
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub]
    ring

/-- Partial-sum domination (`\label{eq:two}`, `main.tex:769-771`): when source `s` contributes
$n_s = e_s(n) - b_s(k) + 1 \ge 1$ updates in $\{k, \dots, n\}$ under nondecreasing arrival times
$a_1 \le \dots \le a_n$, the merged suffix interarrival sum dominates the source-$s$ suffix
interarrival sum:
$$\sum_{j = b_s(k) + 1}^{e_s(n)} T^{(s)}_j \le \sum_{i = k + 1}^n T_i.$$ -/
theorem twoSource_partialSum_domination {a T : ℕ → ℝ} {src : ℕ → Bool}
    {aSrc TSrc : Bool → ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ha : MonotoneOn a (Icc 1 n)) (hT : ∀ i ∈ Icc 2 n, T i = a i - a (i - 1))
    (haSrc : ∀ i ∈ Icc 1 n, aSrc (src i) (sourceCount src (src i) i) = a i)
    (hTSrc : ∀ s : Bool, ∀ j ∈ Icc 2 (sourceCount src s n), TSrc s j = aSrc s j - aSrc s (j - 1))
    (s : Bool) (hpos : 1 ≤ sourceCount src s n - sourceCount src s (k - 1)) :
    ∑ j ∈ Icc (sourceCount src s (k - 1) + 2) (sourceCount src s n), TSrc s j ≤
      ∑ i ∈ Icc (k + 1) n, T i := by
  have hcard_eq := sourceCount_sub_eq_filter_card src s hk hkn
  have hne : ((Icc k n).filter (fun i ↦ src i = s)).Nonempty :=
    Finset.card_pos.mp (by omega)
  set imin := ((Icc k n).filter (fun i ↦ src i = s)).min' hne
  set imax := ((Icc k n).filter (fun i ↦ src i = s)).max' hne
  have himin_mem := Finset.min'_mem _ hne
  have himax_mem := Finset.max'_mem _ hne
  rw [mem_filter, mem_Icc] at himin_mem himax_mem
  have himin_le_imax : imin ≤ imax := Finset.min'_le _ _ (Finset.max'_mem _ hne)
  have hcnt_min : sourceCount src s imin = sourceCount src s (k - 1) + 1 :=
    sourceCount_eq_at_min_suffix hk hne
  have hcnt_max : sourceCount src s imax = sourceCount src s n :=
    sourceCount_eq_at_max_suffix hne
  have hsum_T : ∑ i ∈ Icc (k + 1) n, T i = a n - a k :=
    sum_Icc_sub_eq hkn (fun i hi ↦ by
      rcases mem_Icc.mp hi with ⟨hik, hin⟩
      exact hT i (mem_Icc.mpr ⟨by omega, hin⟩))
  have hsum_TSrc :
      ∑ j ∈ Icc (sourceCount src s (k - 1) + 2) (sourceCount src s n), TSrc s j =
        aSrc s (sourceCount src s n) - aSrc s (sourceCount src s (k - 1) + 1) := by
    have hidx : sourceCount src s (k - 1) + 2 = (sourceCount src s (k - 1) + 1) + 1 := by omega
    rw [hidx]
    exact sum_Icc_sub_eq (by omega) (fun j hj ↦ by
      rcases mem_Icc.mp hj with ⟨hj1, hj2⟩
      exact hTSrc s j (mem_Icc.mpr ⟨by omega, hj2⟩))
  have ha_min : aSrc s (sourceCount src s (k - 1) + 1) = a imin := by
    rw [← hcnt_min, ← himin_mem.2]
    exact haSrc imin (mem_Icc.mpr ⟨le_trans hk himin_mem.1.1, himin_mem.1.2⟩)
  have ha_max : aSrc s (sourceCount src s n) = a imax := by
    rw [← hcnt_max, ← himax_mem.2]
    exact haSrc imax (mem_Icc.mpr ⟨le_trans hk himax_mem.1.1, himax_mem.1.2⟩)
  rw [hsum_T, hsum_TSrc, ha_min, ha_max]
  have hle1 : a k ≤ a imin :=
    ha (mem_Icc.mpr ⟨hk, hkn⟩)
      (mem_Icc.mpr ⟨le_trans hk himin_mem.1.1, himin_mem.1.2⟩) himin_mem.1.1
  have hle2 : a imax ≤ a n :=
    ha (mem_Icc.mpr ⟨le_trans hk himax_mem.1.1, himax_mem.1.2⟩)
      (mem_Icc.mpr ⟨le_trans hk hkn, le_rfl⟩) (show imax ≤ n from himax_mem.1.2)
  linarith

end TwoSourceModel

/-! ### Symmetric Convex Minimax Lower Bound on Suffix Interarrivals -/

section MinimaxInterarrival

private noncomputable def interarrivalPsi (lam α Γa x : ℝ) : ℝ :=
  x / lam - Γa * (x ^ (1 / α))

private lemma convexOn_interarrivalPsi {lam α Γa : ℝ} (hα1 : 1 < α) (hΓa : 0 < Γa) :
    ConvexOn ℝ (Set.Ici 0) (interarrivalPsi lam α Γa) := by
  have hp0 : 0 ≤ 1 / α := by positivity
  have hp1 : 1 / α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ (1 / α)) :=
    Real.concaveOn_rpow hp0 hp1
  have hconv_pow : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ -Γa * (x ^ (1 / α))) := by
    simpa [neg_mul] using (hconc.neg.smul (le_of_lt hΓa))
  have hlin : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ (1 / lam) * x) :=
    (LinearMap.mulLeft ℝ (1 / lam)).convexOn (convex_Ici 0)
  have hsum := hlin.add hconv_pow
  convert hsum using 1
  ext x
  simp [interarrivalPsi, div_eq_inv_mul]
  ring

/-- Symmetric convex minimax lower bound (`\label{eq:minmax}`,
`main.tex:796-804`): for $d \ge 1$, $1 \le h \le d$, $\alpha > 1$, and $\Gamma_a > 0$,
$$\max\left\{\frac{d - h}{\lambda} - \Gamma_a (d - h)^{1/\alpha},\;
\frac{h - 1}{\lambda} - \Gamma_a (h - 1)^{1/\alpha}\right\} \ge
\frac{d - 1}{2\lambda} - \Gamma_a \left(\frac{d - 1}{2}\right)^{1/\alpha}.$$ -/
theorem twoSource_interarrival_convex_minimax {lam α Γa : ℝ} (hα1 : 1 < α)
    (hΓa : 0 < Γa) {d h : ℕ} (hh1 : 1 ≤ h) (hhd : h ≤ d) :
    ((d - 1 : ℕ) : ℝ) / (2 * lam) - Γa * ((((d - 1 : ℕ) : ℝ) / 2) ^ (1 / α)) ≤
      max (((d - h : ℕ) : ℝ) / lam - Γa * (((d - h : ℕ) : ℝ) ^ (1 / α)))
        (((h - 1 : ℕ) : ℝ) / lam - Γa * (((h - 1 : ℕ) : ℝ) ^ (1 / α))) := by
  have hconv := convexOn_interarrivalPsi (lam := lam) hα1 hΓa
  have hmid := hconv.2 (Set.mem_Ici.mpr (Nat.cast_nonneg (d - h)))
    (Set.mem_Ici.mpr (Nat.cast_nonneg (h - 1)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have harg : (1 / 2 : ℝ) • ((d - h : ℕ) : ℝ) + (1 / 2 : ℝ) • ((h - 1 : ℕ) : ℝ) =
      ((d - 1 : ℕ) : ℝ) / 2 := by
    have hnat : (d - h) + (h - 1) = d - 1 := by omega
    have hcast : (((d - h : ℕ) : ℝ) + ((h - 1 : ℕ) : ℝ)) = ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simp only [smul_eq_mul]
    linarith
  rw [harg] at hmid
  have havg : (1 / 2 : ℝ) • interarrivalPsi lam α Γa ((d - h : ℕ) : ℝ) +
      (1 / 2 : ℝ) • interarrivalPsi lam α Γa ((h - 1 : ℕ) : ℝ) ≤
      max (interarrivalPsi lam α Γa ((d - h : ℕ) : ℝ))
        (interarrivalPsi lam α Γa ((h - 1 : ℕ) : ℝ)) := by
    simp only [smul_eq_mul]
    have h1 := le_max_left (interarrivalPsi lam α Γa ((d - h : ℕ) : ℝ))
      (interarrivalPsi lam α Γa ((h - 1 : ℕ) : ℝ))
    have h2 := le_max_right (interarrivalPsi lam α Γa ((d - h : ℕ) : ℝ))
      (interarrivalPsi lam α Γa ((h - 1 : ℕ) : ℝ))
    linarith
  have hle := hmid.trans havg
  simp only [interarrivalPsi] at hle
  convert hle using 1
  ring

private lemma le_source_interarrival_sum {m : ℕ} {lam α Γa : ℝ} (hα : 0 < α)
    {T : ℕ → ℝ} (hT : T ∈ twoSourceInterarrivalUncertaintySet m lam α Γa)
    {b e : ℕ} (hb1 : 1 ≤ b) (hbe : b ≤ e) (hem : e ≤ m) :
    ((e - b : ℕ) : ℝ) / lam - Γa * (((e - b : ℕ) : ℝ) ^ (1 / α)) ≤
      ∑ j ∈ Icc (b + 1) e, T j := by
  by_cases hbeq : b = e
  · subst hbeq
    rw [Nat.sub_self, Nat.cast_zero, zero_div,
      Real.zero_rpow (one_div_ne_zero (ne_of_gt hα)), mul_zero, sub_zero]
    simp
  · have hb_lt : b + 1 ≤ e := by omega
    have hmem := hT e (mem_Icc.mpr ⟨by omega, hem⟩) (b + 1) (mem_Icc.mpr ⟨by omega, hb_lt⟩)
    have hlen : e - (b + 1) + 1 = e - b := by omega
    rw [hlen] at hmem
    have hpos : (0 : ℝ) < ((e - b : ℕ) : ℝ) ^ (1 / α) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have hmul := (le_div_iff₀ hpos).mp hmem
    linarith

private lemma psi_midpoint_le_max_zero_end {lam α Γa : ℝ} (hα1 : 1 < α)
    (hΓa : 0 < Γa) {d : ℕ} (hd : 1 ≤ d) :
    interarrivalPsi lam α Γa (((d - 1 : ℕ) : ℝ) / 2) ≤
      max (interarrivalPsi lam α Γa (d : ℝ)) 0 := by
  have hconv := convexOn_interarrivalPsi (lam := lam) hα1 hΓa
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set w0 : ℝ := ((d : ℝ) + 1) / (2 * (d : ℝ))
  set w1 : ℝ := ((d : ℝ) - 1) / (2 * (d : ℝ))
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hw0 : 0 ≤ w0 := by positivity
  have hw1 : 0 ≤ w1 := div_nonneg (by linarith) (by positivity)
  have hwsum : w0 + w1 = 1 := by
    dsimp [w0, w1]
    field_simp
    ring
  have harg : w0 • (0 : ℝ) + w1 • (d : ℝ) = ((d - 1 : ℕ) : ℝ) / 2 := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    rw [hcast]
    dsimp [w0, w1]
    simp only [mul_zero, zero_add]
    field_simp
  have hJensen := hconv.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hd_pos))
    hw0 hw1 hwsum
  rw [harg] at hJensen
  have hp : 1 / α ≠ 0 := one_div_ne_zero (by linarith)
  have hpsi0 : interarrivalPsi lam α Γa 0 = 0 := by
    rw [interarrivalPsi, Real.zero_rpow hp]
    simp
  rw [hpsi0] at hJensen
  simp only [smul_eq_mul, mul_zero, zero_add] at hJensen
  have hmax : w1 * interarrivalPsi lam α Γa (d : ℝ) ≤
      max (interarrivalPsi lam α Γa (d : ℝ)) 0 := by
    have hle_max := le_max_left (interarrivalPsi lam α Γa (d : ℝ)) 0
    have h0_max := le_max_right (interarrivalPsi lam α Γa (d : ℝ)) 0
    have hw1_le : w1 ≤ 1 := by
      dsimp [w1]
      rw [div_le_one (by positivity)]
      linarith
    calc w1 * interarrivalPsi lam α Γa (d : ℝ)
        ≤ w1 * max (interarrivalPsi lam α Γa (d : ℝ)) 0 :=
          mul_le_mul_of_nonneg_left hle_max hw1
      _ ≤ 1 * max (interarrivalPsi lam α Γa (d : ℝ)) 0 :=
          mul_le_mul_of_nonneg_right hw1_le h0_max
      _ = max (interarrivalPsi lam α Γa (d : ℝ)) 0 := one_mul _
  exact hJensen.trans hmax

/-- Unconditional suffix interarrival lower bound (`\label{eq:tkbound}`, `main.tex:802-804`):
for every $1 \le k \le n - 1$, regardless of how updates in $\{k, \dots, n\}$ are split between
the two sources (including when all updates come from a single source),
$$\frac{n - k - 1}{2\lambda} - \Gamma_a \left(\frac{n - k - 1}{2}\right)^{1/\alpha} \le
\sum_{i = k + 1}^n T_i.$$ -/
theorem twoSource_suffix_interarrival_lower_bound {a T : ℕ → ℝ} {src : ℕ → Bool}
    {aSrc TSrc : Bool → ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1)
    {lam α Γa : ℝ} (hα1 : 1 < α) (hΓa : 0 < Γa)
    (ha : MonotoneOn a (Icc 1 n)) (hT : ∀ i ∈ Icc 2 n, T i = a i - a (i - 1))
    (haSrc : ∀ i ∈ Icc 1 n, aSrc (src i) (sourceCount src (src i) i) = a i)
    (hTSrc : ∀ s : Bool, ∀ j ∈ Icc 2 (sourceCount src s n), TSrc s j = aSrc s j - aSrc s (j - 1))
    (hTSrc1 : TSrc true ∈ twoSourceInterarrivalUncertaintySet (sourceCount src true n) lam α Γa)
    (hTSrc2 : TSrc false ∈ twoSourceInterarrivalUncertaintySet (sourceCount src false n) lam α Γa) :
    ((n - k - 1 : ℕ) : ℝ) / (2 * lam) - Γa * ((((n - k - 1 : ℕ) : ℝ) / 2) ^ (1 / α)) ≤
      ∑ i ∈ Icc (k + 1) n, T i := by
  have hkn_le : k ≤ n := by omega
  set d := n - k
  have hd1 : 1 ≤ d := by omega
  set n1 := sourceCount src true n - sourceCount src true (k - 1)
  set h := sourceCount src false n - sourceCount src false (k - 1)
  have hsum_counts : n1 + h = d + 1 := by
    have h1 := sourceCount_true_add_false src n
    have h2 := sourceCount_true_add_false src (k - 1)
    have hm1 := sourceCount_monotone src true (by omega : k - 1 ≤ n)
    have hm2 := sourceCount_monotone src false (by omega : k - 1 ≤ n)
    omega
  have hT_nonneg : 0 ≤ ∑ i ∈ Icc (k + 1) n, T i := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rcases mem_Icc.mp hi with ⟨hi_low, hi_high⟩
    rw [hT i (mem_Icc.mpr ⟨by omega, hi_high⟩)]
    have hle := ha (mem_Icc.mpr ⟨by omega, le_trans (by omega : i - 1 ≤ i) hi_high⟩)
      (mem_Icc.mpr ⟨by omega, hi_high⟩) (by omega)
    linarith
  by_cases hh0 : h = 0
  · have hn1_eq : n1 = d + 1 := by omega
    have hdom := twoSource_partialSum_domination hk hkn_le ha hT haSrc hTSrc true (by omega)
    have hunc := le_source_interarrival_sum (by linarith) hTSrc1
      (by omega : 1 ≤ sourceCount src true (k - 1) + 1) (by omega) le_rfl
    have hdiff : sourceCount src true n - (sourceCount src true (k - 1) + 1) = d := by omega
    rw [hdiff] at hunc
    have hpsi := psi_midpoint_le_max_zero_end (lam := lam) hα1 hΓa hd1
    simp only [interarrivalPsi] at hpsi
    have hmax_le : max ((d : ℝ) / lam - Γa * ((d : ℝ) ^ (1 / α))) 0 ≤ ∑ i ∈ Icc (k + 1) n, T i :=
      max_le (le_trans hunc hdom) hT_nonneg
    convert le_trans hpsi hmax_le using 1
    ring
  · by_cases hhd1 : h = d + 1
    · have hdom := twoSource_partialSum_domination hk hkn_le ha hT haSrc hTSrc false (by omega)
      have hunc := le_source_interarrival_sum (by linarith) hTSrc2
        (by omega : 1 ≤ sourceCount src false (k - 1) + 1) (by omega) le_rfl
      have hdiff : sourceCount src false n - (sourceCount src false (k - 1) + 1) = d := by omega
      rw [hdiff] at hunc
      have hpsi := psi_midpoint_le_max_zero_end (lam := lam) hα1 hΓa hd1
      simp only [interarrivalPsi] at hpsi
      have hmax_le : max ((d : ℝ) / lam - Γa * ((d : ℝ) ^ (1 / α))) 0 ≤
          ∑ i ∈ Icc (k + 1) n, T i :=
        max_le (le_trans hunc hdom) hT_nonneg
      convert le_trans hpsi hmax_le using 1
      ring
    · have hh1 : 1 ≤ h := by omega
      have hhd : h ≤ d := by omega
      have hdom1 := twoSource_partialSum_domination hk hkn_le ha hT haSrc hTSrc true (by omega)
      have hunc1 := le_source_interarrival_sum (by linarith) hTSrc1
        (by omega : 1 ≤ sourceCount src true (k - 1) + 1) (by omega) le_rfl
      have hdiff1 : sourceCount src true n - (sourceCount src true (k - 1) + 1) = d - h := by omega
      rw [hdiff1] at hunc1
      have hdom2 := twoSource_partialSum_domination hk hkn_le ha hT haSrc hTSrc false (by omega)
      have hunc2 := le_source_interarrival_sum (by linarith) hTSrc2
        (by omega : 1 ≤ sourceCount src false (k - 1) + 1) (by omega) le_rfl
      have hdiff2 : sourceCount src false n - (sourceCount src false (k - 1) + 1) = h - 1 := by
        omega
      rw [hdiff2] at hunc2
      have hminimax := twoSource_interarrival_convex_minimax (lam := lam) hα1 hΓa hh1 hhd
      exact hminimax.trans (max_le (le_trans hunc1 hdom1) (le_trans hunc2 hdom2))

end MinimaxInterarrival

/-! ### Two-Source Objective, Threshold, and Worst-Case Bound -/

section TwoSourceBoundTheorem

/-- Two-source concave objective function $f(m)$ (`\label{theo:multibound}`, `main.tex:701`):
$$f(m) \triangleq \frac{2(m + 1)}{\mu} - \frac{m}{\lambda} + 2\Gamma_s (m + 1)^{1/\alpha} +
\Gamma_a (\max(m, 0))^{1/\alpha},$$
which agrees identically with $2(m + 1)/\mu - m/\lambda + 2\Gamma_s (m + 1)^{1/\alpha} +
\Gamma_a m^{1/\alpha}$ for all $m \ge 0$ and guards the boundary point $m = -1/2$ ($k = n$). -/
noncomputable def twoSourceObjective (μ lam α Γs Γa m : ℝ) : ℝ :=
  2 * (m + 1) / μ - m / lam + 2 * Γs * ((m + 1) ^ (1 / α)) + Γa * ((max m 0) ^ (1 / α))

lemma twoSourceObjective_apply (μ lam α Γs Γa m : ℝ) :
    twoSourceObjective μ lam α Γs Γa m =
      2 * (m + 1) / μ - m / lam + 2 * Γs * ((m + 1) ^ (1 / α)) +
        Γa * ((max m 0) ^ (1 / α)) := by
  simp [twoSourceObjective]

lemma twoSourceObjective_of_nonneg (μ lam α Γs Γa : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    twoSourceObjective μ lam α Γs Γa m =
      2 * (m + 1) / μ - m / lam + 2 * Γs * ((m + 1) ^ (1 / α)) + Γa * (m ^ (1 / α)) := by
  simp [twoSourceObjective, max_eq_left hm]

/-- Continuous derivative threshold $l$ (`\label{theo:multibound}`, `main.tex:703`):
$$l \triangleq \left(\frac{\alpha(1/\lambda - 2/\mu)}{\Gamma_a + 2\Gamma_s}\right)
^{\alpha/(1 - \alpha)}.$$ -/
noncomputable def twoSourceThreshold (μ lam α Γs Γa : ℝ) : ℝ :=
  ((α * (1 / lam - 2 / μ)) / (Γa + 2 * Γs)) ^ (α / (1 - α))

lemma twoSourceThreshold_apply (μ lam α Γs Γa : ℝ) :
    twoSourceThreshold μ lam α Γs Γa =
      ((α * (1 / lam - 2 / μ)) / (Γa + 2 * Γs)) ^ (α / (1 - α)) := by
  simp [twoSourceThreshold]

/-- Half-integer numerators $u \in \mathbb{Z}$ ($m = u / 2$) representing the candidate grid
$\mathcal{D} \cap [0, n/2 - 1] = \{\lfloor l \rfloor - 1, \lfloor l \rfloor - 1/2,
\lfloor l \rfloor, \lfloor l \rfloor + 1/2, \lfloor l \rfloor + 1\} \cap [0, n/2 - 1]$. -/
noncomputable def twoSourceCandidateGrid (n : ℕ) (l : ℝ) : Finset ℤ :=
  let L : ℤ := ⌊l⌋
  ({2 * L - 2, 2 * L - 1, 2 * L, 2 * L + 1, 2 * L + 2} : Finset ℤ).filter
    (fun u ↦ 0 ≤ u ∧ u ≤ (n : ℤ) - 2)

lemma mem_twoSourceCandidateGrid_iff {n : ℕ} {l : ℝ} {u : ℤ} :
    u ∈ twoSourceCandidateGrid n l ↔
      u ∈ ({2 * ⌊l⌋ - 2, 2 * ⌊l⌋ - 1, 2 * ⌊l⌋, 2 * ⌊l⌋ + 1, 2 * ⌊l⌋ + 2} : Finset ℤ) ∧
        0 ≤ u ∧ u ≤ (n : ℤ) - 2 := by
  simp [twoSourceCandidateGrid]

/-- Two-source worst-case system-time upper bound:
$$\max\left\{f(-1/2), f(n/2 - 1), 0\right\} \quad \text{if } n/2 - 1 \le \lfloor l \rfloor - 1,$$
and
$$\max\left\{f(-1/2), \max_{m \in \mathcal{D} \cap [0, n/2 - 1]} f(m), 0\right\}
\quad \text{otherwise}.$$ -/
noncomputable def twoSourceBound (n : ℕ) (μ lam α Γs Γa : ℝ) : ℝ :=
  let f := twoSourceObjective μ lam α Γs Γa
  let l := twoSourceThreshold μ lam α Γs Γa
  if (n : ℝ) / 2 - 1 ≤ (⌊l⌋ : ℝ) - 1 then
    max (f (-1 / 2)) (max (f ((n : ℝ) / 2 - 1)) 0)
  else
    let grid := twoSourceCandidateGrid n l
    let mStarVal := if h : grid.Nonempty then
      grid.sup' h (fun u ↦ f ((u : ℝ) / 2))
    else 0
    max (f (-1 / 2)) (max mStarVal 0)

lemma zero_le_twoSourceBound (n : ℕ) (μ lam α Γs Γa : ℝ) :
    0 ≤ twoSourceBound n μ lam α Γs Γa := by
  simp only [twoSourceBound]
  split_ifs <;> exact le_max_of_le_right (le_max_right _ _)

lemma twoSourceObjective_negHalf_le_twoSourceBound (n : ℕ) (μ lam α Γs Γa : ℝ) :
    twoSourceObjective μ lam α Γs Γa (-1 / 2) ≤ twoSourceBound n μ lam α Γs Γa := by
  simp only [twoSourceBound]
  split_ifs <;> exact le_max_left _ _

private lemma concaveOn_twoSourceObjective {μ lam α Γs Γa : ℝ} (hα1 : 1 < α)
    (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    ConcaveOn ℝ (Set.Ici 0) (twoSourceObjective μ lam α Γs Γa) := by
  have hp0 : 0 ≤ 1 / α := by positivity
  have hp1 : 1 / α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hconc := Real.concaveOn_rpow hp0 hp1
  have hconc_shift : ConcaveOn ℝ (Set.Ici 0) (fun m : ℝ ↦ (m + 1) ^ (1 / α)) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx1 : x + 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx])
    have hy1 : y + 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hy])
    have harg : a • (x + 1) + b • (y + 1) = (a • x + b • y) + 1 := by
      simp only [smul_eq_mul]
      calc a * (x + 1) + b * (y + 1) = a * x + b * y + (a + b) := by ring
        _ = a * x + b * y + 1 := by rw [hab]
    have h2 := hconc.2 hx1 hy1 ha hb hab
    rw [harg] at h2
    exact h2
  have h1 : ConcaveOn ℝ (Set.Ici 0) (fun m : ℝ ↦ (2 * Γs) * ((m + 1) ^ (1 / α))) :=
    hconc_shift.smul (by positivity)
  have h2 : ConcaveOn ℝ (Set.Ici 0) (fun m : ℝ ↦ Γa * (m ^ (1 / α))) :=
    hconc.smul (le_of_lt hΓa)
  have hlin : ConcaveOn ℝ (Set.Ici 0) (fun m : ℝ ↦ (2 / μ - 1 / lam) * m + 2 / μ) :=
    ((LinearMap.mulLeft ℝ (2 / μ - 1 / lam)).concaveOn (convex_Ici 0)).add_const (2 / μ)
  have htot := (hlin.add h1).add h2
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : 0 ≤ a * x + b * y :=
    add_nonneg (mul_nonneg ha (Set.mem_Ici.mp hx)) (mul_nonneg hb (Set.mem_Ici.mp hy))
  have hval := htot.2 hx hy ha hb hab
  simp only [smul_eq_mul, Pi.add_apply] at hval ⊢
  rw [twoSourceObjective_of_nonneg μ lam α Γs Γa (Set.mem_Ici.mp hx),
    twoSourceObjective_of_nonneg μ lam α Γs Γa (Set.mem_Ici.mp hy),
    twoSourceObjective_of_nonneg μ lam α Γs Γa hxy]
  linarith [show a * ((2 / μ - 1 / lam) * x + 2 / μ) + b * ((2 / μ - 1 / lam) * y + 2 / μ) =
      (2 / μ - 1 / lam) * (a * x + b * y) + 2 / μ by
    calc a * ((2 / μ - 1 / lam) * x + 2 / μ) + b * ((2 / μ - 1 / lam) * y + 2 / μ)
        = (2 / μ - 1 / lam) * (a * x + b * y) + (a + b) * (2 / μ) := by ring
      _ = (2 / μ - 1 / lam) * (a * x + b * y) + 2 / μ := by rw [hab, one_mul],
    show a * (2 * (x + 1) / μ - x / lam) + b * (2 * (y + 1) / μ - y / lam) =
      a * ((2 / μ - 1 / lam) * x + 2 / μ) + b * ((2 / μ - 1 / lam) * y + 2 / μ) by ring,
    show 2 * (a * x + b * y + 1) / μ - (a * x + b * y) / lam =
      (2 / μ - 1 / lam) * (a * x + b * y) + 2 / μ by ring]

private lemma hasDerivAt_twoSourceObjective {μ lam α Γs Γa m : ℝ} (hα : α ≠ 0) (hm : 0 < m) :
    HasDerivAt (twoSourceObjective μ lam α Γs Γa)
      (2 / μ - 1 / lam + (1 / α) * (2 * Γs * ((m + 1) ^ ((1 - α) / α)) +
        Γa * (m ^ ((1 - α) / α)))) m := by
  have hexp : 1 / α - 1 = (1 - α) / α := by
    field_simp
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ (1 / α))
      ((1 / α) * ((m + 1) ^ ((1 - α) / α))) m := by
    have hshift : HasDerivAt (fun x : ℝ ↦ x + 1) 1 m := (hasDerivAt_id m).add_const 1
    have hpow := Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl (by linarith : m + 1 ≠ 0))
    rw [hexp] at hpow
    have hcomp := hpow.comp m hshift
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (1 / α))
      ((1 / α) * (m ^ ((1 - α) / α))) m := by
    have hpow := Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl (ne_of_gt hm))
    rw [hexp] at hpow
    exact hpow
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 / μ - 1 / lam) * x + 2 / μ) (2 / μ - 1 / lam) m := by
    simpa using ((hasDerivAt_id m).const_mul (2 / μ - 1 / lam)).add_const (2 / μ)
  have hcomb : HasDerivAt
      (fun x : ℝ ↦ ((2 / μ - 1 / lam) * x + 2 / μ) +
        2 * Γs * ((x + 1) ^ (1 / α)) + Γa * (x ^ (1 / α)))
      (2 / μ - 1 / lam + (1 / α) * (2 * Γs * ((m + 1) ^ ((1 - α) / α)) +
        Γa * (m ^ ((1 - α) / α)))) m := by
    convert (hlin.add (h1.const_mul (2 * Γs))).add (h2.const_mul Γa) using 1
    ring
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hm] with x hx
  rw [twoSourceObjective_of_nonneg μ lam α Γs Γa (le_of_lt hx)]
  ring

private lemma twoSourceThreshold_pos {μ lam α Γs Γa : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hstab : 2 * lam / μ < 1) (hα1 : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    0 < twoSourceThreshold μ lam α Γs Γa := by
  have hrate : 0 < 1 / lam - 2 / μ := by
    have hlt : 2 * lam < μ := (div_lt_one hμ).mp hstab
    rw [sub_pos, div_lt_div_iff₀ hμ hlam]
    linarith
  have hbase : 0 < (α * (1 / lam - 2 / μ)) / (Γa + 2 * Γs) := by positivity
  exact Real.rpow_pos_of_pos hbase _

private lemma twoSourceThreshold_rpow_eq {μ lam α Γs Γa : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hstab : 2 * lam / μ < 1) (hα1 : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    (twoSourceThreshold μ lam α Γs Γa) ^ ((1 - α) / α) =
      (α * (1 / lam - 2 / μ)) / (Γa + 2 * Γs) := by
  have hrate : 0 < 1 / lam - 2 / μ := by
    have hlt : 2 * lam < μ := (div_lt_one hμ).mp hstab
    rw [sub_pos, div_lt_div_iff₀ hμ hlam]
    linarith
  have hbase : 0 < (α * (1 / lam - 2 / μ)) / (Γa + 2 * Γs) := by positivity
  rw [twoSourceThreshold_apply, ← Real.rpow_mul (le_of_lt hbase)]
  have hexp : α / (1 - α) * ((1 - α) / α) = 1 := by
    have hα0 : α ≠ 0 := by linarith
    have h1α : 1 - α ≠ 0 := by linarith
    field_simp
  rw [hexp, Real.rpow_one]

private lemma twoSourceObjective_antitone_on_ge_threshold {μ lam α Γs Γa : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hstab : 2 * lam / μ < 1) (hα1 : 1 < α)
    (hΓs : 0 < Γs) (hΓa : 0 < Γa) {x y : ℝ}
    (hxl : twoSourceThreshold μ lam α Γs Γa ≤ x) (hxy : x ≤ y) :
    twoSourceObjective μ lam α Γs Γa y ≤ twoSourceObjective μ lam α Γs Γa x := by
  by_cases hxeq : x = y
  · subst hxeq; exact le_rfl
  · have hlt : x < y := lt_of_le_of_ne hxy hxeq
    have hl_pos := twoSourceThreshold_pos hlam hμ hstab hα1 hΓs hΓa
    have hx_pos : 0 < x := lt_of_lt_of_le hl_pos hxl
    have hconc := concaveOn_twoSourceObjective (μ := μ) (lam := lam) hα1 hΓs hΓa
    have hd := hasDerivAt_twoSourceObjective (μ := μ) (lam := lam) (α := α) (Γs := Γs) (Γa := Γa)
      (by linarith) hx_pos
    have hslope := hconc.slope_le_deriv (Set.mem_Ici.mpr (le_of_lt hx_pos))
      (Set.mem_Ici.mpr (by linarith)) hlt hd.differentiableAt
    rw [hd.deriv] at hslope
    have hexp_neg : (1 - α) / α < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    set l := twoSourceThreshold μ lam α Γs Γa
    have hl_rpow := twoSourceThreshold_rpow_eq hlam hμ hstab hα1 hΓs hΓa
    have h1 : (x + 1) ^ ((1 - α) / α) < l ^ ((1 - α) / α) :=
      Real.rpow_lt_rpow_of_neg hl_pos (by linarith) hexp_neg
    have h2 : x ^ ((1 - α) / α) ≤ l ^ ((1 - α) / α) :=
      Real.rpow_le_rpow_of_nonpos hl_pos hxl (le_of_lt hexp_neg)
    have hderiv_nonpos :
        2 / μ - 1 / lam + (1 / α) * (2 * Γs * ((x + 1) ^ ((1 - α) / α)) +
          Γa * (x ^ ((1 - α) / α))) ≤ 0 := by
      have hα_pos : 0 < 1 / α := by positivity
      have hsum_lt : 2 * Γs * ((x + 1) ^ ((1 - α) / α)) + Γa * (x ^ ((1 - α) / α)) ≤
          (Γa + 2 * Γs) * (l ^ ((1 - α) / α)) := by
        nlinarith [le_of_lt h1]
      have hprod : (1 / α) * ((Γa + 2 * Γs) * (l ^ ((1 - α) / α))) = 1 / lam - 2 / μ := by
        rw [hl_rpow]
        have hα0 : α ≠ 0 := by linarith
        have hΓ0 : Γa + 2 * Γs ≠ 0 := by linarith
        field_simp
      nlinarith
    have hslope_nonpos : slope (twoSourceObjective μ lam α Γs Γa) x y ≤ 0 :=
      hslope.trans hderiv_nonpos
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hslope_nonpos
    linarith

private lemma twoSourceObjective_monotone_on_le_threshold_sub_one {μ lam α Γs Γa : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hstab : 2 * lam / μ < 1) (hα1 : 1 < α)
    (hΓs : 0 < Γs) (hΓa : 0 < Γa) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hyl : y ≤ twoSourceThreshold μ lam α Γs Γa - 1) :
    twoSourceObjective μ lam α Γs Γa x ≤ twoSourceObjective μ lam α Γs Γa y := by
  by_cases hxeq : x = y
  · subst hxeq; exact le_rfl
  · have hlt : x < y := lt_of_le_of_ne hxy hxeq
    have hy_pos : 0 < y := lt_of_le_of_lt hx0 hlt
    have hconc := concaveOn_twoSourceObjective (μ := μ) (lam := lam) hα1 hΓs hΓa
    have hd := hasDerivAt_twoSourceObjective (μ := μ) (lam := lam) (α := α) (Γs := Γs) (Γa := Γa)
      (by linarith) hy_pos
    have hslope := hconc.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hx0)
      (Set.mem_Ici.mpr (le_of_lt hy_pos)) hlt hd
    have hexp_neg : (1 - α) / α < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    set l := twoSourceThreshold μ lam α Γs Γa
    have hl_rpow := twoSourceThreshold_rpow_eq hlam hμ hstab hα1 hΓs hΓa
    have h1 : l ^ ((1 - α) / α) ≤ (y + 1) ^ ((1 - α) / α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith : 0 < y + 1) (by linarith) (le_of_lt hexp_neg)
    have h2 : l ^ ((1 - α) / α) < y ^ ((1 - α) / α) :=
      Real.rpow_lt_rpow_of_neg hy_pos (by linarith) hexp_neg
    have hderiv_nonneg :
        0 ≤ 2 / μ - 1 / lam + (1 / α) * (2 * Γs * ((y + 1) ^ ((1 - α) / α)) +
          Γa * (y ^ ((1 - α) / α))) := by
      have hα_pos : 0 < 1 / α := by positivity
      have hsum_gt : (Γa + 2 * Γs) * (l ^ ((1 - α) / α)) ≤
          2 * Γs * ((y + 1) ^ ((1 - α) / α)) + Γa * (y ^ ((1 - α) / α)) := by
        nlinarith [le_of_lt h2]
      have hprod : (1 / α) * ((Γa + 2 * Γs) * (l ^ ((1 - α) / α))) = 1 / lam - 2 / μ := by
        rw [hl_rpow]
        have hα0 : α ≠ 0 := by linarith
        have hΓ0 : Γa + 2 * Γs ≠ 0 := by linarith
        field_simp
      nlinarith
    have hslope_nonneg : 0 ≤ slope (twoSourceObjective μ lam α Γs Γa) x y :=
      hderiv_nonneg.trans hslope
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hslope_nonneg
    linarith

private lemma service_last_le_twoSourceObjective_negHalf {μ lam α Γs Γa : ℝ}
    (hlam : 0 < lam) (hα1 : 1 < α) (hΓs : 0 < Γs) :
    1 / μ + Γs ≤ twoSourceObjective μ lam α Γs Γa (-1 / 2) := by
  have hmax0 : max (-1 / 2 : ℝ) 0 = 0 := max_eq_right (by norm_num)
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  have hp : 1 / α ≠ 0 := one_div_ne_zero (by linarith)
  rw [twoSourceObjective_apply, hmax0, h1, Real.zero_rpow hp, mul_zero, add_zero]
  have hpow : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / α) := by
    have hlt1 : 1 / α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hlt1
  have hsub_lam : 2 * (1 / 2 : ℝ) / μ - -1 / 2 / lam = 1 / μ + 1 / (2 * lam) := by ring
  rw [hsub_lam]
  have hlam_pos : 0 < 1 / (2 * lam) := by positivity
  have hΓpow : Γs < 2 * Γs * ((1 / 2 : ℝ) ^ (1 / α)) := by
    nlinarith [mul_lt_mul_of_pos_left hpow hΓs]
  linarith

private lemma twoSourceObjective_halfInt_le_twoSourceBound {n : ℕ}
    {μ lam α Γs Γa : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hstab : 2 * lam / μ < 1)
    (hα1 : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa)
    {u : ℤ} (hu0 : 0 ≤ u) (hun : u ≤ (n : ℤ) - 2) :
    twoSourceObjective μ lam α Γs Γa ((u : ℝ) / 2) ≤ twoSourceBound n μ lam α Γs Γa := by
  set f := twoSourceObjective μ lam α Γs Γa
  set l := twoSourceThreshold μ lam α Γs Γa
  set L : ℤ := ⌊l⌋
  have hl_pos := twoSourceThreshold_pos hlam hμ hstab hα1 hΓs hΓa
  have hL_nonneg : 0 ≤ L := Int.floor_nonneg.mpr (le_of_lt hl_pos)
  have hL_le : (L : ℝ) ≤ l := Int.floor_le l
  have hl_lt : l < (L : ℝ) + 1 := Int.lt_floor_add_one l
  have hm0 : 0 ≤ (u : ℝ) / 2 := by positivity
  have hmn : (u : ℝ) / 2 ≤ (n : ℝ) / 2 - 1 := by
    have hu_le : (u : ℝ) ≤ (n : ℝ) - 2 := by exact_mod_cast hun
    linarith
  rw [twoSourceBound]
  split_ifs with hbranch
  · have hmono := twoSourceObjective_monotone_on_le_threshold_sub_one hlam hμ hstab hα1
      hΓs hΓa hm0 hmn (by linarith)
    exact hmono.trans (le_max_of_le_right (le_max_left _ _))
  · push Not at hbranch
    have hL_lt_n : 2 * L - 1 ≤ (n : ℤ) - 2 := by
      have hcast : ((2 * L - 1 : ℤ) : ℝ) < ((n : ℤ) - 1 : ℝ) := by
        push_cast
        have : (L : ℝ) - 1 < (n : ℝ) / 2 - 1 := hbranch
        linarith
      have hlt_z : 2 * L - 1 < (n : ℤ) - 1 := by exact_mod_cast hcast
      omega
    have hgrid_ne : (twoSourceCandidateGrid n l).Nonempty := by
      by_cases hL1 : 1 ≤ L
      · refine ⟨2 * L - 1, mem_twoSourceCandidateGrid_iff.mpr ⟨?_, by omega, hL_lt_n⟩⟩
        simp [L]
      · have hL0 : L = 0 := by omega
        refine ⟨2 * L, mem_twoSourceCandidateGrid_iff.mpr ⟨?_, by omega, by omega⟩⟩
        simp [L]
    dsimp only
    rw [dite_eq_left hgrid_ne]
    suffices h_cand : ∃ c ∈ twoSourceCandidateGrid n l, f ((u : ℝ) / 2) ≤ f ((c : ℝ) / 2) by
      obtain ⟨c, hc, hfc⟩ := h_cand
      have hsup_le := Finset.le_sup' (fun v : ℤ ↦ f ((v : ℝ) / 2)) hc
      exact hfc.trans (hsup_le.trans (le_max_of_le_right (le_max_left _ _)))
    by_cases hu_low : u ≤ 2 * L - 2
    · refine ⟨2 * L - 2, mem_twoSourceCandidateGrid_iff.mpr ⟨by simp [L], by omega, by omega⟩, ?_⟩
      have hle_L1 : ((u : ℝ) / 2) ≤ (((2 * L - 2 : ℤ) : ℝ) / 2) := by
        have : (u : ℝ) ≤ ((2 * L - 2 : ℤ) : ℝ) := by exact_mod_cast hu_low
        linarith
      have hL1_le_l1 : (((2 * L - 2 : ℤ) : ℝ) / 2) ≤ l - 1 := by
        push_cast
        linarith
      exact twoSourceObjective_monotone_on_le_threshold_sub_one hlam hμ hstab hα1 hΓs hΓa
        hm0 hle_L1 hL1_le_l1
    · by_cases hu_high : 2 * L + 2 ≤ u
      · refine ⟨2 * L + 2, mem_twoSourceCandidateGrid_iff.mpr ⟨by simp [L], by omega, by omega⟩, ?_⟩
        have hl_le_L1 : l ≤ (((2 * L + 2 : ℤ) : ℝ) / 2) := by
          push_cast
          linarith
        have hL1_le_u : (((2 * L + 2 : ℤ) : ℝ) / 2) ≤ (u : ℝ) / 2 := by
          have : ((2 * L + 2 : ℤ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_high
          linarith
        exact twoSourceObjective_antitone_on_ge_threshold hlam hμ hstab hα1 hΓs hΓa
          hl_le_L1 hL1_le_u
      · refine ⟨u, mem_twoSourceCandidateGrid_iff.mpr ⟨?_, hu0, hun⟩, le_rfl⟩
        simp only [mem_insert, mem_singleton]
        omega

/-- **Two-source FCFS system-time upper bound** (`\label{theo:multibound}`,
`main.tex:699-720`): in a single-server FCFS queue fed by two symmetric sources
($\lambda > 0, \mu > 0, 2\lambda/\mu < 1$, $\alpha > 1$ generalizing $\alpha \in (1, 2]$,
$\Gamma_s > 0, \Gamma_a > 0$) with $\mathbf{X}_n \in \mathcal{U}_s$ and
$\mathbf{T}^{(s)}_{e_s(n)} \in \mathcal{U}_a^s$ ($s \in \{\text{true}, \text{false}\}$), the
system time $S_n$ satisfies `systemTime X T n ≤ twoSourceBound n μ lam α Γs Γa`. -/
theorem twoSource_systemTime_le_bound {a T X : ℕ → ℝ} {src : ℕ → Bool}
    {aSrc TSrc : Bool → ℕ → ℝ} {n : ℕ} {μ lam α Γs Γa : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hstab : 2 * lam / μ < 1)
    (hα1 : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa)
    (ha : MonotoneOn a (Icc 1 n)) (hT : ∀ i ∈ Icc 2 n, T i = a i - a (i - 1))
    (haSrc : ∀ i ∈ Icc 1 n, aSrc (src i) (sourceCount src (src i) i) = a i)
    (hTSrc : ∀ s : Bool, ∀ j ∈ Icc 2 (sourceCount src s n),
      TSrc s j = aSrc s j - aSrc s (j - 1))
    (hX : X ∈ serviceUncertaintySet n μ α Γs)
    (hTSrc1 : TSrc true ∈ twoSourceInterarrivalUncertaintySet (sourceCount src true n) lam α Γa)
    (hTSrc2 : TSrc false ∈ twoSourceInterarrivalUncertaintySet (sourceCount src false n) lam α Γa) :
    systemTime X T n ≤ twoSourceBound n μ lam α Γs Γa := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [systemTime_zero]
    exact zero_le_twoSourceBound 0 μ lam α Γs Γa
  · have hn1 : 1 ≤ n := by omega
    rw [systemTime_le_iff X T hn1]
    intro k hk
    rw [mem_Icc] at hk
    have hXbound := sum_le_of_mem_serviceUncertaintySet hX (mem_Icc.mpr hk)
    by_cases hkn : k = n
    · subst k
      have hTempty : ∑ i ∈ Icc (n + 1) n, T i = 0 := by simp
      have hX_last : ∑ i ∈ Icc n n, X i ≤ 1 / μ + Γs := by
        simpa [Real.one_rpow] using hXbound
      rw [hTempty, sub_zero]
      exact hX_last.trans ((service_last_le_twoSourceObjective_negHalf hlam hα1 hΓs).trans
        (twoSourceObjective_negHalf_le_twoSourceBound n μ lam α Γs Γa))
    · have hk_lt : k ≤ n - 1 := by omega
      have hTbound := twoSource_suffix_interarrival_lower_bound hk.1 hk_lt hα1 hΓa
        ha hT haSrc hTSrc hTSrc1 hTSrc2
      set u : ℤ := (n : ℤ) - (k : ℤ) - 1
      have hu0 : 0 ≤ u := by omega
      have hun : u ≤ (n : ℤ) - 2 := by omega
      have hobj_le :
          (((n - k + 1 : ℕ) : ℝ) / μ + Γs * (((n - k + 1 : ℕ) : ℝ) ^ (1 / α))) -
            (((n - k - 1 : ℕ) : ℝ) / (2 * lam) -
              Γa * ((((n - k - 1 : ℕ) : ℝ) / 2) ^ (1 / α))) ≤
          twoSourceObjective μ lam α Γs Γa ((u : ℝ) / 2) := by
        have hcast_u : ((n - k - 1 : ℕ) : ℝ) = (u : ℝ) := by
          have hz : ((n - k - 1 : ℕ) : ℤ) = u := by dsimp [u]; omega
          exact_mod_cast hz
        have hcast_nk1 : ((n - k + 1 : ℕ) : ℝ) = (u : ℝ) + 2 := by
          have hz : ((n - k + 1 : ℕ) : ℤ) = u + 2 := by dsimp [u]; omega
          exact_mod_cast hz
        have hhalf_nonneg : 0 ≤ (u : ℝ) / 2 := by positivity
        rw [twoSourceObjective_of_nonneg μ lam α Γs Γa hhalf_nonneg, hcast_u, hcast_nk1]
        have h2mul : ((u : ℝ) + 2) ^ (1 / α) =
            (2 : ℝ) ^ (1 / α) * (((u : ℝ) / 2 + 1) ^ (1 / α)) := by
          have : (u : ℝ) + 2 = 2 * ((u : ℝ) / 2 + 1) := by ring
          rw [this, Real.mul_rpow (by norm_num) (by positivity)]
        have h2pow_le : (2 : ℝ) ^ (1 / α) ≤ 2 := by
          have hp1 : 1 / α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp1
        have hpow_nonneg : 0 ≤ ((u : ℝ) / 2 + 1) ^ (1 / α) := by positivity
        have hterm_le : Γs * (((u : ℝ) + 2) ^ (1 / α)) ≤
            2 * Γs * (((u : ℝ) / 2 + 1) ^ (1 / α)) := by
          rw [h2mul]
          calc Γs * ((2 : ℝ) ^ (1 / α) * (((u : ℝ) / 2 + 1) ^ (1 / α)))
              = (Γs * (2 : ℝ) ^ (1 / α)) * (((u : ℝ) / 2 + 1) ^ (1 / α)) := by ring
            _ ≤ (Γs * 2) * (((u : ℝ) / 2 + 1) ^ (1 / α)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2pow_le (le_of_lt hΓs)) hpow_nonneg
            _ = 2 * Γs * (((u : ℝ) / 2 + 1) ^ (1 / α)) := by ring
        have hlin1 : ((u : ℝ) + 2) / μ = 2 * ((u : ℝ) / 2 + 1) / μ := by ring
        have hlin2 : (u : ℝ) / (2 * lam) = ((u : ℝ) / 2) / lam := by ring
        linarith
      have hgrid_le := twoSourceObjective_halfInt_le_twoSourceBound hlam hμ hstab hα1
        hΓs hΓa hu0 hun
      linarith

/-- **Two-source worst-case supremum bound** (`\label{theo:multibound}`,
`main.tex:706-716`): the supremum of `systemTime X T n` over all admissible two-source trajectories
`(X, T) ∈ \mathcal{U}_s \times (\mathcal{U}_a^1, \mathcal{U}_a^2)` is at most
`twoSourceBound n μ lam α Γs Γa` (for all $\alpha > 1$, generalizing $\alpha \in (1, 2]$). -/
theorem twoSource_worstCase_le_bound {n : ℕ} {μ lam α Γs Γa : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hstab : 2 * lam / μ < 1)
    (hα1 : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    sSup { v : ℝ | ∃ (a T X : ℕ → ℝ) (src : ℕ → Bool) (aSrc TSrc : Bool → ℕ → ℝ),
      MonotoneOn a (Icc 1 n) ∧
      (∀ i ∈ Icc 2 n, T i = a i - a (i - 1)) ∧
      (∀ i ∈ Icc 1 n, aSrc (src i) (sourceCount src (src i) i) = a i) ∧
      (∀ s : Bool, ∀ j ∈ Icc 2 (sourceCount src s n), TSrc s j = aSrc s j - aSrc s (j - 1)) ∧
      X ∈ serviceUncertaintySet n μ α Γs ∧
      TSrc true ∈ twoSourceInterarrivalUncertaintySet (sourceCount src true n) lam α Γa ∧
      TSrc false ∈ twoSourceInterarrivalUncertaintySet (sourceCount src false n) lam α Γa ∧
      v = systemTime X T n } ≤ twoSourceBound n μ lam α Γs Γa := by
  refine csSup_le ?_ ?_
  · refine ⟨systemTime (fun _ ↦ 1 / μ) (fun _ ↦ 1 / lam) n,
      fun i ↦ (i : ℝ) / lam, fun _ ↦ 1 / lam, fun _ ↦ 1 / μ, fun _ ↦ true,
      fun _ j ↦ (j : ℝ) / lam, fun _ _ ↦ 1 / lam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro i _ j _ hij
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (le_of_lt hlam)
    · intro i hi
      dsimp only
      have hi1 : 1 ≤ i := by
        have := (mem_Icc.mp hi).1
        omega
      rw [Nat.cast_sub hi1, Nat.cast_one]
      field_simp
      ring
    · intro i _
      have hcnt : sourceCount (fun _ ↦ true) true i = i := by simp [sourceCount]
      rw [hcnt]
    · intro s j hj
      dsimp only
      have hj1 : 1 ≤ j := by
        have := (mem_Icc.mp hj).1
        omega
      rw [Nat.cast_sub hj1, Nat.cast_one]
      field_simp
      ring
    · rw [mem_serviceUncertaintySet_iff]
      intro k hk
      have hk' := mem_Icc.mp hk
      have hsum : ∑ i ∈ Icc k n, (1 / μ : ℝ) = ((n - k + 1 : ℕ) : ℝ) / μ := by
        simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv, one_mul]
        congr 1
        norm_cast
        omega
      rw [hsum, sub_self, zero_div]
      exact le_of_lt hΓs
    · rw [mem_twoSourceInterarrivalUncertaintySet_iff]
      intro l hl k hkl
      have hk' := mem_Icc.mp hkl
      have hsum : ∑ i ∈ Icc k l, (1 / lam : ℝ) = ((l - k + 1 : ℕ) : ℝ) / lam := by
        simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv, one_mul]
        congr 1
        norm_cast
        omega
      rw [hsum, sub_self, zero_div]
      linarith
    · rw [mem_twoSourceInterarrivalUncertaintySet_iff]
      intro l hl
      have hcnt : sourceCount (fun _ ↦ true) false n = 0 := by simp [sourceCount]
      rw [hcnt, mem_Icc] at hl
      omega
  · rintro v ⟨a, T, X, src, aSrc, TSrc, ha, hT, haSrc, hTSrc, hX, hTSrc1, hTSrc2, rfl⟩
    exact twoSource_systemTime_le_bound hlam hμ hstab hα1 hΓs hΓa
      ha hT haSrc hTSrc hX hTSrc1 hTSrc2

end TwoSourceBoundTheorem

/-! ### Source Erratum Counterexample and Intended-Domain Non-Vacuity Witness -/

section ErratumAndSanity

/-- **Source erratum counterexample (`\label{theo:multibound}`, `main.tex:701, 713-715`,
`README.md#formalization-notes`)**: at $k = n$ ($m = -1/2$), $-1/2 < 0$ lies outside $[0, \infty)$,
and for
$\alpha = 3/2, \mu = 1, \lambda = 1/4, \Gamma_s = 1, \Gamma_a = 20$ (satisfying all standing
hypotheses $\lambda > 0, \mu > 0, 2\lambda/\mu = 1/2 < 1, \alpha \in (1, 2], \Gamma_s > 0,
\Gamma_a > 0$), the unguarded expression
$f_{\mathrm{raw}}(-1/2) = 2(-1/2 + 1)/\mu - (-1/2)/\lambda + 2\Gamma_s (-1/2 + 1)^{1/\alpha} +
\Gamma_a (-1/2)^{1/\alpha}$ is strictly negative, so for $n = 1$ (where $n/2 - 1 = -1/2$) the
unguarded two-source bound $\max\{f_{\mathrm{raw}}(-1/2), 0\} = 0$ is strictly smaller than
$S_1 = X_1 = 2$ on the valid trajectory $X \equiv 2 \in \mathcal{U}_s$, whereas the guarded
`twoSourceObjective` satisfies $1/\mu + \Gamma_s \le \text{twoSourceObjective}(-1/2)$. -/
theorem twoSourceObjective_raw_negHalf_counterexample :
    (-1 / 2 : ℝ) < 0 ∧
    (let μ : ℝ := 1
     let lam : ℝ := 1 / 4
     let α : ℝ := 3 / 2
     let Γs : ℝ := 1
     let Γa : ℝ := 20
     let m : ℝ := -1 / 2
     let fRaw : ℝ → ℝ := fun r ↦
       2 * (r + 1) / μ - r / lam + 2 * Γs * ((r + 1) ^ (1 / α)) + Γa * (r ^ (1 / α))
     fRaw m < 0 ∧
       (fun _ : ℕ ↦ (2 : ℝ)) ∈ serviceUncertaintySet 1 μ α Γs ∧
       max (fRaw m) 0 < systemTime (fun _ ↦ 2) (fun _ ↦ 4) 1 ∧
       0 < 1 / μ + Γs ∧
       1 / μ + Γs ≤ twoSourceObjective μ lam α Γs Γa m) := by
  refine ⟨by norm_num, ?_⟩
  dsimp only
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hexp : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  have hneg_rpow : (-1 / 2 : ℝ) ^ (2 / 3 : ℝ) =
      ((1 / 2 : ℝ) ^ (2 / 3 : ℝ)) * (-1 / 2) := by
    rw [Real.rpow_def_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
      Real.rpow_def_of_pos (by norm_num : (1 / 2 : ℝ) > 0)]
    have hlog : Real.log (-1 / 2 : ℝ) = Real.log (1 / 2 : ℝ) := by
      rw [← Real.log_neg_eq_log]
      norm_num
    have hcos : Real.cos ((2 / 3 : ℝ) * Real.pi) = -1 / 2 := by
      have harg : (2 / 3 : ℝ) * Real.pi = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    rw [hlog, hcos]
  have hhalf_gt : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
    have hlt : (2 / 3 : ℝ) < 1 := by norm_num
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hlt
  have hraw_neg :
      2 * ((-1 / 2 : ℝ) + 1) / 1 - (-1 / 2 : ℝ) / (1 / 4) +
        2 * 1 * (((-1 / 2 : ℝ) + 1) ^ (1 / (3 / 2 : ℝ))) +
        20 * ((-1 / 2 : ℝ) ^ (1 / (3 / 2 : ℝ))) < 0 := by
    rw [h1, hexp, hneg_rpow]
    linarith
  have hX_mem : (fun _ : ℕ ↦ (2 : ℝ)) ∈ serviceUncertaintySet 1 1 (3 / 2) 1 := by
    rw [mem_serviceUncertaintySet_iff]
    intro k hk
    have hk1 : k = 1 := by
      rcases mem_Icc.mp hk with ⟨hk1, hk2⟩
      omega
    subst hk1
    norm_num [Icc_self]
  have hS1 : systemTime (fun _ ↦ 2) (fun _ ↦ 4) 1 = 2 := by
    rw [systemTime_one]
  refine ⟨hraw_neg, hX_mem, ?_, by norm_num, ?_⟩
  · rw [max_eq_right (le_of_lt hraw_neg), hS1]
    norm_num
  · exact service_last_le_twoSourceObjective_negHalf (by norm_num) (by norm_num) (by norm_num)

/-- **Intended-domain non-vacuity witness**: for $n = 4$ updates alternating between two
symmetric sources ($\lambda = 1/4, \mu = 1, \alpha = 2, \Gamma_s = 1, \Gamma_a = 1$, stability
$2\lambda/\mu = 1/2 < 1$) at epochs $a_i = 2i$ with service times $X_i = 1$, all hypotheses of
`twoSource_systemTime_le_bound` hold jointly, `0 < systemTime X T 4`, and
`systemTime X T 4 ≤ twoSourceBound 4 1 (1 / 4) 2 1 1`. -/
theorem twoSource_systemTime_nonvacuous_witness :
    let a : ℕ → ℝ := fun i ↦ 2 * (i : ℝ)
    let T : ℕ → ℝ := fun _ ↦ 2
    let X : ℕ → ℝ := fun _ ↦ 1
    let src : ℕ → Bool := fun i ↦ decide (Odd i)
    let aSrc : Bool → ℕ → ℝ := fun s j ↦ if s then 4 * (j : ℝ) - 2 else 4 * (j : ℝ)
    let TSrc : Bool → ℕ → ℝ := fun _ _ ↦ 4
    MonotoneOn a (Icc 1 4) ∧
    (∀ i ∈ Icc 2 4, T i = a i - a (i - 1)) ∧
    (∀ i ∈ Icc 1 4, aSrc (src i) (sourceCount src (src i) i) = a i) ∧
    (∀ s : Bool, ∀ j ∈ Icc 2 (sourceCount src s 4), TSrc s j = aSrc s j - aSrc s (j - 1)) ∧
    X ∈ serviceUncertaintySet 4 1 2 1 ∧
    TSrc true ∈ twoSourceInterarrivalUncertaintySet (sourceCount src true 4) (1 / 4) 2 1 ∧
    TSrc false ∈ twoSourceInterarrivalUncertaintySet (sourceCount src false 4) (1 / 4) 2 1 ∧
    0 < systemTime X T 4 ∧
    systemTime X T 4 ≤ twoSourceBound 4 1 (1 / 4) 2 1 1 := by
  dsimp only
  have hcnt_true4 : sourceCount (fun k ↦ decide (Odd k)) true 4 = 2 := by decide
  have hcnt_false4 : sourceCount (fun k ↦ decide (Odd k)) false 4 = 2 := by decide
  have h1 : MonotoneOn (fun i : ℕ ↦ 2 * (i : ℝ)) (Icc 1 4) := by
    intro i _ j _ hij
    have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith
  have h2 : ∀ i ∈ Icc (2 : ℕ) 4, (2 : ℝ) = 2 * (i : ℝ) - 2 * ((i - 1 : ℕ) : ℝ) := by
    intro i hi
    rcases mem_Icc.mp hi with ⟨hi2, hi4⟩
    interval_cases i <;> norm_num
  have h3 : ∀ i ∈ Icc (1 : ℕ) 4,
      (if decide (Odd i) = true then
        4 * (sourceCount (fun k ↦ decide (Odd k)) (decide (Odd i)) i : ℝ) - 2
      else 4 * (sourceCount (fun k ↦ decide (Odd k)) (decide (Odd i)) i : ℝ)) = 2 * (i : ℝ) := by
    intro i hi
    rcases mem_Icc.mp hi with ⟨hi1, hi4⟩
    interval_cases i
    · have hd : decide (Odd (1 : ℕ)) = true := by decide
      have hc : sourceCount (fun k ↦ decide (Odd k)) true 1 = 1 := by decide
      simp only [hd, hc, ↓reduceIte, Nat.cast_one]
      norm_num
    · have hd : decide (Odd (2 : ℕ)) = false := by decide
      have hc : sourceCount (fun k ↦ decide (Odd k)) false 2 = 1 := by decide
      simp only [hd, hc, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    · have hd : decide (Odd (3 : ℕ)) = true := by decide
      have hc : sourceCount (fun k ↦ decide (Odd k)) true 3 = 2 := by decide
      simp only [hd, hc, ↓reduceIte, Nat.cast_ofNat]
      norm_num
    · have hd : decide (Odd (4 : ℕ)) = false := by decide
      have hc : sourceCount (fun k ↦ decide (Odd k)) false 4 = 2 := by decide
      simp only [hd, hc, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
      norm_num
  have h4 : ∀ s : Bool, ∀ j ∈ Icc (2 : ℕ) (sourceCount (fun k ↦ decide (Odd k)) s 4),
      (4 : ℝ) = (if s then 4 * (j : ℝ) - 2 else 4 * (j : ℝ)) -
        (if s then 4 * ((j - 1 : ℕ) : ℝ) - 2 else 4 * ((j - 1 : ℕ) : ℝ)) := by
    intro s j hj
    cases s
    · rw [hcnt_false4] at hj
      rcases mem_Icc.mp hj with ⟨hj2, hj2'⟩
      interval_cases j
      norm_num
    · rw [hcnt_true4] at hj
      rcases mem_Icc.mp hj with ⟨hj2, hj2'⟩
      interval_cases j
      norm_num
  have h5 : (fun _ : ℕ ↦ (1 : ℝ)) ∈ serviceUncertaintySet 4 1 2 1 := by
    rw [mem_serviceUncertaintySet_iff]
    intro k hk
    rcases mem_Icc.mp hk with ⟨hk1, hk4⟩
    interval_cases k <;>
      simp only [Nat.reduceSub, Nat.reduceAdd, sum_Icc_succ_top, Nat.reduceLeDiff, Icc_self,
        sum_singleton, Nat.cast_ofNat] <;> norm_num
  have h6 : (fun _ : ℕ ↦ (4 : ℝ)) ∈
      twoSourceInterarrivalUncertaintySet
        (sourceCount (fun k ↦ decide (Odd k)) true 4) (1 / 4) 2 1 := by
    rw [hcnt_true4, mem_twoSourceInterarrivalUncertaintySet_iff]
    intro l hl k hkl
    rcases mem_Icc.mp hl with ⟨hl1, hl2⟩
    rcases mem_Icc.mp hkl with ⟨hk1, hkl'⟩
    interval_cases l <;> interval_cases k <;>
      simp only [Nat.reduceSub, Nat.reduceAdd, sum_Icc_succ_top, Nat.reduceLeDiff, Icc_self,
        sum_singleton, Nat.cast_ofNat] <;> norm_num
  have h7 : (fun _ : ℕ ↦ (4 : ℝ)) ∈
      twoSourceInterarrivalUncertaintySet
        (sourceCount (fun k ↦ decide (Odd k)) false 4) (1 / 4) 2 1 := by
    rw [hcnt_false4, mem_twoSourceInterarrivalUncertaintySet_iff]
    intro l hl k hkl
    rcases mem_Icc.mp hl with ⟨hl1, hl2⟩
    rcases mem_Icc.mp hkl with ⟨hk1, hkl'⟩
    interval_cases l <;> interval_cases k <;>
      simp only [Nat.reduceSub, Nat.reduceAdd, sum_Icc_succ_top, Nat.reduceLeDiff, Icc_self,
        sum_singleton, Nat.cast_ofNat] <;> norm_num
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · have hge := partialSum_sub_le_systemTime (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ (2 : ℝ))
      (k := 4) (n := 4) (by omega) le_rfl
    simp at hge
    linarith
  · exact twoSource_systemTime_le_bound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4 h5 h6 h7

end ErratumAndSanity

end Papers.arxiv_2302_06719
