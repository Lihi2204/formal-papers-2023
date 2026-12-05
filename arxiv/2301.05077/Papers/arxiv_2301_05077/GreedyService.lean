module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Filippi, Gianfranco Guastaroba,
   Lorenzo Peirano, and M. Grazia Speranza, "Incorporating time-dependent demand patterns in the
   optimal location of capacitated charging stations", arXiv:2301.05077 (v1),
   https://arxiv.org/abs/2301.05077v1. Original paper copyright (c) 2023 Carlo Filippi,
   Gianfranco Guastaroba, Lorenzo Peirano, and M. Grazia Speranza, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2301_05077.PartialAllocation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential Greedy Charger Occupancy and Universal `1 - 1 / T` Upper Bound

This module formalizes period-by-period sequential greedy charger occupancy without foreknowledge
for any single-period `SP-CFL` deployment `(y, x)` facing multi-period arrivals `d`, embeds greedy
service into `IsMPPartialAllocation`, and proves the universal worst-case upper bound showing that
at most fraction `1 - 1 / T` of total demand is left unserved.

## Main declarations

- `Papers.arxiv_2301_05077.greedyPoolServedAux`,
  `Papers.arxiv_2301_05077.greedyPoolServed`,
  `Papers.arxiv_2301_05077.sum_activeWindow_greedyPoolServed_le`,
  `Papers.arxiv_2301_05077.greedyPoolServed_eq_min_sub`,
  `Papers.arxiv_2301_05077.div_horizon_mul_sum_le_sum_greedyPoolServed`: Single-pool sequential
  greedy charger occupancy semantics and the `1 / T` horizon service guarantee.
- `Papers.arxiv_2301_05077.spAssignedArrival`, `Papers.arxiv_2301_05077.spGreedyServed`,
  `Papers.arxiv_2301_05077.spGreedyUnserved`,
  `Papers.arxiv_2301_05077.spGreedyUnservedFraction`,
  `Papers.arxiv_2301_05077.spGreedyPartialAllocation`,
  `Papers.arxiv_2301_05077.isMPPartialAllocation_spGreedyPartialAllocation`: Network-level
  sequential greedy service realization and partial-allocation embedding.
- `Papers.arxiv_2301_05077.spGreedyUnservedFraction_le_one_sub_inv`,
  `Papers.arxiv_2301_05077.IsSPOptimal.spGreedyUnservedFraction_le_one_sub_inv`: Universal
  `1 - 1 / T` worst-case unserved-demand upper bound for every feasible and optimal `SP-CFL`
  solution.

## Source correspondence

- Worst-case `1 - 1 / T` upper bound on unserved demand fraction: `\label{sec:WCAnalysis}` and
  `\label{prp:errorbound}` (Section 4, lines 494–506) of `arXiv:2301.05077v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05077

variable {I J K L : Type*}

/-- Sequential period-by-period greedy demand served at period `n : ℕ` by a pool of `cap`
chargers with recharge duration `r`, facing arrival stream `arr : ℕ → ℝ`. In period `n`, the
pool serves as much of `arr n` as permitted by the non-negative remaining capacity after
subtracting active sessions started in earlier periods `s < n` with `n < s + r`. -/
noncomputable def greedyPoolServedAux (r : ℕ) (cap : ℝ) (arr : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (arr n) (max 0 (cap - ∑ s ∈ ((Finset.range n).filter (fun s ↦ n < s + r)).attach,
    greedyPoolServedAux r cap arr s.1))
termination_by n
decreasing_by
  exact Finset.mem_range.mp (Finset.mem_filter.mp s.2).1

/-- Recursive equation characterizing `greedyPoolServedAux`. -/
theorem greedyPoolServedAux_eq (r : ℕ) (cap : ℝ) (arr : ℕ → ℝ) (n : ℕ) :
    greedyPoolServedAux r cap arr n =
      min (arr n) (max 0 (cap - ∑ s ∈ (Finset.range n).filter (fun s ↦ n < s + r),
        greedyPoolServedAux r cap arr s)) := by
  rw [greedyPoolServedAux]
  congr 2
  congr 1
  exact Finset.sum_attach ((Finset.range n).filter (fun s ↦ n < s + r))
    (fun s ↦ greedyPoolServedAux r cap arr s)

/-- `greedyPoolServedAux` is nonnegative when every arrival is nonnegative. -/
theorem greedyPoolServedAux_nonneg {r : ℕ} {cap : ℝ} {arr : ℕ → ℝ}
    (harr : ∀ n, 0 ≤ arr n) (n : ℕ) :
    0 ≤ greedyPoolServedAux r cap arr n := by
  rw [greedyPoolServedAux_eq]
  exact le_min (harr n) (le_max_left _ _)

/-- `greedyPoolServedAux` never exceeds the period arrival. -/
theorem greedyPoolServedAux_le_arr (r : ℕ) (cap : ℝ) (arr : ℕ → ℝ) (n : ℕ) :
    greedyPoolServedAux r cap arr n ≤ arr n := by
  rw [greedyPoolServedAux_eq]
  exact min_le_left _ _

private lemma prev_filter_subset_active_pred {r m : ℕ} :
    (Finset.range (m + 1)).filter (fun s ↦ m + 1 < s + r) ⊆
      (Finset.range (m + 1)).filter (fun s ↦ m < s + r) := by
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
  omega

private lemma active_filter_eq_insert {r n : ℕ} (hr : 0 < r) :
    (Finset.range (n + 1)).filter (fun s ↦ n < s + r) =
      insert n ((Finset.range n).filter (fun s ↦ n < s + r)) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  omega

/-- For positive recharge duration `0 < r`, nonnegative capacity `0 ≤ cap`, and nonnegative
arrivals, the active charger occupancy in `greedyPoolServedAux` at step `n` never exceeds `cap`. -/
theorem sum_active_greedyPoolServedAux_le
    {r : ℕ} (hr : 0 < r) {cap : ℝ} (hcap : 0 ≤ cap)
    {arr : ℕ → ℝ} (harr : ∀ n, 0 ≤ arr n) (n : ℕ) :
    ∑ s ∈ (Finset.range (n + 1)).filter (fun s ↦ n < s + r),
      greedyPoolServedAux r cap arr s ≤ cap := by
  induction n with
  | zero =>
      have hempty : (Finset.range 0).filter (fun s ↦ 0 < s + r) = ∅ := by simp
      rw [active_filter_eq_insert hr, hempty, Finset.sum_insert (by simp)]
      simp only [Finset.sum_empty, add_zero]
      rw [greedyPoolServedAux_eq]
      have hempty0 : (Finset.range 0).filter (fun s ↦ 0 < s + r) = ∅ := by simp
      rw [hempty0, Finset.sum_empty, sub_zero, max_eq_right hcap]
      exact min_le_right _ _
  | succ m ih =>
      have hprev :
          ∑ s ∈ (Finset.range (m + 1)).filter (fun s ↦ m + 1 < s + r),
            greedyPoolServedAux r cap arr s ≤ cap := by
        calc
          ∑ s ∈ (Finset.range (m + 1)).filter (fun s ↦ m + 1 < s + r),
              greedyPoolServedAux r cap arr s
              ≤ ∑ s ∈ (Finset.range (m + 1)).filter (fun s ↦ m < s + r),
                  greedyPoolServedAux r cap arr s :=
                Finset.sum_le_sum_of_subset_of_nonneg prev_filter_subset_active_pred
                  fun s _ _ ↦ greedyPoolServedAux_nonneg harr s
          _ ≤ cap := ih
      have hrem :
          0 ≤ cap - ∑ s ∈ (Finset.range (m + 1)).filter (fun s ↦ m + 1 < s + r),
            greedyPoolServedAux r cap arr s := sub_nonneg.mpr hprev
      have hnotmem : m + 1 ∉ (Finset.range (m + 1)).filter (fun s ↦ m + 1 < s + r) := by
        simp
      rw [active_filter_eq_insert hr, Finset.sum_insert hnotmem]
      have hcur :
          greedyPoolServedAux r cap arr (m + 1) ≤
            cap - ∑ s ∈ (Finset.range (m + 1)).filter (fun s ↦ m + 1 < s + r),
              greedyPoolServedAux r cap arr s := by
        rw [greedyPoolServedAux_eq, max_eq_right hrem]
        exact min_le_right _ _
      linarith

/-- Sequential period-by-period greedy demand served at period `t : Fin T` by a pool of `cap`
chargers of recharge duration `r` facing period arrivals `arr : Fin T → ℝ`. -/
noncomputable def greedyPoolServed {T : ℕ} (r : ℕ) (cap : ℝ) (arr : Fin T → ℝ) (t : Fin T) : ℝ :=
  greedyPoolServedAux r cap (fun n ↦ if h : n < T then arr ⟨n, h⟩ else 0) t.val

theorem greedyPoolServed_def {T : ℕ} (r : ℕ) (cap : ℝ) (arr : Fin T → ℝ) (t : Fin T) :
    greedyPoolServed r cap arr t =
      greedyPoolServedAux r cap (fun n ↦ if h : n < T then arr ⟨n, h⟩ else 0) t.val := by
  rfl

private lemma arrExt_nonneg {T : ℕ} {arr : Fin T → ℝ} (harr : ∀ t, 0 ≤ arr t) (n : ℕ) :
    0 ≤ if h : n < T then arr ⟨n, h⟩ else 0 := by
  split_ifs with h
  · exact harr ⟨n, h⟩
  · exact le_rfl

/-- `greedyPoolServed` is nonnegative when every period arrival is nonnegative. -/
theorem greedyPoolServed_nonneg {T : ℕ} {r : ℕ} {cap : ℝ} {arr : Fin T → ℝ}
    (harr : ∀ t, 0 ≤ arr t) (t : Fin T) :
    0 ≤ greedyPoolServed r cap arr t := by
  rw [greedyPoolServed_def]
  exact greedyPoolServedAux_nonneg (arrExt_nonneg harr) t.val

/-- `greedyPoolServed` never exceeds the period arrival `arr t`. -/
theorem greedyPoolServed_le_arr {T : ℕ} (r : ℕ) (cap : ℝ) (arr : Fin T → ℝ) (t : Fin T) :
    greedyPoolServed r cap arr t ≤ arr t := by
  rw [greedyPoolServed_def]
  have hle := greedyPoolServedAux_le_arr r cap
    (fun n ↦ if h : n < T then arr ⟨n, h⟩ else 0) t.val
  simpa [t.isLt] using hle

private lemma sum_activeWindow_greedyPoolServed_eq_aux {T : ℕ} (r : ℕ) (cap : ℝ)
    (arr : Fin T → ℝ) (t : Fin T) :
    ∑ s ∈ activeWindow r t, greedyPoolServed r cap arr s =
      ∑ n ∈ (Finset.range (t.val + 1)).filter (fun n ↦ t.val < n + r),
        greedyPoolServedAux r cap (fun m ↦ if h : m < T then arr ⟨m, h⟩ else 0) n := by
  refine Finset.sum_bij (fun s _ ↦ s.val) ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_activeWindow_iff] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro s₁ _ s₂ _ heq
    exact Fin.ext heq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨⟨n, lt_of_lt_of_le hn.1 (Nat.le_of_lt_succ (Nat.succ_lt_succ t.isLt))⟩, ?_, rfl⟩
    rw [mem_activeWindow_iff]
    dsimp only
    omega
  · intro s _
    rfl

private lemma sum_erase_activeWindow_greedyPoolServed_eq_aux {T : ℕ} (r : ℕ) (cap : ℝ)
    (arr : Fin T → ℝ) (t : Fin T) :
    ∑ s ∈ (activeWindow r t).erase t, greedyPoolServed r cap arr s =
      ∑ n ∈ (Finset.range t.val).filter (fun n ↦ t.val < n + r),
        greedyPoolServedAux r cap (fun m ↦ if h : m < T then arr ⟨m, h⟩ else 0) n := by
  refine Finset.sum_bij (fun s _ ↦ s.val) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_erase, mem_activeWindow_iff] at hs
    have hval_ne : s.val ≠ t.val := fun hv ↦ hs.1 (Fin.ext hv)
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro s₁ _ s₂ _ heq
    exact Fin.ext heq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨⟨n, Nat.lt_trans hn.1 t.isLt⟩, ?_, rfl⟩
    rw [Finset.mem_erase, mem_activeWindow_iff]
    refine ⟨?_, ?_⟩
    · intro heq
      have hv : n = t.val := congrArg Fin.val heq
      omega
    · dsimp only
      omega
  · intro s _
    rfl

/-- Under positive recharge duration `0 < r`, nonnegative capacity `0 ≤ cap`, and nonnegative
arrivals, the total active occupancy at any period `t : Fin T` under `greedyPoolServed` never
exceeds `cap`. -/
theorem sum_activeWindow_greedyPoolServed_le {T : ℕ} {r : ℕ} (hr : 0 < r)
    {cap : ℝ} (hcap : 0 ≤ cap) {arr : Fin T → ℝ} (harr : ∀ t, 0 ≤ arr t) (t : Fin T) :
    ∑ s ∈ activeWindow r t, greedyPoolServed r cap arr s ≤ cap := by
  rw [sum_activeWindow_greedyPoolServed_eq_aux]
  exact sum_active_greedyPoolServedAux_le hr hcap (arrExt_nonneg harr) t.val

/-- Under positive recharge duration `0 < r`, nonnegative capacity `0 ≤ cap`, and nonnegative
arrivals, `greedyPoolServed r cap arr t` equals `min (arr t) (cap - prevLoad)` where `prevLoad`
is the still-active load from periods strictly preceding `t`. -/
theorem greedyPoolServed_eq_min_sub {T : ℕ} {r : ℕ} (hr : 0 < r)
    {cap : ℝ} (hcap : 0 ≤ cap) {arr : Fin T → ℝ} (harr : ∀ t, 0 ≤ arr t) (t : Fin T) :
    greedyPoolServed r cap arr t =
      min (arr t) (cap - ∑ s ∈ (activeWindow r t).erase t, greedyPoolServed r cap arr s) := by
  rw [greedyPoolServed_def, greedyPoolServedAux_eq,
    sum_erase_activeWindow_greedyPoolServed_eq_aux]
  have harr_t : (if h : t.val < T then arr ⟨t.val, h⟩ else 0) = arr t := by
    simp [t.isLt]
  rw [harr_t]
  have hprev :
      ∑ n ∈ (Finset.range t.val).filter (fun n ↦ t.val < n + r),
        greedyPoolServedAux r cap (fun m ↦ if h : m < T then arr ⟨m, h⟩ else 0) n ≤ cap := by
    cases hval : t.val with
    | zero =>
        simp [hcap]
    | succ m =>
        calc
          ∑ n ∈ (Finset.range (m + 1)).filter (fun n ↦ m + 1 < n + r),
              greedyPoolServedAux r cap (fun k ↦ if h : k < T then arr ⟨k, h⟩ else 0) n
              ≤ ∑ n ∈ (Finset.range (m + 1)).filter (fun n ↦ m < n + r),
                  greedyPoolServedAux r cap (fun k ↦ if h : k < T then arr ⟨k, h⟩ else 0) n :=
                Finset.sum_le_sum_of_subset_of_nonneg prev_filter_subset_active_pred
                  fun s _ _ ↦ greedyPoolServedAux_nonneg (arrExt_nonneg harr) s
          _ ≤ cap := sum_active_greedyPoolServedAux_le hr hcap (arrExt_nonneg harr) m
  rw [max_eq_right (sub_nonneg.mpr hprev)]

/-- Explicit simplified formula for `greedyPoolServed` when the recharge duration is `1` period
and capacity is nonnegative: `greedyPoolServed 1 cap arr t = min (arr t) cap`. -/
theorem greedyPoolServed_one_eq_min {T : ℕ} {cap : ℝ} (hcap : 0 ≤ cap)
    (arr : Fin T → ℝ) (t : Fin T) :
    greedyPoolServed 1 cap arr t = min (arr t) cap := by
  rw [greedyPoolServed_def, greedyPoolServedAux_eq]
  have hempty : (Finset.range t.val).filter (fun s ↦ t.val < s + 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    omega
  rw [hempty, Finset.sum_empty, sub_zero, max_eq_right hcap]
  simp [t.isLt]

/-- Single-pool sequential worst-case guarantee: if `0 < T`, `0 < r`, `0 ≤ cap`, arrivals `arr`
are nonnegative, and total arrivals satisfy the single-period throughput capacity bound
`∑ t, arr t ≤ (T / r) * cap`, then sequential greedy allocation without foreknowledge serves at
least `(∑ t, arr t) / T`. -/
theorem div_horizon_mul_sum_le_sum_greedyPoolServed
    {T r : ℕ} (hT : 0 < T) (hr : 0 < r) {cap : ℝ} (hcap : 0 ≤ cap)
    {arr : Fin T → ℝ} (harr : ∀ t, 0 ≤ arr t)
    (hbound : ∑ t : Fin T, arr t ≤ ((T : ℝ) / (r : ℝ)) * cap) :
    (∑ t : Fin T, arr t) / (T : ℝ) ≤ ∑ t : Fin T, greedyPoolServed r cap arr t := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  by_cases hfull : ∀ t : Fin T, greedyPoolServed r cap arr t = arr t
  · have hsum_eq : (∑ t : Fin T, greedyPoolServed r cap arr t) = ∑ t : Fin T, arr t :=
      Finset.sum_congr rfl fun t _ ↦ hfull t
    rw [hsum_eq]
    exact div_le_self (Finset.sum_nonneg fun t _ ↦ harr t) hT_one
  · push Not at hfull
    rcases hfull with ⟨t0, ht0⟩
    have hle := greedyPoolServed_le_arr r cap arr t0
    have hmin := greedyPoolServed_eq_min_sub hr hcap harr t0
    have hright :
        greedyPoolServed r cap arr t0 =
          cap - ∑ s ∈ (activeWindow r t0).erase t0, greedyPoolServed r cap arr s := by
      rcases min_cases (arr t0)
        (cap - ∑ s ∈ (activeWindow r t0).erase t0, greedyPoolServed r cap arr s) with
        ⟨h1, _⟩ | ⟨h1, _⟩
      · exfalso
        exact ht0 (hmin.trans h1)
      · exact hmin.trans h1
    have hmem : t0 ∈ activeWindow r t0 := by
      rw [mem_activeWindow_iff]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right hr⟩
    have hact_eq : ∑ s ∈ activeWindow r t0, greedyPoolServed r cap arr s = cap := by
      rw [← Finset.add_sum_erase (activeWindow r t0) (greedyPoolServed r cap arr) hmem]
      linarith
    have hcap_le_sum : cap ≤ ∑ t : Fin T, greedyPoolServed r cap arr t := by
      calc
        cap = ∑ s ∈ activeWindow r t0, greedyPoolServed r cap arr s := hact_eq.symm
        _ ≤ ∑ t : Fin T, greedyPoolServed r cap arr t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun (t : Fin T) _ _ ↦ greedyPoolServed_nonneg harr t)
    have hdiv_le_cap : (∑ t : Fin T, arr t) / (T : ℝ) ≤ cap := by
      calc
        (∑ t : Fin T, arr t) / (T : ℝ)
            ≤ (((T : ℝ) / (r : ℝ)) * cap) / (T : ℝ) :=
              div_le_div_of_nonneg_right hbound (le_of_lt hT_pos)
        _ = cap / (r : ℝ) := by
              have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
              field_simp
        _ ≤ cap := div_le_self hcap hr_one
    exact hdiv_le_cap.trans hcap_le_sum

/-- Multi-period arrival stream `∑ i, d t i * x i j k` routed to charger pool `(j, k)` under a
single-period assignment `x`. -/
def spAssignedArrival [Fintype I] {T : ℕ}
    (d : Fin T → I → ℝ) (x : I → J → K → ℝ) (j : J) (k : K) (t : Fin T) : ℝ :=
  ∑ i : I, d t i * x i j k

theorem spAssignedArrival_def [Fintype I] {T : ℕ}
    (d : Fin T → I → ℝ) (x : I → J → K → ℝ) (j : J) (k : K) (t : Fin T) :
    spAssignedArrival d x j k t = ∑ i : I, d t i * x i j k := by rfl

/-- Arrival stream to each charger pool is nonnegative when period demands and assignment
fractions are nonnegative. -/
theorem spAssignedArrival_nonneg [Fintype I] {T : ℕ}
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {x : I → J → K → ℝ} (hx : ∀ i j k, 0 ≤ x i j k) (j : J) (k : K) (t : Fin T) :
    0 ≤ spAssignedArrival d x j k t := by
  rw [spAssignedArrival_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd t i) (hx i j k)

/-- Summing `spAssignedArrival` over the horizon recovers the aggregate assigned demand
`∑ i, aggNodeDemand d i * x i j k`. -/
theorem sum_spAssignedArrival_eq [Fintype I] {T : ℕ}
    (d : Fin T → I → ℝ) (x : I → J → K → ℝ) (j : J) (k : K) :
    (∑ t : Fin T, spAssignedArrival d x j k t) = ∑ i : I, aggNodeDemand d i * x i j k := by
  simp only [spAssignedArrival_def, aggNodeDemand_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-- Total multi-period demand served across all stations and charger types by executing a
single-period deployment `(y, x)` under sequential greedy charger occupancy. -/
noncomputable def spGreedyServed [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (x : I → J → K → ℝ) : ℝ :=
  ∑ j : J, ∑ k : K, ∑ t : Fin T,
    greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t

theorem spGreedyServed_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    spGreedyServed R d y x = ∑ j : J, ∑ k : K, ∑ t : Fin T,
      greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t := by rfl

/-- Total multi-period demand left unserved under sequential greedy execution of `(y, x)`. -/
noncomputable def spGreedyUnserved [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (x : I → J → K → ℝ) : ℝ :=
  totalMPDemand d - spGreedyServed R d y x

theorem spGreedyUnserved_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    spGreedyUnserved R d y x = totalMPDemand d - spGreedyServed R d y x := by rfl

/-- Fraction of total multi-period demand left unserved under sequential greedy execution of
`(y, x)`. -/
noncomputable def spGreedyUnservedFraction [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (x : I → J → K → ℝ) : ℝ :=
  spGreedyUnserved R d y x / totalMPDemand d

theorem spGreedyUnservedFraction_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    spGreedyUnservedFraction R d y x = spGreedyUnserved R d y x / totalMPDemand d := by rfl

/-- Explicit partial multi-period allocation realizing sequential greedy charger service
`spGreedyServed R d y x` by scaling each pool's assignment `x i j k` by the period acceptance ratio
`greedyPoolServed / spAssignedArrival`. -/
noncomputable def spGreedyPartialAllocation [Fintype I] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    Fin T → I → J → K → ℝ :=
  fun t i j k ↦
    if spAssignedArrival d x j k t = 0 then 0
    else
      (greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t /
        spAssignedArrival d x j k t) * x i j k

theorem spGreedyPartialAllocation_def [Fintype I] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (x : I → J → K → ℝ) :
    spGreedyPartialAllocation R d y x =
      fun t i j k ↦
        if spAssignedArrival d x j k t = 0 then 0
        else
           (greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t /
            spAssignedArrival d x j k t) * x i j k := by
  rfl

@[simp, grind =]
theorem spGreedyPartialAllocation_apply [Fintype I] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (x : I → J → K → ℝ)
    (t : Fin T) (i : I) (j : J) (k : K) :
    spGreedyPartialAllocation R d y x t i j k =
      if spAssignedArrival d x j k t = 0 then 0
      else
        (greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t /
          spAssignedArrival d x j k t) * x i j k := by
  rfl

private lemma sum_mul_spGreedyPartialAllocation [Fintype I] {T : ℕ}
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {x : I → J → K → ℝ} (hx : ∀ i j k, 0 ≤ x i j k)
    (R : K → ℕ) (y : J → K → ℕ) (t : Fin T) (j : J) (k : K) :
    (∑ i : I, d t i * spGreedyPartialAllocation R d y x t i j k) =
      greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t := by
  by_cases h0 : spAssignedArrival d x j k t = 0
  · have hleft : (∑ i : I, d t i * spGreedyPartialAllocation R d y x t i j k) = 0 := by
      simp [spGreedyPartialAllocation_apply, h0]
    have hgnonneg : 0 ≤ greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t :=
      greedyPoolServed_nonneg (spAssignedArrival_nonneg hd hx j k) t
    have hgle : greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t ≤ 0 := by
      simpa [h0] using greedyPoolServed_le_arr (R k) (y j k : ℝ) (spAssignedArrival d x j k) t
    exact hleft.trans (le_antisymm hgle hgnonneg).symm
  · have heq :
        (∑ i : I, d t i * spGreedyPartialAllocation R d y x t i j k) =
          (greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t /
            spAssignedArrival d x j k t) * ∑ i : I, d t i * x i j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [spGreedyPartialAllocation_apply, ite_eq_right_iff.mpr fun h0' ↦ absurd h0' h0]
      ring
    rw [heq, ← spAssignedArrival_def d x j k t, div_mul_cancel₀ _ h0]

/-- `spGreedyPartialAllocation` satisfies `IsMPPartialAllocation` whenever recharge durations are
positive, period demands are nonnegative, and `(z, y, x)` is `SP-CFL` feasible. -/
theorem isMPPartialAllocation_spGreedyPartialAllocation
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i) {p : K → ℝ}
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net (aggNodeDemand d) p z y x) :
    IsMPPartialAllocation R d y (spGreedyPartialAllocation R d y x) := by
  rw [isSPFeasible_iff] at h
  rcases h with ⟨_, hbox, hsum, _, _⟩
  have hx : ∀ i j k, 0 ≤ x i j k := fun i j k ↦ (hbox i j k).1
  rw [isMPPartialAllocation_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t i j k
    rw [spGreedyPartialAllocation_apply]
    split_ifs with h0
    · exact le_rfl
    · have harr_pos : 0 < spAssignedArrival d x j k t :=
        lt_of_le_of_ne (spAssignedArrival_nonneg hd hx j k t) (Ne.symm h0)
      exact mul_nonneg
        (div_nonneg (greedyPoolServed_nonneg (spAssignedArrival_nonneg hd hx j k) t)
          (le_of_lt harr_pos))
        (hx i j k)
  · intro t i
    calc
      (∑ j : J, ∑ k : K, spGreedyPartialAllocation R d y x t i j k)
          ≤ ∑ j : J, ∑ k : K, 1 * x i j k := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
            rw [spGreedyPartialAllocation_apply]
            split_ifs with h0
            · simpa using hx i j k
            · have harr_pos : 0 < spAssignedArrival d x j k t :=
                lt_of_le_of_ne (spAssignedArrival_nonneg hd hx j k t) (Ne.symm h0)
              have hratio :
                  greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t /
                    spAssignedArrival d x j k t ≤ 1 := by
                rw [div_le_one harr_pos]
                exact greedyPoolServed_le_arr (R k) (y j k : ℝ) (spAssignedArrival d x j k) t
              exact mul_le_mul_of_nonneg_right hratio (hx i j k)
      _ = 1 := by simp [hsum i]
  · intro t j k
    calc
      activeChargerLoad R d (spGreedyPartialAllocation R d y x) t j k
          = ∑ s ∈ activeWindow (R k) t,
              ∑ i : I, d s i * spGreedyPartialAllocation R d y x s i j k := by
            rw [activeChargerLoad_def, Finset.sum_comm]
      _ = ∑ s ∈ activeWindow (R k) t,
            greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) s :=
          Finset.sum_congr rfl fun s _ ↦ sum_mul_spGreedyPartialAllocation hd hx R y s j k
      _ ≤ (y j k : ℝ) :=
          sum_activeWindow_greedyPoolServed_le (hR k) (Nat.cast_nonneg _)
            (spAssignedArrival_nonneg hd hx j k) t

/-- `spGreedyPartialAllocation` achieves served demand equal to `spGreedyServed`. -/
theorem servedMPDemand_spGreedyPartialAllocation
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (R : K → ℕ) (y : J → K → ℕ)
    {x : I → J → K → ℝ} (hx : ∀ i j k, 0 ≤ x i j k) :
    servedMPDemand d (spGreedyPartialAllocation R d y x) = spGreedyServed R d y x := by
  rw [servedMPDemand_def, spGreedyServed_def]
  calc
    (∑ t : Fin T, ∑ i : I, d t i * ∑ j : J, ∑ k : K, spGreedyPartialAllocation R d y x t i j k)
        = ∑ t : Fin T, ∑ i : I, ∑ j : J, ∑ k : K,
            d t i * spGreedyPartialAllocation R d y x t i j k := by
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    _ = ∑ t : Fin T, ∑ j : J, ∑ k : K, ∑ i : I,
          d t i * spGreedyPartialAllocation R d y x t i j k := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j : J, ∑ k : K, ∑ t : Fin T, ∑ i : I,
          d t i * spGreedyPartialAllocation R d y x t i j k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j : J, ∑ k : K, ∑ t : Fin T,
          greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun t _ ↦ sum_mul_spGreedyPartialAllocation hd hx R y t j k

/-- `spGreedyPartialAllocation` has unserved demand equal to `spGreedyUnserved`. -/
theorem unservedMPDemand_spGreedyPartialAllocation
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (R : K → ℕ) (y : J → K → ℕ)
    {x : I → J → K → ℝ} (hx : ∀ i j k, 0 ≤ x i j k) :
    unservedMPDemand d (spGreedyPartialAllocation R d y x) = spGreedyUnserved R d y x := by
  rw [unservedMPDemand_def, spGreedyUnserved_def,
    servedMPDemand_spGreedyPartialAllocation hd R y hx]

/-- `spGreedyPartialAllocation` has unserved fraction equal to `spGreedyUnservedFraction`. -/
theorem unservedMPFraction_spGreedyPartialAllocation
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    (R : K → ℕ) (y : J → K → ℕ)
    {x : I → J → K → ℝ} (hx : ∀ i j k, 0 ≤ x i j k) :
    unservedMPFraction d (spGreedyPartialAllocation R d y x) =
      spGreedyUnservedFraction R d y x := by
  rw [unservedMPFraction_def, spGreedyUnservedFraction_def,
    unservedMPDemand_spGreedyPartialAllocation hd R y hx]

/-- Under nonnegative demands and a feasible `SP-CFL` solution, `spGreedyUnservedFraction` lies
in `[0, 1]`. -/
theorem spGreedyUnservedFraction_mem_Icc
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    {p : K → ℝ} {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net (aggNodeDemand d) p z y x) :
    0 ≤ spGreedyUnservedFraction R d y x ∧ spGreedyUnservedFraction R d y x ≤ 1 := by
  have hpart := isMPPartialAllocation_spGreedyPartialAllocation hR hd h
  have hx : ∀ i j k, 0 ≤ x i j k :=
    fun i j k ↦ ((isSPFeasible_iff net (aggNodeDemand d) p z y x).mp h).2.1 i j k |>.1
  rw [← unservedMPFraction_spGreedyPartialAllocation hd R y hx]
  exact ⟨unservedMPFraction_nonneg hd hpos hpart, unservedMPFraction_le_one hd hpos hpart⟩

/-- Worst-case upper bound for every feasible `SP-CFL` solution: under sequential greedy charger
occupancy without foreknowledge, the unserved demand fraction is at most `1 - 1 / T`. -/
theorem spGreedyUnservedFraction_le_one_sub_inv
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net (aggNodeDemand d) (spThroughput T R) z y x) :
    spGreedyUnservedFraction R d y x ≤ 1 - 1 / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcap_all : ∀ j k, ∑ i : I, aggNodeDemand d i * x i j k ≤
      spThroughput T R k * (y j k : ℝ) := ((isSPFeasible_iff _ _ _ _ _ _).mp h).2.2.2.1
  have hx : ∀ i j k, 0 ≤ x i j k :=
    fun i j k ↦ ((isSPFeasible_iff _ _ _ _ _ _).mp h).2.1 i j k |>.1
  have hpool :
      ∀ j k, (∑ i : I, aggNodeDemand d i * x i j k) / (T : ℝ) ≤
        ∑ t : Fin T, greedyPoolServed (R k) (y j k : ℝ) (spAssignedArrival d x j k) t := by
    intro j k
    have hbound :
        ∑ t : Fin T, spAssignedArrival d x j k t ≤ ((T : ℝ) / (R k : ℝ)) * (y j k : ℝ) := by
      rw [sum_spAssignedArrival_eq, ← spThroughput_def]
      exact hcap_all j k
    rw [← sum_spAssignedArrival_eq]
    exact div_horizon_mul_sum_le_sum_greedyPoolServed hT (hR k) (Nat.cast_nonneg _)
      (spAssignedArrival_nonneg hd hx j k) hbound
  have hserved_ge : totalMPDemand d / (T : ℝ) ≤ spGreedyServed R d y x := by
    calc
      totalMPDemand d / (T : ℝ)
          = totalSPDemand (aggNodeDemand d) / (T : ℝ) := by rw [totalSPDemand_aggNodeDemand]
      _ = (∑ j : J, ∑ k : K, ∑ i : I, aggNodeDemand d i * x i j k) / (T : ℝ) := by
          rw [h.totalSPDemand_eq_sum_station_type]
      _ = ∑ j : J, ∑ k : K, (∑ i : I, aggNodeDemand d i * x i j k) / (T : ℝ) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ spGreedyServed R d y x := by
          rw [spGreedyServed_def]
          exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hpool j k
  rw [spGreedyUnservedFraction_def, spGreedyUnserved_def, sub_div, div_self (ne_of_gt hpos)]
  have hfrac : 1 / (T : ℝ) ≤ spGreedyServed R d y x / totalMPDemand d := by
    rw [div_le_div_iff₀ hT_pos hpos, one_mul, mul_comm]
    have hmul : totalMPDemand d ≤ spGreedyServed R d y x * (T : ℝ) :=
      (div_le_iff₀ hT_pos).mp hserved_ge
    linarith
  linarith

/-- Worst-case upper bound specialized to any optimal `SP-CFL` solution. -/
theorem IsSPOptimal.spGreedyUnservedFraction_le_one_sub_inv
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    {lam : ℝ} {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (hopt : IsSPOptimal net (aggNodeDemand d) (spThroughput T R) lam z y x) :
    spGreedyUnservedFraction R d y x ≤ 1 - 1 / (T : ℝ) :=
  Papers.arxiv_2301_05077.spGreedyUnservedFraction_le_one_sub_inv hT hR hd hpos
    ((isSPOptimal_iff _ _ _ _ _ _ _).mp hopt).1

end Papers.arxiv_2301_05077
