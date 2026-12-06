module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Temporal Partitions of `[0, T]` and Equidistant Meshes

This module formalizes temporal partitions and equidistant meshes for
Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven by countably
dimensional Wiener process* (`arXiv:2303.13171v1`, submitted 2023-03-23) under standard Lean axioms:

1. **Temporal partitions (`TimePartition T`)**: defines strict partitions
   $0 = t_0 < t_1 < \dots < t_k = T$ with $k > 0$, proving positivity of $T$, interval inclusion,
   step positivity, mesh size `TimePartition.meshSize`, telescoping step sum, and unique half-open
   subinterval indexing (`TimePartition.subintervalIdx`, `TimePartition.existsUnique_Ico`).
2. **Equidistant partitions (`equidistantPartition`)**: constructs the uniform partition of `[0, T]`
   into `k` subintervals and proves `equidistantPartition_meshSize`.

## Main declarations

* `Papers.arxiv_2303_13171.TimePartition`,
  `Papers.arxiv_2303_13171.TimePartition.monotoneOn`,
  `Papers.arxiv_2303_13171.TimePartition.pos_T`,
  `Papers.arxiv_2303_13171.TimePartition.grid_mem_Icc`,
  `Papers.arxiv_2303_13171.TimePartition.step_pos`,
  `Papers.arxiv_2303_13171.TimePartition.meshSize`,
  `Papers.arxiv_2303_13171.TimePartition.meshSize_def`,
  `Papers.arxiv_2303_13171.TimePartition.step_le_meshSize`,
  `Papers.arxiv_2303_13171.TimePartition.meshSize_pos`,
  `Papers.arxiv_2303_13171.TimePartition.meshSize_le_T`,
  `Papers.arxiv_2303_13171.TimePartition.sum_steps_eq_T`,
  `Papers.arxiv_2303_13171.equidistantPartition`,
  `Papers.arxiv_2303_13171.equidistantPartition_meshSize`,
  `Papers.arxiv_2303_13171.TimePartition.subintervalIdx`,
  `Papers.arxiv_2303_13171.TimePartition.subintervalIdx_lt`,
  `Papers.arxiv_2303_13171.TimePartition.mem_subintervalIdx`,
  `Papers.arxiv_2303_13171.TimePartition.exists_subinterval`,
  `Papers.arxiv_2303_13171.TimePartition.existsUnique_Ico`,
  `Papers.arxiv_2303_13171.TimePartition.subintervalIdx_eq_of_mem_Ico`.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * Eq. (8) (`\tau_n: 0 = t_{0,n} < t_{1,n} < \dots < t_{k_n,n} = T`):
    `TimePartition`, `TimePartition.meshSize`.
  * Section 4.1 (`\Delta_n^{eq}`): `equidistantPartition`, `equidistantPartition_meshSize`.

## Formalization Notes

None.
-/

public section

open Finset Set

namespace Papers.arxiv_2303_13171

section Partition

/-- A temporal partition `0 = t_0 < t_1 < ... < t_{k_n} = T` of `[0, T]` with `k_n > 0`
subintervals. -/
structure TimePartition (T : ℝ) where
  /-- Number of subintervals `k_n > 0` in the temporal partition. -/
  steps : ℕ
  /-- Positivity `0 < steps`. -/
  pos_steps : 0 < steps
  /-- Increasing sequence of partition nodes `0 = t_0 < t_1 < ... < t_{steps} = T`. -/
  grid : ℕ → ℝ
  /-- Left endpoint condition `t_0 = 0`. -/
  grid_zero : grid 0 = 0
  /-- Right endpoint condition `t_{steps} = T`. -/
  grid_last : grid steps = T
  /-- Strict monotonicity of `grid` on `{0, ..., steps}`. -/
  strictMono : StrictMonoOn grid (Set.Iic steps)

/-- The grid map of a `TimePartition T` is monotone on `Iic π.steps`. -/
theorem TimePartition.monotoneOn {T : ℝ} (π : TimePartition T) :
    MonotoneOn π.grid (Set.Iic π.steps) :=
  π.strictMono.monotoneOn

/-- Every `TimePartition T` forces `0 < T`. -/
theorem TimePartition.pos_T {T : ℝ} (π : TimePartition T) : 0 < T := by
  have hlt := π.strictMono (Nat.zero_le _) (Set.mem_Iic.mpr le_rfl) π.pos_steps
  rwa [π.grid_zero, π.grid_last] at hlt

/-- Every grid node `π.grid j` for `j ≤ π.steps` lies in `[0, T]`. -/
theorem TimePartition.grid_mem_Icc {T : ℝ} (π : TimePartition T) {j : ℕ} (hj : j ≤ π.steps) :
    π.grid j ∈ Icc 0 T := by
  refine ⟨?_, ?_⟩
  · exact π.grid_zero.symm.trans_le (π.monotoneOn (Nat.zero_le _) hj (Nat.zero_le j))
  · exact (π.monotoneOn hj (Set.mem_Iic.mpr le_rfl) hj).trans_eq π.grid_last

/-- Each step size `Δt_j = π.grid (j + 1) - π.grid j` for `j < π.steps` is strictly positive. -/
theorem TimePartition.step_pos {T : ℝ} (π : TimePartition T) {j : ℕ} (hj : j < π.steps) :
    0 < π.grid (j + 1) - π.grid j :=
  sub_pos.mpr (π.strictMono (Nat.le_of_lt hj) (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j))

/-- Maximum step size `max_{0 ≤ j ≤ k_n - 1} (t_{j+1} - t_j)` of a `TimePartition T`. -/
noncomputable def TimePartition.meshSize {T : ℝ} (π : TimePartition T) : ℝ :=
  Finset.sup' (Finset.range π.steps) (Finset.nonempty_range_iff.mpr π.pos_steps.ne')
    (fun j ↦ π.grid (j + 1) - π.grid j)

/-- Definitional expansion of `TimePartition.meshSize`. -/
theorem TimePartition.meshSize_def {T : ℝ} (π : TimePartition T) :
    π.meshSize = Finset.sup' (Finset.range π.steps)
      (Finset.nonempty_range_iff.mpr π.pos_steps.ne')
      (fun j ↦ π.grid (j + 1) - π.grid j) := by
  rw [TimePartition.meshSize]

/-- Every step size `π.grid (j + 1) - π.grid j` for `j < π.steps` is bounded by `π.meshSize`. -/
theorem TimePartition.step_le_meshSize {T : ℝ} (π : TimePartition T) {j : ℕ} (hj : j < π.steps) :
    π.grid (j + 1) - π.grid j ≤ π.meshSize :=
  Finset.le_sup' (fun i ↦ π.grid (i + 1) - π.grid i) (Finset.mem_range.mpr hj)

/-- The mesh size of any `TimePartition T` is strictly positive. -/
theorem TimePartition.meshSize_pos {T : ℝ} (π : TimePartition T) : 0 < π.meshSize :=
  (π.step_pos π.pos_steps).trans_le (π.step_le_meshSize π.pos_steps)

/-- The mesh size of any `TimePartition T` is at most `T`. -/
theorem TimePartition.meshSize_le_T {T : ℝ} (π : TimePartition T) : π.meshSize ≤ T := by
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  have hjk : j < π.steps := Finset.mem_range.mp hj
  have h0 : 0 ≤ π.grid j := (π.grid_mem_Icc (Nat.le_of_lt hjk)).1
  have h1 : π.grid (j + 1) ≤ T := (π.grid_mem_Icc (Nat.succ_le_of_lt hjk)).2
  linarith

/-- Telescoping sum of all step lengths equals `T`. -/
theorem TimePartition.sum_steps_eq_T {T : ℝ} (π : TimePartition T) :
    ∑ j ∈ Finset.range π.steps, (π.grid (j + 1) - π.grid j) = T := by
  rw [Finset.sum_range_sub π.grid π.steps, π.grid_last, π.grid_zero, sub_zero]

/-- Equidistant partition `0, T/k, 2T/k, ..., T` of `[0, T]` with `k > 0` subintervals. -/
noncomputable def equidistantPartition {T : ℝ} (hT : 0 < T) (k : ℕ) (hk : 0 < k) :
    TimePartition T where
  steps := k
  pos_steps := hk
  grid j := T * (j : ℝ) / (k : ℝ)
  grid_zero := by simp
  grid_last := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
  strictMono i _ j _ hij := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij' hT) hk_pos

/-- Step count of `equidistantPartition hT k hk` is `k`. -/
@[simp, grind =]
theorem equidistantPartition_steps {T : ℝ} (hT : 0 < T) (k : ℕ) (hk : 0 < k) :
    (equidistantPartition hT k hk).steps = k := by
  rw [equidistantPartition]

/-- Grid node formula `(equidistantPartition hT k hk).grid j = T * j / k`. -/
@[simp, grind =]
theorem equidistantPartition_grid {T : ℝ} (hT : 0 < T) (k : ℕ) (hk : 0 < k) (j : ℕ) :
    (equidistantPartition hT k hk).grid j = T * (j : ℝ) / (k : ℝ) := by
  rw [equidistantPartition]

/-- The mesh size of `equidistantPartition hT k hk` equals `T / k`. -/
theorem equidistantPartition_meshSize {T : ℝ} (hT : 0 < T) (k : ℕ) (hk : 0 < k) :
    (equidistantPartition hT k hk).meshSize = T / k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hstep (j : ℕ) :
      (equidistantPartition hT k hk).grid (j + 1) - (equidistantPartition hT k hk).grid j =
        T / k := by
    dsimp [equidistantPartition]
    push_cast
    field_simp
    ring
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ (hstep j).le
  · exact (hstep 0).symm.le.trans ((equidistantPartition hT k hk).step_le_meshSize hk)

/-- Deterministic subinterval index `j < π.steps` associated to `t : ℝ`, choosing the largest
`j < π.steps` with `π.grid j ≤ t` (defaulting to `0` when no such `j` exists). -/
noncomputable def TimePartition.subintervalIdx {T : ℝ} (π : TimePartition T) (t : ℝ) : ℕ := by
  classical
  exact if h : ((Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t)).Nonempty then
    ((Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t)).max' h
  else
    0

/-- `π.subintervalIdx t` is always strictly less than `π.steps`. -/
theorem TimePartition.subintervalIdx_lt {T : ℝ} (π : TimePartition T) (t : ℝ) :
    π.subintervalIdx t < π.steps := by
  classical
  dsimp only [TimePartition.subintervalIdx]
  split_ifs with h
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · exact π.pos_steps

/-- For every `t ∈ [0, T]`, `t` belongs to the closed subinterval `[π.grid j, π.grid (j + 1)]`
indexed by `j = π.subintervalIdx t`. -/
theorem TimePartition.mem_subintervalIdx {T : ℝ} (π : TimePartition T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    t ∈ Icc (π.grid (π.subintervalIdx t)) (π.grid (π.subintervalIdx t + 1)) := by
  classical
  have hne : ((Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr π.pos_steps, π.grid_zero ▸ ht.1⟩⟩
  have hidx : π.subintervalIdx t =
      ((Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t)).max' hne := by
    simp [TimePartition.subintervalIdx, hne]
  have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
  rw [← hidx] at hmem
  refine ⟨hmem.2, ?_⟩
  have hlt : π.subintervalIdx t < π.steps := Finset.mem_range.mp hmem.1
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt1 | heq1
  · by_contra hgt
    push Not at hgt
    have hmem1 : π.subintervalIdx t + 1 ∈
        (Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt1, hgt.le⟩
    have hle := Finset.le_max' _ _ hmem1
    rw [← hidx] at hle
    omega
  · rw [← Nat.succ_eq_add_one, heq1, π.grid_last]
    exact ht.2

/-- Every `t ∈ [0, T]` lies in at least one closed subinterval `[π.grid j, π.grid (j + 1)]`
with `j < π.steps`. -/
theorem TimePartition.exists_subinterval {T : ℝ} (π : TimePartition T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∃ j < π.steps, t ∈ Icc (π.grid j) (π.grid (j + 1)) :=
  ⟨π.subintervalIdx t, π.subintervalIdx_lt t, π.mem_subintervalIdx ht⟩

/-- Every `t ∈ [0, T)` lies in a unique half-open subinterval `[π.grid j, π.grid (j + 1))`
with `j < π.steps`. -/
theorem TimePartition.existsUnique_Ico {T : ℝ} (π : TimePartition T) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    ∃! j, j < π.steps ∧ t ∈ Ico (π.grid j) (π.grid (j + 1)) := by
  have ht_icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
  let j₀ := π.subintervalIdx t
  have hj₀_lt : j₀ < π.steps := π.subintervalIdx_lt t
  have hj₀_mem := π.mem_subintervalIdx ht_icc
  have hj₀_ico : t ∈ Ico (π.grid j₀) (π.grid (j₀ + 1)) := by
    refine ⟨hj₀_mem.1, lt_of_le_of_ne hj₀_mem.2 fun heq ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj₀_lt) with hlt1 | heq1
    · have hmem1 : j₀ + 1 ∈
          (Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt1, heq.symm.le⟩
      have hne : ((Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t)).Nonempty :=
        ⟨j₀ + 1, hmem1⟩
      have hidx : j₀ = ((Finset.range π.steps).filter (fun j ↦ π.grid j ≤ t)).max' hne := by
        simp [j₀, TimePartition.subintervalIdx, hne]
      have hle : j₀ + 1 ≤ j₀ := by
        have := Finset.le_max' _ _ hmem1
        linarith
      omega
    · rw [heq, ← Nat.succ_eq_add_one, heq1, π.grid_last] at ht
      exact lt_irrefl T ht.2
  refine ⟨j₀, ⟨hj₀_lt, hj₀_ico⟩, ?_⟩
  rintro j ⟨hj_lt, hj_ico⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : π.grid (j + 1) ≤ π.grid j₀ :=
      π.monotoneOn (Nat.succ_le_of_lt hj_lt) (Nat.le_of_lt hj₀_lt) (Nat.succ_le_of_lt hlt)
    linarith [hj_ico.2, hj₀_ico.1]
  · have hle : π.grid (j₀ + 1) ≤ π.grid j :=
      π.monotoneOn (Nat.succ_le_of_lt hj₀_lt) (Nat.le_of_lt hj_lt) (Nat.succ_le_of_lt hgt)
    linarith [hj₀_ico.2, hj_ico.1]

/-- For `t ∈ [π.grid j, π.grid (j + 1))` with `j < π.steps`, `π.subintervalIdx t = j`. -/
theorem TimePartition.subintervalIdx_eq_of_mem_Ico {T : ℝ} (π : TimePartition T) {j : ℕ}
    (hj : j < π.steps) {t : ℝ} (ht : t ∈ Ico (π.grid j) (π.grid (j + 1))) :
    π.subintervalIdx t = j := by
  classical
  have hmem_j : j ∈ (Finset.range π.steps).filter (fun i ↦ π.grid i ≤ t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ht.1⟩
  have hne : ((Finset.range π.steps).filter (fun i ↦ π.grid i ≤ t)).Nonempty := ⟨j, hmem_j⟩
  have hidx : π.subintervalIdx t =
      ((Finset.range π.steps).filter (fun i ↦ π.grid i ≤ t)).max' hne := by
    simp [TimePartition.subintervalIdx, hne]
  have hge : j ≤ π.subintervalIdx t := by
    rw [hidx]
    exact Finset.le_max' _ _ hmem_j
  have hle : π.subintervalIdx t ≤ j := by
    by_contra hgt
    push Not at hgt
    have hmem_idx := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    rw [← hidx] at hmem_idx
    have hmono : π.grid (j + 1) ≤ π.grid (π.subintervalIdx t) :=
      π.monotoneOn (Nat.succ_le_of_lt hj) (Nat.le_of_lt (Finset.mem_range.mp hmem_idx.1))
        (Nat.succ_le_of_lt hgt)
    exact not_lt_of_ge (hmono.trans hmem_idx.2) ht.2
  omega

end Partition

end Papers.arxiv_2303_13171
