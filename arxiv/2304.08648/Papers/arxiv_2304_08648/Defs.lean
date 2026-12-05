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

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# MinUsageTime Dynamic Vector Bin Packing: Core Definitions and Preliminaries

This module formalizes Section 2 (`sec:prelim`) and Appendix A.1 (`app:prelim`) of
Murhekar, Arbour, Mai, and Rao, *"Dynamic Vector Bin Packing for Online Resource Allocation in
the Cloud"* (`arXiv:2304.08648`).

## Main definitions

- `Item`: a `d`-dimensional item `(a(r), e(r), s(r))` with rational arrival/departure times
  `0 ≤ a(r) < e(r)` and unit-normalized resource demand vector `s(r) ∈ [0, 1]^d`.
- `activeUnion`, `span`, `activeIndices`, `activeSize`: active span, active item indices, and
  total active load at time `t`.
- `optAt`, `opt`: optimal offline bin count at time `t` (with repacking) and total offline optimal
  cost (Equation (2)).
- `Packing`, `Packing.cost`: valid non-repacking assignment of items to bins and total usage time
  cost (Equation (1)).
- `IsValidInstance`, `IsNormalizedInstance`: problem instances with duration bounds `[1, μ]`.

## Main results

- `prop_norm_smul` and `prop_norm_sum` (Proposition 1, `prop:norm`): scaling and triangle /
  dimension-factor inequalities for the `L_∞` norm on `ℝ_{\ge 0}^d`.
- `opt_eq_intervalIntegral` (Equation (2), `eq:opt-objective`): `opt R` as an interval integral.
- `Packing.cost_eq_integral` and `Packing.opt_le_cost`: integral cost formula and optimality of
  `opt`.
- `lem_lb_opt_ceil_integral`, `lem_lb_opt_utilization`, `lem_lb_opt_span` (Lemma 1, `lem:lb-opt`):
  the three lower bounds on `opt R`.
-/

public section

namespace Papers.arxiv_2304_08648

open MeasureTheory Set
open scoped BigOperators

/-! ### Proposition 1 (`prop:norm`): Properties of the `L_∞` Norm -/

/-- Proposition 1 (i) (`prop:norm`): for `v ∈ ℝ^d` and `c ≥ 0`, `‖c • v‖_∞ = c * ‖v‖_∞`.
Here the default norm on `Fin d → ℝ` is the `L_∞` (supremum) norm. -/
theorem prop_norm_smul {d : ℕ} (v : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ‖c • v‖ = c * ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc]

/-- For a nonnegative vector `v : Fin d → ℝ`, every coordinate is bounded by `‖v‖`. -/
theorem coord_le_norm_of_nonneg {d : ℕ} {v : Fin d → ℝ} (hv : ∀ j, 0 ≤ v j) (j : Fin d) :
    v j ≤ ‖v‖ := by
  have h1 : ‖v j‖ ≤ ‖v‖ := norm_le_pi_norm v j
  rwa [Real.norm_of_nonneg (hv j)] at h1

/-- For a nonnegative vector `v : Fin d → ℝ`, `‖v‖ ≤ ∑ j, v j`. -/
theorem norm_le_sum_coords_of_nonneg {d : ℕ} {v : Fin d → ℝ} (hv : ∀ j, 0 ≤ v j) :
    ‖v‖ ≤ ∑ j : Fin d, v j := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ ↦ hv k)).mpr fun j ↦ ?_
  rw [Real.norm_of_nonneg (hv j)]
  exact Finset.single_le_sum (fun k _ ↦ hv k) (Finset.mem_univ j)

/-- Proposition 1 (ii) (`prop:norm`): for nonnegative vectors `v_1, ..., v_n ∈ ℝ_{\ge 0}^d`,
`‖∑ i, v_i‖_∞ ≤ ∑ i, ‖v_i‖_∞ ≤ d * ‖∑ i, v_i‖_∞`. -/
theorem prop_norm_sum {ι : Type*} {d : ℕ} (s : Finset ι) (v : ι → Fin d → ℝ)
    (hv : ∀ i ∈ s, ∀ j, 0 ≤ v i j) :
    ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖v i‖ ∧ ∑ i ∈ s, ‖v i‖ ≤ (d : ℝ) * ‖∑ i ∈ s, v i‖ := by
  refine ⟨norm_sum_le s v, ?_⟩
  have hsum_nonneg : ∀ j : Fin d, 0 ≤ (∑ i ∈ s, v i) j := by
    intro j
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i hi ↦ hv i hi j
  calc
    ∑ i ∈ s, ‖v i‖
      ≤ ∑ i ∈ s, ∑ j : Fin d, v i j :=
        Finset.sum_le_sum fun i hi ↦ norm_le_sum_coords_of_nonneg (hv i hi)
    _ = ∑ j : Fin d, ∑ i ∈ s, v i j := Finset.sum_comm
    _ = ∑ j : Fin d, (∑ i ∈ s, v i) j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_apply]
    _ ≤ ∑ _j : Fin d, ‖∑ i ∈ s, v i‖ :=
        Finset.sum_le_sum fun j _ ↦ coord_le_norm_of_nonneg hsum_nonneg j
    _ = (d : ℝ) * ‖∑ i ∈ s, v i‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- If `1 < v j` for some coordinate `j` of a nonnegative vector `v`, then `1 < ‖v‖`. -/
theorem one_lt_norm_of_exists_coord_gt {d : ℕ} {v : Fin d → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hex : ∃ j : Fin d, 1 < v j) : 1 < ‖v‖ := by
  rcases hex with ⟨j, hj⟩
  exact lt_of_lt_of_le hj (coord_le_norm_of_nonneg hv j)

/-! ### Problem Instance: Items, Active Intervals, and Span -/

/-- An item `r = (a(r), e(r), s(r))` in `d`-dimensional MinUsageTime Dynamic Vector Bin Packing,
with rational arrival/departure times `0 ≤ a(r) < e(r)` and demand vector `s(r) ∈ [0, 1]^d`. -/
@[ext]
public structure Item (d : ℕ) where
  /-- Arrival time `a(r) ∈ ℚ_{\ge 0}`. -/
  arrival : ℚ
  /-- Departure time `e(r) ∈ ℚ_{\ge 0}`. -/
  departure : ℚ
  /-- Multi-dimensional resource demand vector `s(r) ∈ [0, 1]^d`. -/
  size : Fin d → ℝ
  /-- Arrival time is nonnegative. -/
  arrival_nonneg : 0 ≤ arrival
  /-- Strictly positive active duration (`a(r) < e(r)`). -/
  arrival_lt_departure : arrival < departure
  /-- Resource demand is nonnegative in every dimension. -/
  size_nonneg : ∀ j : Fin d, 0 ≤ size j
  /-- Resource demand is at most bin capacity `1` in every dimension. -/
  size_le_one : ∀ j : Fin d, size j ≤ 1

/-- The rational duration `ℓ(I(r)) = e(r) - a(r)` of an item `r`. -/
@[expose]
public def Item.duration {d : ℕ} (r : Item d) : ℚ := r.departure - r.arrival

theorem Item.duration_eq_sub {d : ℕ} (r : Item d) : r.duration = r.departure - r.arrival := by rfl

/-- The half-open active interval `I(r) = [a(r), e(r)) ⊆ ℝ` of an item `r`. -/
@[expose]
public def Item.activeInterval {d : ℕ} (r : Item d) : Set ℝ :=
  Set.Ico (r.arrival : ℝ) (r.departure : ℝ)

theorem Item.mem_activeInterval_iff {d : ℕ} (r : Item d) (t : ℝ) :
    t ∈ r.activeInterval ↔ (r.arrival : ℝ) ≤ t ∧ t < (r.departure : ℝ) := by rfl

theorem Item.duration_pos {d : ℕ} (r : Item d) : 0 < r.duration :=
  sub_pos.mpr r.arrival_lt_departure

theorem Item.departure_nonneg {d : ℕ} (r : Item d) : 0 ≤ r.departure :=
  le_of_lt (lt_of_le_of_lt r.arrival_nonneg r.arrival_lt_departure)

@[measurability]
theorem Item.measurableSet_activeInterval {d : ℕ} (r : Item d) :
    MeasurableSet r.activeInterval :=
  measurableSet_Ico

theorem Item.volume_activeInterval_lt_top {d : ℕ} (r : Item d) :
    volume r.activeInterval < ⊤ := by
  rw [Item.activeInterval, Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

theorem Item.volume_real_activeInterval {d : ℕ} (r : Item d) :
    volume.real r.activeInterval = (r.duration : ℝ) := by
  have hle : (r.arrival : ℝ) ≤ (r.departure : ℝ) := by
    exact_mod_cast le_of_lt r.arrival_lt_departure
  rw [Item.activeInterval, Real.volume_real_Ico_of_le hle, Item.duration, Rat.cast_sub]

theorem Item.norm_size_le_one {d : ℕ} (r : Item d) : ‖r.size‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
  rw [Real.norm_of_nonneg (r.size_nonneg j)]
  exact r.size_le_one j

/-- The union `⋃_{r ∈ R} I(r)` of active intervals of all items in `R`. -/
@[expose]
public def activeUnion {d : ℕ} (R : List (Item d)) : Set ℝ :=
  ⋃ i : Fin R.length, R[i].activeInterval

/-- The total active span `span(R) = ℓ(⋃_{r ∈ R} I(r))` of an item list `R`. -/
public noncomputable def span {d : ℕ} (R : List (Item d)) : ℝ :=
  volume.real (activeUnion R)

/-- The finite set of indices `i : Fin R.length` of items active at time `t : ℝ`. -/
public noncomputable def activeIndices {d : ℕ} (R : List (Item d)) (t : ℝ) :
    Finset (Fin R.length) := by
  classical
  exact Finset.univ.filter (fun i ↦ t ∈ R[i].activeInterval)

/-- The total active demand vector `s(R, t) = ∑_{r ∈ R : t ∈ I(r)} s(r)` at time `t`. -/
public noncomputable def activeSize {d : ℕ} (R : List (Item d)) (t : ℝ) : Fin d → ℝ :=
  ∑ i ∈ activeIndices R t, R[i].size

theorem mem_activeIndices_iff {d : ℕ} (R : List (Item d)) (t : ℝ) (i : Fin R.length) :
    i ∈ activeIndices R t ↔ t ∈ R[i].activeInterval := by
  classical
  simp [activeIndices]

theorem mem_activeUnion_iff {d : ℕ} (R : List (Item d)) (t : ℝ) :
    t ∈ activeUnion R ↔ (activeIndices R t).Nonempty := by
  simp only [activeUnion, Set.mem_iUnion, Finset.Nonempty, mem_activeIndices_iff]

theorem mem_activeUnion_iff_exists {d : ℕ} (R : List (Item d)) (t : ℝ) :
    t ∈ activeUnion R ↔ ∃ i : Fin R.length, t ∈ R[i].activeInterval := by
  simp only [activeUnion, Set.mem_iUnion]

@[measurability]
theorem measurableSet_activeUnion {d : ℕ} (R : List (Item d)) :
    MeasurableSet (activeUnion R) :=
  MeasurableSet.iUnion fun i ↦ R[i].measurableSet_activeInterval

theorem volume_activeUnion_lt_top {d : ℕ} (R : List (Item d)) :
    volume (activeUnion R) < ⊤ := by
  have hle : volume (activeUnion R) ≤ ∑ i : Fin R.length, volume R[i].activeInterval :=
    measure_iUnion_fintype_le volume fun i : Fin R.length ↦ R[i].activeInterval
  exact lt_of_le_of_lt hle (ENNReal.sum_lt_top.mpr fun i _ ↦ R[i].volume_activeInterval_lt_top)

theorem span_eq_volume_real {d : ℕ} (R : List (Item d)) :
    span R = volume.real (activeUnion R) := by
  rfl

theorem span_nonneg {d : ℕ} (R : List (Item d)) : 0 ≤ span R :=
  MeasureTheory.measureReal_nonneg

theorem span_nil {d : ℕ} : span ([] : List (Item d)) = 0 := by
  simp [span, activeUnion]

theorem activeSize_nonneg {d : ℕ} (R : List (Item d)) (t : ℝ) (j : Fin d) :
    0 ≤ activeSize R t j := by
  rw [activeSize, Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ ↦ R[i].size_nonneg j

/-- A valid instance for `d`-dimensional DVBP with duration ratio bound `μ ≥ 1`:
items arrive in nondecreasing order of arrival time, and every item duration lies in `[1, μ]`. -/
@[expose]
public def IsValidInstance (d : ℕ) (μ : ℚ) (R : List (Item d)) : Prop :=
  R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival) ∧
    ∀ r ∈ R, 1 ≤ r.duration ∧ r.duration ≤ μ

/-- A normalized instance matching Section 2.1 of the paper: valid, nonempty, attaining minimum
duration `1` and maximum duration `μ`, with connected active span `[0, span R)`. -/
@[expose]
public def IsNormalizedInstance (d : ℕ) (μ : ℚ) (R : List (Item d)) : Prop :=
  IsValidInstance d μ R ∧ R ≠ [] ∧
    (∃ r ∈ R, r.duration = 1) ∧ (∃ r ∈ R, r.duration = μ) ∧
    activeUnion R = Set.Ico 0 (span R)

theorem IsNormalizedInstance.toIsValidInstance {d : ℕ} {μ : ℚ} {R : List (Item d)}
    (h : IsNormalizedInstance d μ R) : IsValidInstance d μ R :=
  h.1

theorem IsValidInstance.arrival_mono {d : ℕ} {μ : ℚ} {R : List (Item d)}
    (hR : IsValidInstance d μ R) {i j : Fin R.length} (hij : i ≤ j) :
    R[i].arrival ≤ R[j].arrival := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hR.1 i.1 j.1 i.2 j.2 hlt

/-- Minimum arrival time of a nonempty item list `R`. -/
public noncomputable def minArrival {d : ℕ} (R : List (Item d)) (hR : R ≠ []) : ℚ :=
  (Finset.univ : Finset (Fin R.length)).inf'
    (by
      have hpos : 0 < R.length := List.length_pos_of_ne_nil hR
      exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩)
    (fun i ↦ R[i].arrival)

/-- Maximum departure time of a nonempty item list `R`. -/
public noncomputable def maxDeparture {d : ℕ} (R : List (Item d)) (hR : R ≠ []) : ℚ :=
  (Finset.univ : Finset (Fin R.length)).sup'
    (by
      have hpos : 0 < R.length := List.length_pos_of_ne_nil hR
      exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩)
    (fun i ↦ R[i].departure)

theorem minArrival_le {d : ℕ} {R : List (Item d)} (hR : R ≠ []) (i : Fin R.length) :
    minArrival R hR ≤ R[i].arrival :=
  Finset.inf'_le (f := fun j : Fin R.length ↦ R[j].arrival) (Finset.mem_univ i)

theorem le_maxDeparture {d : ℕ} {R : List (Item d)} (hR : R ≠ []) (i : Fin R.length) :
    R[i].departure ≤ maxDeparture R hR :=
  Finset.le_sup' (f := fun j : Fin R.length ↦ R[j].departure) (Finset.mem_univ i)

theorem minArrival_lt_maxDeparture {d : ℕ} {R : List (Item d)} (hR : R ≠ []) :
    minArrival R hR < maxDeparture R hR := by
  have hpos : 0 < R.length := List.length_pos_of_ne_nil hR
  let i₀ : Fin R.length := ⟨0, hpos⟩
  exact lt_of_le_of_lt (minArrival_le hR i₀)
    (lt_of_lt_of_le R[i₀].arrival_lt_departure (le_maxDeparture hR i₀))

theorem activeUnion_subset_Ico {d : ℕ} {R : List (Item d)} (hR : R ≠ []) :
    activeUnion R ⊆ Set.Ico (minArrival R hR : ℝ) (maxDeparture R hR : ℝ) := by
  intro t ht
  rw [activeUnion, Set.mem_iUnion] at ht
  rcases ht with ⟨i, hi⟩
  refine ⟨le_trans (by exact_mod_cast minArrival_le hR i) hi.1,
    lt_of_lt_of_le hi.2 (by exact_mod_cast le_maxDeparture hR i)⟩

/-! ### Integrability of Functions of `activeIndices` -/

/-- Exact locus of times `t ∈ ℝ` where the active item set equals `S`. -/
private def activeCell {d : ℕ} (R : List (Item d)) (S : Finset (Fin R.length)) : Set ℝ :=
  { t : ℝ | activeIndices R t = S }

private theorem measurableSet_activeCell {d : ℕ} (R : List (Item d))
    (S : Finset (Fin R.length)) : MeasurableSet (activeCell R S) := by
  have hEq : activeCell R S =
      (⋂ i ∈ S, R[i].activeInterval) ∩ (⋂ i ∈ Sᶜ, (R[i].activeInterval)ᶜ) := by
    ext t
    simp only [activeCell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_compl, Set.mem_compl_iff, Finset.ext_iff, mem_activeIndices_iff]
    constructor
    · intro h
      refine ⟨fun i hi ↦ (h i).mpr hi, fun i hi ht ↦ hi ((h i).mp ht)⟩
    · rintro ⟨h1, h2⟩ i
      constructor
      · intro ht
        by_contra hi
        exact h2 i hi ht
      · exact h1 i
  rw [hEq]
  refine MeasurableSet.inter ?_ ?_
  · exact Finset.measurableSet_biInter S fun i _ ↦ R[i].measurableSet_activeInterval
  · exact Finset.measurableSet_biInter Sᶜ fun i _ ↦ R[i].measurableSet_activeInterval.compl

private theorem volume_activeCell_lt_top {d : ℕ} (R : List (Item d))
    {S : Finset (Fin R.length)} (hS : S.Nonempty) : volume (activeCell R S) < ⊤ := by
  rcases hS with ⟨i, hi⟩
  have hsub : activeCell R S ⊆ R[i].activeInterval := by
    intro t ht
    rw [activeCell, Set.mem_ofPred_eq] at ht
    exact (mem_activeIndices_iff R t i).mp (ht ▸ hi)
  exact lt_of_le_of_lt (measure_mono hsub) R[i].volume_activeInterval_lt_top

/-- Any function `g (activeIndices R t)` vanishing when no item is active is Lebesgue integrable. -/
theorem integrable_comp_activeIndices {d : ℕ} (R : List (Item d))
    (g : Finset (Fin R.length) → ℝ) (hg0 : g ∅ = 0) :
    Integrable (fun t : ℝ ↦ g (activeIndices R t)) := by
  classical
  have hEq : (fun t : ℝ ↦ g (activeIndices R t)) =
      fun t ↦ ∑ S ∈ Finset.univ.erase ∅,
        (activeCell R S).indicator (fun _ ↦ g S) t := by
    funext t
    by_cases h0 : activeIndices R t = ∅
    · rw [h0, hg0]
      symm
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Set.indicator_of_notMem]
      simp only [activeCell, Set.mem_ofPred_eq, h0]
      exact (Finset.ne_of_mem_erase hS).symm
    · rw [Finset.sum_eq_single (activeIndices R t)]
      · rw [Set.indicator_of_mem]
        rfl
      · intro S _ hne
        rw [Set.indicator_of_notMem]
        simp only [activeCell, Set.mem_ofPred_eq]
        exact Ne.symm hne
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩) hnot
  rw [hEq]
  refine MeasureTheory.integrable_finsetSum _ fun S hS ↦ ?_
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
  exact (integrableOn_const (hs := (volume_activeCell_lt_top R hne).ne)).integrable_indicator
    (measurableSet_activeCell R S)

/-! ### Optimal Offline Packing `optAt` and `opt` (Equation (2)) -/

/-- At time `t`, the active items of `R` can be repacked into `k` unit-capacity bins. -/
@[expose]
public def CanPackAt {d : ℕ} (R : List (Item d)) (t : ℝ) (k : ℕ) : Prop :=
  ∃ f : { i : Fin R.length // i ∈ activeIndices R t } → Fin k,
    ∀ (b : Fin k) (j : Fin d),
      ∑ i ∈ (activeIndices R t).attach.filter (fun i ↦ f i = b), R[i.1].size j ≤ 1

/-- Every active snapshot can be packed into at most `(activeIndices R t).card` bins. -/
theorem exists_canPackAt {d : ℕ} (R : List (Item d)) (t : ℝ) :
    ∃ k : ℕ, CanPackAt R t k := by
  classical
  refine ⟨(activeIndices R t).card, ?_⟩
  let e := (activeIndices R t).equivFin
  refine ⟨e, fun b j ↦ ?_⟩
  have hsub : (activeIndices R t).attach.filter (fun i ↦ e i = b) ⊆ {e.symm b} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
    simp [← hx]
  calc
    ∑ i ∈ (activeIndices R t).attach.filter (fun i ↦ e i = b), R[i.1].size j
      ≤ ∑ i ∈ ({e.symm b} : Finset { i : Fin R.length // i ∈ activeIndices R t }),
          R[i.1].size j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ R[i.1].size_nonneg j
    _ = R[(e.symm b).1].size j := Finset.sum_singleton _ _
    _ ≤ 1 := R[(e.symm b).1].size_le_one j

/-- `optAt R t` (`OPT(R, t)`): the minimum number of bins into which all items active at time `t`
can be repacked. -/
public noncomputable def optAt {d : ℕ} (R : List (Item d)) (t : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_canPackAt R t)

theorem optAt_spec {d : ℕ} (R : List (Item d)) (t : ℝ) :
    CanPackAt R t (optAt R t) := by
  classical
  exact Nat.find_spec (exists_canPackAt R t)

theorem optAt_le_of_canPackAt {d : ℕ} {R : List (Item d)} {t : ℝ} {k : ℕ}
    (hk : CanPackAt R t k) : optAt R t ≤ k := by
  classical
  exact Nat.find_min' (exists_canPackAt R t) hk

theorem optAt_eq_zero_of_empty {d : ℕ} {R : List (Item d)} {t : ℝ}
    (h : activeIndices R t = ∅) : optAt R t = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply optAt_le_of_canPackAt
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun b ↦ Fin.elim0 b⟩
  exfalso
  rw [h] at hi
  exact Finset.notMem_empty i hi

theorem one_le_optAt_of_nonempty {d : ℕ} {R : List (Item d)} {t : ℝ}
    (h : (activeIndices R t).Nonempty) : 1 ≤ optAt R t := by
  by_contra hlt
  have h0 : optAt R t = 0 := by omega
  rcases optAt_spec R t with ⟨f, _⟩
  rw [h0] at f
  rcases h with ⟨i, hi⟩
  exact Fin.elim0 (f ⟨i, hi⟩)

theorem activeSize_le_optAt {d : ℕ} (R : List (Item d)) (t : ℝ) (j : Fin d) :
    activeSize R t j ≤ (optAt R t : ℝ) := by
  classical
  rcases optAt_spec R t with ⟨f, hf⟩
  have h1 : activeSize R t j = ∑ i ∈ (activeIndices R t).attach, R[i.1].size j := by
    rw [activeSize, Finset.sum_apply]
    symm
    exact Finset.sum_attach (activeIndices R t) fun i ↦ R[i].size j
  rw [h1]
  have hpart : ∑ i ∈ (activeIndices R t).attach, R[i.1].size j =
      ∑ b : Fin (optAt R t),
        ∑ i ∈ (activeIndices R t).attach.filter (fun i ↦ f i = b), R[i.1].size j := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hpart]
  calc
    ∑ b : Fin (optAt R t),
        ∑ i ∈ (activeIndices R t).attach.filter (fun i ↦ f i = b), R[i.1].size j
      ≤ ∑ _b : Fin (optAt R t), (1 : ℝ) := Finset.sum_le_sum fun b _ ↦ hf b j
    _ = (optAt R t : ℝ) := by simp

theorem ceil_norm_activeSize_le_optAt {d : ℕ} (R : List (Item d)) (t : ℝ) :
    (Nat.ceil ‖activeSize R t‖ : ℝ) ≤ (optAt R t : ℝ) := by
  have hnorm : ‖activeSize R t‖ ≤ (optAt R t : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j ↦ ?_
    rw [Real.norm_of_nonneg (activeSize_nonneg R t j)]
    exact activeSize_le_optAt R t j
  exact_mod_cast Nat.ceil_le.mpr hnorm

/-- `optAt R t` depends only on the finite set `activeIndices R t`. -/
theorem optAt_eq_of_activeIndices_eq {d : ℕ} (R : List (Item d)) {t₁ t₂ : ℝ}
    (h : activeIndices R t₁ = activeIndices R t₂) : optAt R t₁ = optAt R t₂ := by
  have hiff : ∀ k, CanPackAt R t₁ k ↔ CanPackAt R t₂ k := by
    intro k
    have haux : ∀ (S₁ S₂ : Finset (Fin R.length)), S₁ = S₂ →
        ((∃ f : { i : Fin R.length // i ∈ S₁ } → Fin k,
          ∀ (b : Fin k) (j : Fin d),
            ∑ i ∈ S₁.attach.filter (fun i ↦ f i = b), R[i.1].size j ≤ 1) ↔
        (∃ f : { i : Fin R.length // i ∈ S₂ } → Fin k,
          ∀ (b : Fin k) (j : Fin d),
            ∑ i ∈ S₂.attach.filter (fun i ↦ f i = b), R[i.1].size j ≤ 1)) := by
      rintro S _ rfl
      exact Iff.rfl
    exact haux (activeIndices R t₁) (activeIndices R t₂) h
  apply le_antisymm
  · exact optAt_le_of_canPackAt ((hiff _).mpr (optAt_spec R t₂))
  · exact optAt_le_of_canPackAt ((hiff _).mp (optAt_spec R t₁))

theorem integrable_optAt {d : ℕ} (R : List (Item d)) :
    Integrable (fun t : ℝ ↦ (optAt R t : ℝ)) := by
  classical
  let g : Finset (Fin R.length) → ℝ := fun S ↦
    if h : ∃ t : ℝ, activeIndices R t = S then (optAt R h.choose : ℝ) else 0
  have hg0 : g ∅ = 0 := by
    simp only [g]
    split_ifs with h
    · exact_mod_cast optAt_eq_zero_of_empty h.choose_spec
    · rfl
  have hEq : (fun t : ℝ ↦ (optAt R t : ℝ)) = fun t ↦ g (activeIndices R t) := by
    funext t
    simp only [g]
    have hex : ∃ t' : ℝ, activeIndices R t' = activeIndices R t := ⟨t, rfl⟩
    simp only [hex, dite_true]
    exact_mod_cast (optAt_eq_of_activeIndices_eq R hex.choose_spec).symm
  rw [hEq]
  exact integrable_comp_activeIndices R g hg0

/-- The optimal offline cost `OPT(R)` (with repacking), defined as `∫ t, OPT(R, t) dt`. -/
public noncomputable def opt {d : ℕ} (R : List (Item d)) : ℝ :=
  ∫ t : ℝ, (optAt R t : ℝ)

theorem opt_nonneg {d : ℕ} (R : List (Item d)) : 0 ≤ opt R :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

theorem opt_nil {d : ℕ} : opt ([] : List (Item d)) = 0 := by
  have h : (fun t : ℝ ↦ (optAt ([] : List (Item d)) t : ℝ)) = 0 := by
    funext t
    have hemp : activeIndices ([] : List (Item d)) t = ∅ := by
      ext i
      exact Fin.elim0 i
    simp [optAt_eq_zero_of_empty hemp]
  simp [opt, h]

/-- Equation (2) (`eq:opt-objective`): for nonempty `R`, `opt R` equals the interval integral
`∫ t in min_{r ∈ R} a(r) .. max_{r ∈ R} e(r), OPT(R, t) dt`. -/
theorem opt_eq_intervalIntegral {d : ℕ} {R : List (Item d)} (hR : R ≠ []) :
    opt R = ∫ t in (minArrival R hR : ℝ)..(maxDeparture R hR : ℝ), (optAt R t : ℝ) := by
  have hle : (minArrival R hR : ℝ) ≤ (maxDeparture R hR : ℝ) := by
    exact_mod_cast le_of_lt (minArrival_lt_maxDeparture hR)
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Ico, opt]
  congr 1
  funext t
  by_cases ht : t ∈ Set.Ico (minArrival R hR : ℝ) (maxDeparture R hR : ℝ)
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    have hnot : t ∉ activeUnion R := fun hmem ↦ ht (activeUnion_subset_Ico hR hmem)
    have hemp : activeIndices R t = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      exact hnot ((mem_activeUnion_iff R t).mpr ⟨i, hi⟩)
    simp [optAt_eq_zero_of_empty hemp]

/-! ### Lemma 1 (`lem:lb-opt`): Lower Bounds on `OPT(R)` -/

/-- Lemma 1 (i) (`lem:lb-opt`): `opt R ≥ ∫_{min a(r)}^{max e(r)} ⌈‖s(R, t)‖_∞⌉ dt`. -/
theorem lem_lb_opt_ceil_integral {d : ℕ} {R : List (Item d)} (hR : R ≠ []) :
    ∫ t in (minArrival R hR : ℝ)..(maxDeparture R hR : ℝ),
      (Nat.ceil ‖activeSize R t‖ : ℝ) ≤ opt R := by
  have hle : (minArrival R hR : ℝ) ≤ (maxDeparture R hR : ℝ) := by
    exact_mod_cast le_of_lt (minArrival_lt_maxDeparture hR)
  have hint_ceil : Integrable (fun t : ℝ ↦ (Nat.ceil ‖activeSize R t‖ : ℝ)) := by
    let g : Finset (Fin R.length) → ℝ := fun S ↦ (Nat.ceil ‖∑ i ∈ S, R[i].size‖ : ℝ)
    exact integrable_comp_activeIndices R g (by simp [g])
  rw [opt_eq_intervalIntegral hR, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle]
  exact setIntegral_mono_on hint_ceil.integrableOn (integrable_optAt R).integrableOn
    measurableSet_Ioc fun t _ ↦ ceil_norm_activeSize_le_optAt R t

/-- Lemma 1 (ii) (`lem:lb-opt`, multiplied by `d`):
`∑_{r ∈ R} ‖s(r)‖_∞ * ℓ(I(r)) ≤ d * opt R`. -/
theorem lem_lb_opt_utilization_mul {d : ℕ} (R : List (Item d)) :
    ∑ i : Fin R.length, ‖R[i].size‖ * (R[i].duration : ℝ) ≤ (d : ℝ) * opt R := by
  have hint_norm : Integrable (fun t : ℝ ↦ ‖activeSize R t‖) :=
    integrable_comp_activeIndices R (fun S ↦ ‖∑ i ∈ S, R[i].size‖) (by simp)
  have hint_sum : Integrable (fun t : ℝ ↦ ∑ i ∈ activeIndices R t, ‖R[i].size‖) :=
    integrable_comp_activeIndices R (fun S ↦ ∑ i ∈ S, ‖R[i].size‖) (by simp)
  have hstep1 : ∫ t : ℝ, ‖activeSize R t‖ ≤ opt R := by
    refine integral_mono hint_norm (integrable_optAt R) fun t ↦ ?_
    exact le_trans (Nat.le_ceil ‖activeSize R t‖) (ceil_norm_activeSize_le_optAt R t)
  have hstep2 : ∫ t : ℝ, ∑ i ∈ activeIndices R t, ‖R[i].size‖ ≤
      (d : ℝ) * ∫ t : ℝ, ‖activeSize R t‖ := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono hint_sum (hint_norm.const_mul (d : ℝ)) fun t ↦ ?_
    exact (prop_norm_sum (activeIndices R t) (fun i ↦ R[i].size)
      (fun i _ j ↦ R[i].size_nonneg j)).2
  have hswap : ∫ t : ℝ, ∑ i ∈ activeIndices R t, ‖R[i].size‖ =
      ∑ i : Fin R.length, ‖R[i].size‖ * (R[i].duration : ℝ) := by
    have hfun : (fun t : ℝ ↦ ∑ i ∈ activeIndices R t, ‖R[i].size‖) =
        fun t ↦ ∑ i : Fin R.length, R[i].activeInterval.indicator (fun _ ↦ ‖R[i].size‖) t := by
      funext t
      classical
      have h1 : ∑ i : Fin R.length, R[i].activeInterval.indicator (fun _ ↦ ‖R[i].size‖) t =
          ∑ i ∈ Finset.univ.filter (fun i : Fin R.length ↦ t ∈ R[i].activeInterval),
            ‖R[i].size‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases ht : t ∈ R[i].activeInterval
        · simp only [Set.indicator_of_mem ht, ht, ite_true]
        · simp only [Set.indicator_of_notMem ht, ht, ite_false]
      rw [h1]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp [mem_activeIndices_iff]
    rw [hfun, MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_indicator_const _ R[i].measurableSet_activeInterval,
        smul_eq_mul, mul_comm, R[i].volume_real_activeInterval]
    · intro i _
      exact (integrableOn_const (hs := R[i].volume_activeInterval_lt_top.ne)).integrable_indicator
        R[i].measurableSet_activeInterval
  rw [← hswap]
  exact le_trans hstep2 (mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg d))

/-- Lemma 1 (ii) (`lem:lb-opt`): for `d ≥ 1`,
`(1 / d) * ∑_{r ∈ R} ‖s(r)‖_∞ * ℓ(I(r)) ≤ opt R`. -/
theorem lem_lb_opt_utilization {d : ℕ} (hd : 0 < d) (R : List (Item d)) :
    (1 / (d : ℝ)) * (∑ i : Fin R.length, ‖R[i].size‖ * (R[i].duration : ℝ)) ≤ opt R := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [one_div, inv_mul_le_iff₀ hd_pos]
  exact lem_lb_opt_utilization_mul R

/-- Lemma 1 (iii) (`lem:lb-opt`): `span R ≤ opt R`. -/
theorem lem_lb_opt_span {d : ℕ} (R : List (Item d)) : span R ≤ opt R := by
  have hint_ind : Integrable (fun t : ℝ ↦ (activeUnion R).indicator (1 : ℝ → ℝ) t) :=
    (integrableOn_const (hs := (volume_activeUnion_lt_top R).ne)).integrable_indicator
      (measurableSet_activeUnion R)
  rw [span, ← MeasureTheory.integral_indicator_one (measurableSet_activeUnion R), opt]
  refine integral_mono hint_ind (integrable_optAt R) fun t ↦ ?_
  by_cases ht : t ∈ activeUnion R
  · simp only [Set.indicator_of_mem ht, Pi.one_apply]
    exact_mod_cast one_le_optAt_of_nonempty ((mem_activeUnion_iff R t).mp ht)
  · simp only [Set.indicator_of_notMem ht]
    exact Nat.cast_nonneg _

/-! ### Packings and Packing Cost (Equation (1)) -/

/-- A valid non-repacking assignment of every item in `R` to one of `numBins` unit-capacity bins. -/
@[ext]
public structure Packing {d : ℕ} (R : List (Item d)) where
  /-- Number of bins used (`m`). -/
  numBins : ℕ
  /-- Bin assigned to each item `i : Fin R.length`. -/
  assign : Fin R.length → Fin numBins
  /-- Capacity feasibility at every time `t` and every dimension `j`. -/
  feasible : ∀ (b : Fin numBins) (t : ℝ) (j : Fin d),
    ∑ i ∈ (activeIndices R t).filter (fun i ↦ assign i = b), R[i].size j ≤ 1

/-- The set of times `t ∈ ℝ` when bin `b` contains at least one active item. -/
@[expose]
public def Packing.binActiveSet {d : ℕ} {R : List (Item d)} (P : Packing R)
    (b : Fin P.numBins) : Set ℝ :=
  ⋃ i ∈ Finset.univ.filter (fun i : Fin R.length ↦ P.assign i = b), R[i].activeInterval

/-- The usage time `span(R_b)` of bin `b` in packing `P`. -/
public noncomputable def Packing.binSpan {d : ℕ} {R : List (Item d)} (P : Packing R)
    (b : Fin P.numBins) : ℝ :=
  volume.real (P.binActiveSet b)

/-- Equation (1) (`eq:usage-time`): total cost `cost(P, R) = ∑_{b} span(R_b)`. -/
public noncomputable def Packing.cost {d : ℕ} {R : List (Item d)} (P : Packing R) : ℝ :=
  ∑ b : Fin P.numBins, P.binSpan b

/-- Number of bins open at time `t` in packing `P`. -/
public noncomputable def Packing.openBinCount {d : ℕ} {R : List (Item d)} (P : Packing R)
    (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun b : Fin P.numBins ↦ t ∈ P.binActiveSet b)).card

theorem Packing.mem_binActiveSet_iff {d : ℕ} {R : List (Item d)} (P : Packing R)
    (b : Fin P.numBins) (t : ℝ) :
    t ∈ P.binActiveSet b ↔ ∃ i : Fin R.length, P.assign i = b ∧ t ∈ R[i].activeInterval := by
  simp [Packing.binActiveSet]

@[measurability]
theorem Packing.measurableSet_binActiveSet {d : ℕ} {R : List (Item d)} (P : Packing R)
    (b : Fin P.numBins) : MeasurableSet (P.binActiveSet b) :=
  Finset.measurableSet_biUnion _ fun i _ ↦ R[i].measurableSet_activeInterval

theorem Packing.volume_binActiveSet_lt_top {d : ℕ} {R : List (Item d)} (P : Packing R)
    (b : Fin P.numBins) : volume (P.binActiveSet b) < ⊤ := by
  have hsub : P.binActiveSet b ⊆ activeUnion R := by
    intro t ht
    rcases (P.mem_binActiveSet_iff b t).mp ht with ⟨i, _, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  exact lt_of_le_of_lt (measure_mono hsub) (volume_activeUnion_lt_top R)

theorem Packing.binSpan_eq_volume_real {d : ℕ} {R : List (Item d)} (P : Packing R)
    (b : Fin P.numBins) : P.binSpan b = volume.real (P.binActiveSet b) := by
  rfl

theorem Packing.cost_eq_sum_binSpan {d : ℕ} {R : List (Item d)} (P : Packing R) :
    P.cost = ∑ b : Fin P.numBins, P.binSpan b := by
  rfl

theorem Packing.binSpan_nonneg {d : ℕ} {R : List (Item d)} (P : Packing R)
    (b : Fin P.numBins) : 0 ≤ P.binSpan b :=
  MeasureTheory.measureReal_nonneg

theorem Packing.cost_nonneg {d : ℕ} {R : List (Item d)} (P : Packing R) : 0 ≤ P.cost :=
  Finset.sum_nonneg fun b _ ↦ P.binSpan_nonneg b

theorem Packing.integrable_openBinCount {d : ℕ} {R : List (Item d)} (P : Packing R) :
    Integrable (fun t : ℝ ↦ (P.openBinCount t : ℝ)) := by
  classical
  have hEq : (fun t : ℝ ↦ (P.openBinCount t : ℝ)) =
      fun t ↦ ∑ b : Fin P.numBins, (P.binActiveSet b).indicator (fun _ ↦ (1 : ℝ)) t := by
    funext t
    simp only [Packing.openBinCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : t ∈ P.binActiveSet b <;> simp [hb]
  rw [hEq]
  exact MeasureTheory.integrable_finsetSum _ fun b _ ↦
    (integrableOn_const (hs := (P.volume_binActiveSet_lt_top b).ne)).integrable_indicator
      (P.measurableSet_binActiveSet b)

/-- Integral characterization of packing cost: `P.cost = ∫ t, P.openBinCount t dt`. -/
theorem Packing.cost_eq_integral {d : ℕ} {R : List (Item d)} (P : Packing R) :
    P.cost = ∫ t : ℝ, (P.openBinCount t : ℝ) := by
  classical
  have hEq : (fun t : ℝ ↦ (P.openBinCount t : ℝ)) =
      fun t ↦ ∑ b : Fin P.numBins, (P.binActiveSet b).indicator (1 : ℝ → ℝ) t := by
    funext t
    simp only [Packing.openBinCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : t ∈ P.binActiveSet b
    · simp only [Set.indicator_of_mem hb, Pi.one_apply, hb, ite_true, Nat.cast_one]
    · simp only [Set.indicator_of_notMem hb, hb, ite_false, Nat.cast_zero]
  rw [hEq, MeasureTheory.integral_finsetSum]
  · simp only [Packing.cost, Packing.binSpan]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact (MeasureTheory.integral_indicator_one (P.measurableSet_binActiveSet b)).symm
  · intro b _
    exact (integrableOn_const (hs := (P.volume_binActiveSet_lt_top b).ne)).integrable_indicator
      (P.measurableSet_binActiveSet b)

theorem Packing.optAt_le_openBinCount {d : ℕ} {R : List (Item d)} (P : Packing R) (t : ℝ) :
    optAt R t ≤ P.openBinCount t := by
  classical
  let openBins : Finset (Fin P.numBins) :=
    Finset.univ.filter (fun b : Fin P.numBins ↦ t ∈ P.binActiveSet b)
  change optAt R t ≤ openBins.card
  apply optAt_le_of_canPackAt
  let e := openBins.equivFin
  let g : { i : Fin R.length // i ∈ activeIndices R t } → Fin openBins.card :=
    fun x ↦ e ⟨P.assign x.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (P.mem_binActiveSet_iff _ t).mpr
        ⟨x.1, rfl, (mem_activeIndices_iff R t x.1).mp x.2⟩⟩⟩
  refine ⟨g, fun b j ↦ ?_⟩
  let b' : Fin P.numBins := (e.symm b).1
  have hsum : ∑ i ∈ (activeIndices R t).attach.filter (fun x ↦ g x = b), R[i.1].size j =
      ∑ i ∈ (activeIndices R t).filter (fun i ↦ P.assign i = b'), R[i].size j := by
    refine Finset.sum_nbij (fun x ↦ x.1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
      refine Finset.mem_filter.mpr ⟨x.2, ?_⟩
      have hsub : (⟨P.assign x.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (P.mem_binActiveSet_iff _ t).mpr
            ⟨x.1, rfl, (mem_activeIndices_iff R t x.1).mp x.2⟩⟩⟩ : { y // y ∈ openBins }) =
          e.symm b := e.injective (by simpa [g] using hx)
      exact congrArg Subtype.val hsub
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter] at hi
      refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_attach, true_and, g]
      have hsub : (⟨P.assign i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (P.mem_binActiveSet_iff _ t).mpr
            ⟨i, rfl, (mem_activeIndices_iff R t i).mp hi.1⟩⟩⟩ : { y // y ∈ openBins }) =
          e.symm b := Subtype.ext hi.2
      rw [hsub, Equiv.apply_symm_apply]
    · intro _ _
      rfl
  rw [hsum]
  exact P.feasible b' t j

/-- Every valid non-repacking packing has cost at least `opt R`. -/
theorem Packing.opt_le_cost {d : ℕ} {R : List (Item d)} (P : Packing R) :
    opt R ≤ P.cost := by
  rw [opt, P.cost_eq_integral]
  exact integral_mono (integrable_optAt R) P.integrable_openBinCount
    fun t ↦ Nat.cast_le.mpr (P.optAt_le_openBinCount t)

/-- Shared feasibility constructor: if an assignment `assign : Fin R.length → Fin m` respects
capacity at every arrival step `k` (among items `i < k` assigned to `assign k` with
`R[k].arrival < R[i].departure`), then it yields a valid `Packing R`. -/
@[expose]
public def Packing.ofStepFeasible {d : ℕ} (R : List (Item d)) (m : ℕ)
    (assign : Fin R.length → Fin m)
    (hstep : ∀ (k : Fin R.length) (j : Fin d),
      (∑ i ∈ (Finset.univ : Finset (Fin R.length)).filter
        (fun i ↦ i.1 < k.1 ∧ assign i = assign k ∧ R[k].arrival < R[i].departure), R[i].size j) +
        R[k].size j ≤ 1) : Packing R where
  numBins := m
  assign := assign
  feasible := by
    intro b t j
    classical
    set act := (activeIndices R t).filter (fun i ↦ assign i = b)
    by_cases hemp : act = ∅
    · simp only [hemp, Finset.sum_empty, zero_le_one]
    · have hne : act.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let kMax : Fin R.length := act.max' hne
      have hkMax_mem : kMax ∈ act := Finset.max'_mem act hne
      have hkMax_act : t ∈ R[kMax].activeInterval :=
        (mem_activeIndices_iff R t kMax).mp (Finset.mem_filter.mp hkMax_mem).1
      have hkMax_bin : assign kMax = b := (Finset.mem_filter.mp hkMax_mem).2
      have hfit := hstep kMax j
      rw [← Finset.add_sum_erase act (fun i ↦ R[i].size j) hkMax_mem, add_comm]
      have hsub : act.erase kMax ⊆ (Finset.univ : Finset (Fin R.length)).filter
          (fun i ↦ i.1 < kMax.1 ∧ assign i = assign kMax ∧ R[kMax].arrival < R[i].departure) := by
        intro i hi
        rw [Finset.mem_erase] at hi
        have hle : i ≤ kMax := Finset.le_max' act i hi.2
        have hlt : i.1 < kMax.1 := Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hi.1)
        have hi_act : t ∈ R[i].activeInterval :=
          (mem_activeIndices_iff R t i).mp (Finset.mem_filter.mp hi.2).1
        have hi_bin : assign i = assign kMax :=
          (Finset.mem_filter.mp hi.2).2.trans hkMax_bin.symm
        have harr_lt : R[kMax].arrival < R[i].departure := by
          exact_mod_cast lt_of_le_of_lt hkMax_act.1 hi_act.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hi_bin, harr_lt⟩
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ R[i].size_nonneg j
      linarith

end Papers.arxiv_2304_08648
