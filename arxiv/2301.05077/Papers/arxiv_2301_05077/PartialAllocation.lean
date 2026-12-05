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

public import Papers.arxiv_2301_05077.TimeAggregation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charger Lower Bounds, Partial Allocations, and Static Scaling Guarantee

This module establishes installed charger count lower bounds and single-type tight-capacity
formulas from `SP-CFL` feasibility, defines partial multi-period demand allocations and served or
unserved demand fractions, and proves the `1 - 1 / T` unserved-demand upper bound for uniformly
scaled static `SP-CFL` assignments.

## Main declarations

- `Papers.arxiv_2301_05077.IsSPFeasible.totalSPDemand_le_horizon_mul_chargers`,
  `Papers.arxiv_2301_05077.IsSPFeasible.totalSPDemand_div_horizon_le_chargers`,
  `Papers.arxiv_2301_05077.sum_chargers_eq_of_sum_capacity_eq`,
  `Papers.arxiv_2301_05077.sum_chargers_eq_div_horizon_of_sum_capacity_eq`: Installed charger
  lower bounds and single-charger-type tight-capacity formulas from `SP-CFL` feasibility.
- `Papers.arxiv_2301_05077.IsMPPartialAllocation`,
  `Papers.arxiv_2301_05077.IsMPFeasible.isMPPartialAllocation`,
  `Papers.arxiv_2301_05077.servedMPDemand`, `Papers.arxiv_2301_05077.unservedMPDemand`,
  `Papers.arxiv_2301_05077.unservedMPFraction`: Partial multi-period allocation predicate and
  served or unserved demand fractions.
- `Papers.arxiv_2301_05077.scaledSPAssignment`,
  `Papers.arxiv_2301_05077.IsSPFeasible.isMPPartialAllocation_scaledSPAssignment`,
  `Papers.arxiv_2301_05077.IsSPFeasible.div_horizon_le_servedMPDemand_scaledSPAssignment`,
  `Papers.arxiv_2301_05077.IsSPFeasible.unservedMPFraction_scaledSPAssignment_le`: Best-case
  static scaling bound showing at most `1 - 1 / T` of total demand is unserved.

## Source correspondence

- Aggregate capacity inequality and single-type installed charger count formulas:
  `\label{sec:WCAnalysis}` and `\label{eq:total-sum}` (Section 4, lines 510–533) of
  `arXiv:2301.05077v1`.
- Worst-case `1 - 1 / T` unserved demand fraction: `\label{prp:errorbound}` (Section 4,
  lines 503–506).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05077

/-! ### Installed Charger Lower Bounds from `SP-CFL` Feasibility -/

section ChargerLowerBounds

variable {I J K L : Type*}

/-- For any feasible `SP-CFL` solution with positive recharge durations `0 < R k`, total
single-period demand is at most `T` times the total number of installed chargers. -/
theorem IsSPFeasible.totalSPDemand_le_horizon_mul_chargers
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {d : I → ℝ} {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net d (spThroughput T R) z y x) :
    totalSPDemand d ≤ (T : ℝ) * ∑ j : J, ∑ k : K, (y j k : ℝ) := by
  have hcap := h.totalSPDemand_le_sum_capacity
  calc
    totalSPDemand d
        ≤ ∑ j : J, ∑ k : K, spThroughput T R k * (y j k : ℝ) := hcap
    _ ≤ ∑ j : J, ∑ k : K, (T : ℝ) * (y j k : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          have htp : spThroughput T R k ≤ (T : ℝ) := by
            rw [spThroughput_def]
            have hk1 : (1 : ℝ) ≤ (R k : ℝ) := by exact_mod_cast hR k
            exact div_le_self (Nat.cast_nonneg T) hk1
          exact mul_le_mul_of_nonneg_right htp (Nat.cast_nonneg (y j k))
    _ = (T : ℝ) * ∑ j : J, ∑ k : K, (y j k : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- For any feasible `SP-CFL` solution over a positive horizon `0 < T` with positive recharge
durations `0 < R k`, the total number of installed chargers is at least `totalSPDemand d / T`. -/
theorem IsSPFeasible.totalSPDemand_div_horizon_le_chargers
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {d : I → ℝ} {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net d (spThroughput T R) z y x) :
    totalSPDemand d / (T : ℝ) ≤ ∑ j : J, ∑ k : K, (y j k : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hT), mul_comm]
  exact h.totalSPDemand_le_horizon_mul_chargers hR

/-- With a single charger type (`Unique K`), positive horizon `0 < T`, and positive recharge
duration `0 < R default`, exact saturation of total capacity determines the total number of
installed chargers as `(R default * totalSPDemand d) / T`. -/
theorem sum_chargers_eq_of_sum_capacity_eq
    [Fintype I] [Fintype J] [Unique K] {T : ℕ} (hT : 0 < T)
    {R : K → ℕ} (hR : 0 < R default)
    {d : I → ℝ} {y : J → K → ℕ}
    (hsat : (∑ j : J, spThroughput T R default * (y j default : ℝ)) = totalSPDemand d) :
    (∑ j : J, (y j default : ℝ)) = ((R default : ℝ) * totalSPDemand d) / (T : ℝ) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT)
  have hR_ne : (R default : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hR)
  rw [← Finset.mul_sum, spThroughput_def] at hsat
  have hmul : (T : ℝ) * ∑ j : J, (y j default : ℝ) = (R default : ℝ) * totalSPDemand d := by
    calc
      (T : ℝ) * ∑ j : J, (y j default : ℝ)
          = ((T : ℝ) / (R default : ℝ) * ∑ j : J, (y j default : ℝ)) * (R default : ℝ) := by
            field_simp
      _ = totalSPDemand d * (R default : ℝ) := by rw [hsat]
      _ = (R default : ℝ) * totalSPDemand d := mul_comm _ _
  exact eq_div_of_mul_eq hT_ne (by linarith)

/-- Specialization of the single-type tight-capacity formula when the recharge duration is `1`
period (`R default = 1`), yielding `∑ j, y j default = totalSPDemand d / T`. -/
theorem sum_chargers_eq_div_horizon_of_sum_capacity_eq
    [Fintype I] [Fintype J] [Unique K] {T : ℕ} (hT : 0 < T)
    {R : K → ℕ} (hR1 : R default = 1)
    {d : I → ℝ} {y : J → K → ℕ}
    (hsat : (∑ j : J, spThroughput T R default * (y j default : ℝ)) = totalSPDemand d) :
    (∑ j : J, (y j default : ℝ)) = totalSPDemand d / (T : ℝ) := by
  have hR : 0 < R default := by rw [hR1]; exact zero_lt_one
  have heq := sum_chargers_eq_of_sum_capacity_eq hT hR hsat
  simpa [hR1] using heq

end ChargerLowerBounds

/-! ### Partial Multi-Period Allocations and Static Scaling Bound -/

section PartialAllocations

variable {I J K L : Type*}

/-- Feasibility predicate for a partial multi-period demand allocation `xPart` relative to installed
charger counts `y` and recharge durations `R`: nonnegative fractions `0 ≤ xPart t i j k`, at most
unit assignment `∑_{j,k} xPart t i j k ≤ 1` per node and period, and rolling active-window
charger occupancy `activeChargerLoad R d xPart t j k ≤ y j k`. -/
def IsMPPartialAllocation [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ)
    (xPart : Fin T → I → J → K → ℝ) : Prop :=
  (∀ t i j k, 0 ≤ xPart t i j k) ∧
    (∀ t i, ∑ j : J, ∑ k : K, xPart t i j k ≤ 1) ∧
    (∀ t j k, activeChargerLoad R d xPart t j k ≤ (y j k : ℝ))

theorem isMPPartialAllocation_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (xPart : Fin T → I → J → K → ℝ) :
    IsMPPartialAllocation R d y xPart =
      ((∀ t i j k, 0 ≤ xPart t i j k) ∧
        (∀ t i, ∑ j : J, ∑ k : K, xPart t i j k ≤ 1) ∧
        (∀ t j k, activeChargerLoad R d xPart t j k ≤ (y j k : ℝ))) := by rfl

@[simp, grind =]
theorem isMPPartialAllocation_iff [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (y : J → K → ℕ) (xPart : Fin T → I → J → K → ℝ) :
    IsMPPartialAllocation R d y xPart ↔
      (∀ t i j k, 0 ≤ xPart t i j k) ∧
        (∀ t i, ∑ j : J, ∑ k : K, xPart t i j k ≤ 1) ∧
        (∀ t j k, activeChargerLoad R d xPart t j k ≤ (y j k : ℝ)) := by rfl

/-- Every feasible `MP-CFL` solution is a partial multi-period allocation. -/
theorem IsMPFeasible.isMPPartialAllocation
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {net : ChargingNetwork I J K L} {R : K → ℕ} {d : Fin T → I → ℝ}
    {z : J → ℕ} {y : J → K → ℕ} {x : Fin T → I → J → K → ℝ}
    (h : IsMPFeasible net R d z y x) :
    IsMPPartialAllocation R d y x := by
  rw [isMPFeasible_iff_activeChargerLoad] at h
  rcases h with ⟨_, hbox, hsum, _, hact⟩
  exact ⟨fun t i j k ↦ (hbox t i j k).1, fun t i ↦ le_of_eq (hsum t i), hact⟩

/-- Total multi-period charging demand served by a partial allocation `xPart`. -/
def servedMPDemand [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (d : Fin T → I → ℝ) (xPart : Fin T → I → J → K → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : I, d t i * ∑ j : J, ∑ k : K, xPart t i j k

theorem servedMPDemand_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (d : Fin T → I → ℝ) (xPart : Fin T → I → J → K → ℝ) :
    servedMPDemand d xPart =
      ∑ t : Fin T, ∑ i : I, d t i * ∑ j : J, ∑ k : K, xPart t i j k := by rfl

@[simp, grind =]
theorem servedMPDemand_zero [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (d : Fin T → I → ℝ) :
    servedMPDemand d (0 : Fin T → I → J → K → ℝ) = 0 := by simp [servedMPDemand]

/-- Total multi-period charging demand left unserved by a partial allocation `xPart`. -/
def unservedMPDemand [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (d : Fin T → I → ℝ) (xPart : Fin T → I → J → K → ℝ) : ℝ :=
  totalMPDemand d - servedMPDemand d xPart

theorem unservedMPDemand_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (d : Fin T → I → ℝ) (xPart : Fin T → I → J → K → ℝ) :
    unservedMPDemand d xPart = totalMPDemand d - servedMPDemand d xPart := by rfl

/-- Unserved demand expressed as the period-node sum of unallocated demand fractions. -/
theorem unservedMPDemand_eq_sum [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (d : Fin T → I → ℝ) (xPart : Fin T → I → J → K → ℝ) :
    unservedMPDemand d xPart =
      ∑ t : Fin T, ∑ i : I, d t i * (1 - ∑ j : J, ∑ k : K, xPart t i j k) := by
  rw [unservedMPDemand_def, totalMPDemand_def, servedMPDemand_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Fraction of total multi-period demand left unserved by a partial allocation `xPart`. -/
noncomputable def unservedMPFraction [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (d : Fin T → I → ℝ) (xPart : Fin T → I → J → K → ℝ) : ℝ :=
  unservedMPDemand d xPart / totalMPDemand d

theorem unservedMPFraction_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (d : Fin T → I → ℝ) (xPart : Fin T → I → J → K → ℝ) :
    unservedMPFraction d xPart = unservedMPDemand d xPart / totalMPDemand d := by rfl

/-- Unserved demand fraction rewritten as `1 - servedMPDemand / totalMPDemand` when total demand
is nonzero. -/
theorem unservedMPFraction_eq_one_sub [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {d : Fin T → I → ℝ} (htot : totalMPDemand d ≠ 0) (xPart : Fin T → I → J → K → ℝ) :
    unservedMPFraction d xPart = 1 - servedMPDemand d xPart / totalMPDemand d := by
  rw [unservedMPFraction_def, unservedMPDemand_def, sub_div, div_self htot]

/-- Served multi-period demand is nonnegative when node demands and allocation fractions are
nonnegative. -/
theorem servedMPDemand_nonneg [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {R : K → ℕ} {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {y : J → K → ℕ} {xPart : Fin T → I → J → K → ℝ}
    (hpart : IsMPPartialAllocation R d y xPart) :
    0 ≤ servedMPDemand d xPart := by
  rw [servedMPDemand_def]
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hd t i) <| Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ hpart.1 t i j k

/-- Served multi-period demand never exceeds total multi-period demand for any partial allocation
under nonnegative demands. -/
theorem servedMPDemand_le_totalMPDemand [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {R : K → ℕ} {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {y : J → K → ℕ} {xPart : Fin T → I → J → K → ℝ}
    (hpart : IsMPPartialAllocation R d y xPart) :
    servedMPDemand d xPart ≤ totalMPDemand d := by
  rw [servedMPDemand_def, totalMPDemand_def]
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  calc
    d t i * ∑ j : J, ∑ k : K, xPart t i j k
        ≤ d t i * 1 := mul_le_mul_of_nonneg_left (hpart.2.1 t i) (hd t i)
    _ = d t i := mul_one _

/-- Unserved multi-period demand is nonnegative for any partial allocation under nonnegative
demands. -/
theorem unservedMPDemand_nonneg [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {R : K → ℕ} {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {y : J → K → ℕ} {xPart : Fin T → I → J → K → ℝ}
    (hpart : IsMPPartialAllocation R d y xPart) :
    0 ≤ unservedMPDemand d xPart := by
  rw [unservedMPDemand_def]
  exact sub_nonneg.mpr (servedMPDemand_le_totalMPDemand hd hpart)

/-- Unserved multi-period demand never exceeds total multi-period demand for any partial
allocation under nonnegative demands. -/
theorem unservedMPDemand_le_totalMPDemand [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {R : K → ℕ} {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {y : J → K → ℕ} {xPart : Fin T → I → J → K → ℝ}
    (hpart : IsMPPartialAllocation R d y xPart) :
    unservedMPDemand d xPart ≤ totalMPDemand d := by
  rw [unservedMPDemand_def]
  exact sub_le_self _ (servedMPDemand_nonneg hd hpart)

/-- The unserved demand fraction of any partial allocation lies in `[0, ∞)` under positive total
demand and nonnegative period demands. -/
theorem unservedMPFraction_nonneg [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {R : K → ℕ} {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    {y : J → K → ℕ} {xPart : Fin T → I → J → K → ℝ}
    (hpart : IsMPPartialAllocation R d y xPart) :
    0 ≤ unservedMPFraction d xPart :=
  div_nonneg (unservedMPDemand_nonneg hd hpart) (le_of_lt hpos)

/-- The unserved demand fraction of any partial allocation is at most `1` under positive total
demand and nonnegative period demands. -/
theorem unservedMPFraction_le_one [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {R : K → ℕ} {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    {y : J → K → ℕ} {xPart : Fin T → I → J → K → ℝ}
    (hpart : IsMPPartialAllocation R d y xPart) :
    unservedMPFraction d xPart ≤ 1 := by
  rw [unservedMPFraction_def, div_le_one hpos]
  exact unservedMPDemand_le_totalMPDemand hd hpart

/-- Uniformly scaled static assignment converting a single-period `SP-CFL` assignment `x` into a
partial multi-period allocation by scaling charger type `k` by `min 1 (R k / T)`. -/
noncomputable def scaledSPAssignment (T : ℕ) (R : K → ℕ) (x : I → J → K → ℝ) :
    Fin T → I → J → K → ℝ :=
  fun _ i j k ↦ min 1 ((R k : ℝ) / (T : ℝ)) * x i j k

theorem scaledSPAssignment_def (T : ℕ) (R : K → ℕ) (x : I → J → K → ℝ) :
    scaledSPAssignment T R x = fun _ i j k ↦ min 1 ((R k : ℝ) / (T : ℝ)) * x i j k := by
  rfl

@[simp, grind =]
theorem scaledSPAssignment_apply (T : ℕ) (R : K → ℕ) (x : I → J → K → ℝ)
    (t : Fin T) (i : I) (j : J) (k : K) :
    scaledSPAssignment T R x t i j k = min 1 ((R k : ℝ) / (T : ℝ)) * x i j k := by
  rfl

/-- Scaling any feasible `SP-CFL` assignment by `min 1 (R k / T)` produces a valid partial
multi-period allocation respecting all rolling active-window charger occupancy constraints. -/
theorem IsSPFeasible.isMPPartialAllocation_scaledSPAssignment
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net (aggNodeDemand d) (spThroughput T R) z y x) :
    IsMPPartialAllocation R d y (scaledSPAssignment T R x) := by
  rw [isSPFeasible_iff] at h
  rcases h with ⟨_, hbox, hsum, hcap, _⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  rw [isMPPartialAllocation_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t i j k
    have hfac : 0 ≤ min 1 ((R k : ℝ) / (T : ℝ)) :=
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (le_of_lt hT_pos))
    exact mul_nonneg hfac (hbox i j k).1
  · intro t i
    calc
      (∑ j : J, ∑ k : K, scaledSPAssignment T R x t i j k)
          ≤ ∑ j : J, ∑ k : K, 1 * x i j k := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
            rw [scaledSPAssignment_apply]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hbox i j k).1
      _ = 1 := by simp [hsum i]
  · intro t j k
    have hR_ne : (R k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hR k))
    have hnonneg_load : 0 ≤ ∑ i : I, aggNodeDemand d i * x i j k :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (aggNodeDemand_nonneg fun s ↦ hd s i) (hbox i j k).1
    calc
      activeChargerLoad R d (scaledSPAssignment T R x) t j k
          = ∑ i : I, ∑ s ∈ activeWindow (R k) t,
              d s i * (min 1 ((R k : ℝ) / (T : ℝ)) * x i j k) := by
            simp only [activeChargerLoad_def, scaledSPAssignment_apply]
      _ = min 1 ((R k : ℝ) / (T : ℝ)) *
            ∑ i : I, (∑ s ∈ activeWindow (R k) t, d s i) * x i j k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ min 1 ((R k : ℝ) / (T : ℝ)) * ∑ i : I, aggNodeDemand d i * x i j k := by
            refine mul_le_mul_of_nonneg_left ?_
              (le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (le_of_lt hT_pos)))
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hbox i j k).1
            rw [aggNodeDemand_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ ↦ hd s i
      _ ≤ ((R k : ℝ) / (T : ℝ)) * ∑ i : I, aggNodeDemand d i * x i j k :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hnonneg_load
      _ ≤ ((R k : ℝ) / (T : ℝ)) * (spThroughput T R k * (y j k : ℝ)) :=
            mul_le_mul_of_nonneg_left (hcap j k)
              (div_nonneg (Nat.cast_nonneg _) (le_of_lt hT_pos))
      _ = (y j k : ℝ) := by
            rw [spThroughput_def]
            field_simp

/-- The scaled assignment `scaledSPAssignment T R x` of any feasible `SP-CFL` solution serves at
least `(1 / T) * totalMPDemand d`. -/
theorem IsSPFeasible.div_horizon_le_servedMPDemand_scaledSPAssignment
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net (aggNodeDemand d) (spThroughput T R) z y x) :
    (1 / (T : ℝ)) * totalMPDemand d ≤ servedMPDemand d (scaledSPAssignment T R x) := by
  rw [isSPFeasible_iff] at h
  rcases h with ⟨_, hbox, hsum, _, _⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hinv_le_one : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ hT_one (le_of_lt hT_pos)
  calc
    (1 / (T : ℝ)) * totalMPDemand d
        = ∑ t : Fin T, ∑ i : I, d t i * ∑ j : J, ∑ k : K, (1 / (T : ℝ)) * x i j k := by
          rw [totalMPDemand_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinner : (∑ j : J, ∑ k : K, (1 / (T : ℝ)) * x i j k) = 1 / (T : ℝ) := by
            calc
              (∑ j : J, ∑ k : K, (1 / (T : ℝ)) * x i j k)
                  = (1 / (T : ℝ)) * ∑ j : J, ∑ k : K, x i j k := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
              _ = 1 / (T : ℝ) := by rw [hsum i, mul_one]
          rw [hinner, mul_comm]
    _ ≤ servedMPDemand d (scaledSPAssignment T R x) := by
          rw [servedMPDemand_def]
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hd t i)
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [scaledSPAssignment_apply]
          have hR1 : (1 : ℝ) ≤ (R k : ℝ) := by exact_mod_cast hR k
          have hinv_le_ratio : 1 / (T : ℝ) ≤ (R k : ℝ) / (T : ℝ) :=
            div_le_div_of_nonneg_right hR1 (le_of_lt hT_pos)
          exact mul_le_mul_of_nonneg_right (le_min hinv_le_one hinv_le_ratio) (hbox i j k).1

/-- The scaled assignment `scaledSPAssignment T R x` of any feasible `SP-CFL` solution achieves an
unserved multi-period demand fraction of at most `1 - 1 / T`. -/
theorem IsSPFeasible.unservedMPFraction_scaledSPAssignment_le
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ} (hT : 0 < T)
    {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : ∀ k, 0 < R k)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i) (hpos : 0 < totalMPDemand d)
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (h : IsSPFeasible net (aggNodeDemand d) (spThroughput T R) z y x) :
    unservedMPFraction d (scaledSPAssignment T R x) ≤ 1 - 1 / (T : ℝ) := by
  have hserv := h.div_horizon_le_servedMPDemand_scaledSPAssignment hT hR hd
  rw [unservedMPFraction_eq_one_sub (ne_of_gt hpos)]
  have hfrac : 1 / (T : ℝ) ≤ servedMPDemand d (scaledSPAssignment T R x) / totalMPDemand d := by
    rw [le_div_iff₀ hpos]
    exact hserv
  linarith

end PartialAllocations

end Papers.arxiv_2301_05077
