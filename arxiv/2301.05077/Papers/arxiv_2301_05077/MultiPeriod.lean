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

public import Papers.arxiv_2301_05077.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Multi-Period Capacitated Charging Station Location Model (`MP-CFL`)

This module formalizes the multi-period mixed-integer linear programming model (`MP-CFL`) over a
discretized planning horizon `Fin T` with consecutive multi-period recharge durations `R_k` and
rolling active-charger occupancy constraints.

## Main declarations

- `Papers.arxiv_2301_05077.spThroughput`, `Papers.arxiv_2301_05077.rechargeDuration_eq_div`:
  Horizon-level charger throughput `p_k = T / R_k` and reciprocal relation `R_k = T / p_k`.
- `Papers.arxiv_2301_05077.totalMPDemand`, `Papers.arxiv_2301_05077.aggNodeDemand`,
  `Papers.arxiv_2301_05077.mpAvgDist`, `Papers.arxiv_2301_05077.mpObjective`: Multi-period
  demand totals, node-aggregated horizon demand, average travel distance, and multi-period
  objective.
- `Papers.arxiv_2301_05077.activeWindow`, `Papers.arxiv_2301_05077.activeChargerLoad`,
  `Papers.arxiv_2301_05077.IsMPFeasible`, `Papers.arxiv_2301_05077.IsMPOptimal`: Rolling
  active-charging windows, split early-horizon (`t < R_k`) and rolling-window (`t ≥ R_k`) charger
  occupancy constraints, unified active-load equivalence (`isMPFeasible_iff_activeChargerLoad`), and
  global `MP-CFL` optimality.

## Source correspondence

- Multi-period MILP `MP-CFL`: `\label{sec:MP-CFLP}` (Section 3.2, lines 413–493) of
  `arXiv:2301.05077v1`, parameter relation `R_k = T / p_k` (line 421), objective `\label{M1:OF}`,
  and constraints `\label{M1:C1}`,
  `\label{M1:C8}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05077

variable {I J K L : Type*}

/-- Horizon-level charger throughput `p_k = T / R_k` corresponding to a discretized horizon of `T`
periods and a per-vehicle recharge duration of `R_k` consecutive periods. -/
noncomputable def spThroughput (T : ℕ) (R : K → ℕ) (k : K) : ℝ :=
  (T : ℝ) / (R k : ℝ)

theorem spThroughput_def (T : ℕ) (R : K → ℕ) (k : K) :
    spThroughput T R k = (T : ℝ) / (R k : ℝ) := by
  rfl

/-- Charger throughput is strictly positive when the horizon length `T` and recharge duration
`R k` are positive. -/
theorem spThroughput_pos {T : ℕ} (hT : 0 < T) {R : K → ℕ} {k : K} (hR : 0 < R k) :
    0 < spThroughput T R k := by
  unfold spThroughput
  positivity

/-- Multiplying horizon throughput `T / R_k` by recharge duration `R_k` recovers `T`. -/
theorem spThroughput_mul_eq (T : ℕ) {R : K → ℕ} {k : K} (hR : R k ≠ 0) :
    spThroughput T R k * (R k : ℝ) = (T : ℝ) := by
  have hR' : (R k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR
  exact div_mul_cancel₀ (T : ℝ) hR'

/-- Recharge duration satisfies `R_k = T / p_k` whenever `0 < T` and `0 < R_k`. -/
theorem rechargeDuration_eq_div {T : ℕ} (hT : 0 < T) {R : K → ℕ} {k : K} (hR : 0 < R k) :
    (R k : ℝ) = (T : ℝ) / spThroughput T R k := by
  unfold spThroughput
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT)
  have hR' : (R k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hR)
  field_simp

/-- Total multi-period charging demand summed across all time periods and demand nodes. -/
def totalMPDemand [Fintype I] {T : ℕ} (d : Fin T → I → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : I, d t i

theorem totalMPDemand_def [Fintype I] {T : ℕ} (d : Fin T → I → ℝ) :
    totalMPDemand d = ∑ t : Fin T, ∑ i : I, d t i := by
  rfl

@[simp, grind =]
theorem totalMPDemand_zero [Fintype I] {T : ℕ} :
    totalMPDemand (0 : Fin T → I → ℝ) = 0 := by
  simp [totalMPDemand]

/-- Total multi-period demand is nonnegative when all period-node demands are nonnegative. -/
theorem totalMPDemand_nonneg [Fintype I] {T : ℕ} {d : Fin T → I → ℝ}
    (hd : ∀ t i, 0 ≤ d t i) :
    0 ≤ totalMPDemand d :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ hd t i

/-- Aggregate horizon demand `∑_t d_i^t` of demand node `i` across all `T` periods. -/
def aggNodeDemand {T : ℕ} (d : Fin T → I → ℝ) (i : I) : ℝ :=
  ∑ t : Fin T, d t i

theorem aggNodeDemand_def {T : ℕ} (d : Fin T → I → ℝ) (i : I) :
    aggNodeDemand d i = ∑ t : Fin T, d t i := by
  rfl

@[simp, grind =]
theorem totalSPDemand_aggNodeDemand [Fintype I] {T : ℕ} (d : Fin T → I → ℝ) :
    totalSPDemand (aggNodeDemand d) = totalMPDemand d := by
  rw [totalSPDemand_def, totalMPDemand_def]
  simp only [aggNodeDemand]
  exact Finset.sum_comm

/-- Aggregate demand of node `i` is nonnegative when period demands at `i` are nonnegative. -/
theorem aggNodeDemand_nonneg {T : ℕ} {d : Fin T → I → ℝ} {i : I}
    (hd : ∀ t, 0 ≤ d t i) :
    0 ≤ aggNodeDemand d i :=
  Finset.sum_nonneg fun t _ ↦ hd t

/-- Average travel distance per unit of demand in the multi-period model `MP-CFL`. -/
noncomputable def mpAvgDist [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (d : Fin T → I → ℝ)
    (x : Fin T → I → J → K → ℝ) : ℝ :=
  (∑ t : Fin T, ∑ i : I, d t i * ∑ j : J, net.travelDist i j * ∑ k : K, x t i j k) /
    totalMPDemand d

theorem mpAvgDist_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (d : Fin T → I → ℝ)
    (x : Fin T → I → J → K → ℝ) :
    mpAvgDist net d x =
      (∑ t : Fin T, ∑ i : I, d t i * ∑ j : J, net.travelDist i j * ∑ k : K, x t i j k) /
        totalMPDemand d := by
  rfl

/-- Multi-period average travel distance is nonnegative under nonnegative travel distances,
demands, and assignment fractions. -/
theorem mpAvgDist_nonneg [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {net : ChargingNetwork I J K L} (hcost : IsNonnegCosts net)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {x : Fin T → I → J → K → ℝ} (hx : ∀ t i j k, 0 ≤ x t i j k) :
    0 ≤ mpAvgDist net d x := by
  rw [isNonnegCosts_iff] at hcost
  apply div_nonneg
  · exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hd t i) <| Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hcost.1 i j) <| Finset.sum_nonneg fun k _ ↦ hx t i j k
  · exact totalMPDemand_nonneg hd

/-- Objective function of the multi-period charging location model `MP-CFL` with trade-off
weight `lam`. -/
noncomputable def mpObjective [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (d : Fin T → I → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) : ℝ :=
  lam * mpAvgDist net d x + (1 - lam) * infraCost net z y

theorem mpObjective_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (d : Fin T → I → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) :
    mpObjective net d lam z y x =
      lam * mpAvgDist net d x + (1 - lam) * infraCost net z y := by
  rfl

/-- For `lam ∈ [0, 1]`, nonnegative costs and demands, and nonnegative assignments, the
multi-period objective is nonnegative. -/
theorem mpObjective_nonneg [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {net : ChargingNetwork I J K L} (hcost : IsNonnegCosts net)
    {d : Fin T → I → ℝ} (hd : ∀ t i, 0 ≤ d t i)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (z : J → ℕ) (y : J → K → ℕ)
    {x : Fin T → I → J → K → ℝ} (hx : ∀ t i j k, 0 ≤ x t i j k) :
    0 ≤ mpObjective net d lam z y x := by
  apply add_nonneg
  · exact mul_nonneg hlam0 (mpAvgDist_nonneg hcost hd hx)
  · exact mul_nonneg (sub_nonneg.mpr hlam1) (infraCost_nonneg hcost z y)

/-- Set of arrival periods `s : Fin T` whose charging session of duration `r` is active during
period `t`, i.e. `s ≤ t` and `t < s + r`. -/
def activeWindow {T : ℕ} (r : ℕ) (t : Fin T) : Finset (Fin T) :=
  Finset.univ.filter (fun s : Fin T ↦ s.val ≤ t.val ∧ t.val < s.val + r)

theorem activeWindow_def {T : ℕ} (r : ℕ) (t : Fin T) :
    activeWindow r t =
      Finset.univ.filter (fun s : Fin T ↦ s.val ≤ t.val ∧ t.val < s.val + r) := by
  rfl

@[simp, grind =]
theorem mem_activeWindow_iff {T : ℕ} (r : ℕ) (t s : Fin T) :
    s ∈ activeWindow r t ↔ s.val ≤ t.val ∧ t.val < s.val + r := by
  simp [activeWindow]

/-- In early horizon periods `t.val + 1 < r` (1-indexed `t < R_k`), the active charging window
consists of all periods up to `t`. -/
theorem activeWindow_of_lt {T : ℕ} {r : ℕ} {t : Fin T} (h : t.val + 1 < r) :
    activeWindow r t = Finset.univ.filter (fun s : Fin T ↦ s.val ≤ t.val) := by
  ext s
  simp only [mem_activeWindow_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- From period `r ≤ t.val + 1` onward (1-indexed `t ≥ R_k`), the active charging window consists
of periods `s` satisfying `t.val + 1 - r ≤ s.val ≤ t.val`. -/
theorem activeWindow_of_ge {T : ℕ} {r : ℕ} {t : Fin T} (h : r ≤ t.val + 1) :
    activeWindow r t =
      Finset.univ.filter (fun s : Fin T ↦ t.val + 1 - r ≤ s.val ∧ s.val ≤ t.val) := by
  ext s
  simp only [mem_activeWindow_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- At any period `t`, at most `r` arrival periods belong to `activeWindow r t`. -/
theorem card_activeWindow_le {T : ℕ} (r : ℕ) (t : Fin T) :
    (activeWindow r t).card ≤ r := by
  have hinj : Set.InjOn (fun s : Fin T ↦ t.val - s.val) (activeWindow r t) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, mem_activeWindow_iff] at hs₁ hs₂
    dsimp only at heq
    ext
    omega
  have hmaps : Set.MapsTo (fun s : Fin T ↦ t.val - s.val) (activeWindow r t) (Finset.range r) := by
    intro s hs
    rw [Finset.mem_coe, mem_activeWindow_iff] at hs
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only
    omega
  simpa using Finset.card_le_card_of_injOn (fun s : Fin T ↦ t.val - s.val) hmaps hinj

/-- Any charging session starting at period `s` is active in at most `r` periods of the horizon. -/
theorem card_filter_mem_activeWindow_le {T : ℕ} (r : ℕ) (s : Fin T) :
    (Finset.univ.filter (fun t : Fin T ↦ s ∈ activeWindow r t)).card ≤ r := by
  let S : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ s ∈ activeWindow r t)
  have hinj : Set.InjOn (fun t : Fin T ↦ t.val - s.val) S := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_activeWindow_iff] at ht₁ ht₂
    dsimp only at heq
    ext
    omega
  have hmaps : Set.MapsTo (fun t : Fin T ↦ t.val - s.val) S (Finset.range r) := by
    intro t ht
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_activeWindow_iff, Finset.mem_range] at ht ⊢
    omega
  simpa [S] using Finset.card_le_card_of_injOn (fun t : Fin T ↦ t.val - s.val) hmaps hinj

/-- Total number of vehicles actively occupying chargers of type `k` at station `j` during time
period `t`. -/
def activeChargerLoad [Fintype I] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (x : Fin T → I → J → K → ℝ)
    (t : Fin T) (j : J) (k : K) : ℝ :=
  ∑ i : I, ∑ s ∈ activeWindow (R k) t, d s i * x s i j k

theorem activeChargerLoad_def [Fintype I] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (x : Fin T → I → J → K → ℝ)
    (t : Fin T) (j : J) (k : K) :
    activeChargerLoad R d x t j k =
      ∑ i : I, ∑ s ∈ activeWindow (R k) t, d s i * x s i j k := by
  rfl

/-- Early-horizon expression for active charger load when `t.val + 1 < R k`. -/
theorem activeChargerLoad_of_lt [Fintype I] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (x : Fin T → I → J → K → ℝ)
    {t : Fin T} (j : J) {k : K} (h : t.val + 1 < R k) :
    activeChargerLoad R d x t j k =
      ∑ i : I, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val ≤ t.val),
        d s i * x s i j k := by
  simp [activeChargerLoad, activeWindow_of_lt h]

/-- Rolling-window expression for active charger load when `R k ≤ t.val + 1`. -/
theorem activeChargerLoad_of_ge [Fintype I] {T : ℕ}
    (R : K → ℕ) (d : Fin T → I → ℝ) (x : Fin T → I → J → K → ℝ)
    {t : Fin T} (j : J) {k : K} (h : R k ≤ t.val + 1) :
    activeChargerLoad R d x t j k =
      ∑ i : I, ∑ s ∈ Finset.univ.filter
        (fun s : Fin T ↦ t.val + 1 - R k ≤ s.val ∧ s.val ≤ t.val),
        d s i * x s i j k := by
  simp [activeChargerLoad, activeWindow_of_ge h]

/-- Feasibility predicate for the multi-period MILP `MP-CFL`, combining shared station deployment
constraints with unit-box period assignment fractions `x_{ijk}^t ∈ [0, 1]`, full period demand
satisfaction `∑_{j,k} x_{ijk}^t = 1`, variable upper bounds `x_{ijk}^t ≤ y_{jk}`, early-horizon
cumulative charger occupancy bounds (`t.val + 1 < R_k`), and rolling-window charger occupancy
bounds (`R_k ≤ t.val + 1`). -/
def IsMPFeasible [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (R : K → ℕ) (d : Fin T → I → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) : Prop :=
  IsDeploymentFeasible net z y ∧
    (∀ t i j k, 0 ≤ x t i j k ∧ x t i j k ≤ 1) ∧
    (∀ t i, ∑ j : J, ∑ k : K, x t i j k = 1) ∧
    (∀ t i j k, x t i j k ≤ (y j k : ℝ)) ∧
    (∀ (t : Fin T) j k, t.val + 1 < R k →
      ∑ i : I, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val ≤ t.val),
        d s i * x s i j k ≤ (y j k : ℝ)) ∧
    (∀ (t : Fin T) j k, R k ≤ t.val + 1 →
      ∑ i : I, ∑ s ∈ Finset.univ.filter
        (fun s : Fin T ↦ t.val + 1 - R k ≤ s.val ∧ s.val ≤ t.val),
        d s i * x s i j k ≤ (y j k : ℝ))

theorem isMPFeasible_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (R : K → ℕ) (d : Fin T → I → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) :
    IsMPFeasible net R d z y x =
      (IsDeploymentFeasible net z y ∧ (∀ t i j k, 0 ≤ x t i j k ∧ x t i j k ≤ 1) ∧
        (∀ t i, ∑ j : J, ∑ k : K, x t i j k = 1) ∧ (∀ t i j k, x t i j k ≤ (y j k : ℝ)) ∧
        (∀ (t : Fin T) j k, t.val + 1 < R k →
          ∑ i : I, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val ≤ t.val),
            d s i * x s i j k ≤ (y j k : ℝ)) ∧
        (∀ (t : Fin T) j k, R k ≤ t.val + 1 →
          ∑ i : I, ∑ s ∈ Finset.univ.filter
            (fun s : Fin T ↦ t.val + 1 - R k ≤ s.val ∧ s.val ≤ t.val),
            d s i * x s i j k ≤ (y j k : ℝ))) := by rfl

@[simp, grind =]
theorem isMPFeasible_iff [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (R : K → ℕ) (d : Fin T → I → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) :
    IsMPFeasible net R d z y x ↔
      IsDeploymentFeasible net z y ∧ (∀ t i j k, 0 ≤ x t i j k ∧ x t i j k ≤ 1) ∧
        (∀ t i, ∑ j : J, ∑ k : K, x t i j k = 1) ∧ (∀ t i j k, x t i j k ≤ (y j k : ℝ)) ∧
        (∀ (t : Fin T) j k, t.val + 1 < R k →
          ∑ i : I, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val ≤ t.val),
            d s i * x s i j k ≤ (y j k : ℝ)) ∧
        (∀ (t : Fin T) j k, R k ≤ t.val + 1 →
          ∑ i : I, ∑ s ∈ Finset.univ.filter
            (fun s : Fin T ↦ t.val + 1 - R k ≤ s.val ∧ s.val ≤ t.val),
            d s i * x s i j k ≤ (y j k : ℝ)) := by rfl

/-- Every feasible `MP-CFL` solution bounds unified `activeChargerLoad` by `y_{jk}` in every
period `t`. -/
theorem IsMPFeasible.activeChargerLoad_le
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    {net : ChargingNetwork I J K L} {R : K → ℕ} {d : Fin T → I → ℝ}
    {z : J → ℕ} {y : J → K → ℕ} {x : Fin T → I → J → K → ℝ}
    (h : IsMPFeasible net R d z y x) (t : Fin T) (j : J) (k : K) :
    activeChargerLoad R d x t j k ≤ (y j k : ℝ) := by
  rcases lt_or_ge (t.val + 1) (R k) with hlt | hge
  · rw [activeChargerLoad_of_lt R d x j hlt]
    exact h.2.2.2.2.1 t j k hlt
  · rw [activeChargerLoad_of_ge R d x j hge]
    exact h.2.2.2.2.2 t j k hge

/-- Equivalence between the split early/rolling-window constraints of `IsMPFeasible` and the
unified `activeChargerLoad` bound across all periods. -/
theorem isMPFeasible_iff_activeChargerLoad
    [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (R : K → ℕ) (d : Fin T → I → ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) :
    IsMPFeasible net R d z y x ↔
      IsDeploymentFeasible net z y ∧
        (∀ t i j k, 0 ≤ x t i j k ∧ x t i j k ≤ 1) ∧
        (∀ t i, ∑ j : J, ∑ k : K, x t i j k = 1) ∧
        (∀ t i j k, x t i j k ≤ (y j k : ℝ)) ∧
        (∀ t j k, activeChargerLoad R d x t j k ≤ (y j k : ℝ)) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.activeChargerLoad_le⟩
  · rintro ⟨hdep, hbox, hsum, hvub, hact⟩
    refine ⟨hdep, hbox, hsum, hvub, fun t j k hlt ↦ ?_, fun t j k hge ↦ ?_⟩
    · rw [← activeChargerLoad_of_lt R d x j hlt]
      exact hact t j k
    · rw [← activeChargerLoad_of_ge R d x j hge]
      exact hact t j k

/-- Global optimality predicate for the multi-period MILP `MP-CFL`. -/
def IsMPOptimal [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (R : K → ℕ) (d : Fin T → I → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) : Prop :=
  IsMPFeasible net R d z y x ∧
    ∀ z' y' x', IsMPFeasible net R d z' y' x' →
      mpObjective net d lam z y x ≤ mpObjective net d lam z' y' x'

theorem isMPOptimal_def [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (R : K → ℕ) (d : Fin T → I → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) :
    IsMPOptimal net R d lam z y x =
      (IsMPFeasible net R d z y x ∧
        ∀ z' y' x', IsMPFeasible net R d z' y' x' →
          mpObjective net d lam z y x ≤ mpObjective net d lam z' y' x') := by
  rfl

@[simp, grind =]
theorem isMPOptimal_iff [Fintype I] [Fintype J] [Fintype K] {T : ℕ}
    (net : ChargingNetwork I J K L) (R : K → ℕ) (d : Fin T → I → ℝ) (lam : ℝ)
    (z : J → ℕ) (y : J → K → ℕ) (x : Fin T → I → J → K → ℝ) :
    IsMPOptimal net R d lam z y x ↔
      IsMPFeasible net R d z y x ∧
        ∀ z' y' x', IsMPFeasible net R d z' y' x' →
          mpObjective net d lam z y x ≤ mpObjective net d lam z' y' x' := by
  rfl

end Papers.arxiv_2301_05077
