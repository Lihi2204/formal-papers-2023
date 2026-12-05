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

public import Papers.arxiv_2301_05077.GreedyService
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst-Case Tightness Construction and Main `1 - 1 / T` Error Bound

This module formalizes the single-period spike-demand tightness analysis and the complete
`1 - 1 / T` worst-case error-bound theorem for the single-period charging station location model
(`SP-CFL`) implemented against time-dependent demand over `T` planning periods.

## Main declarations

- `Papers.arxiv_2301_05077.worstCaseNetwork`,
  `Papers.arxiv_2301_05077.singlePeriodSpikeDemand`,
  `Papers.arxiv_2301_05077.unitSpikeDemand`: Spike-demand network and multi-period demand
  concentrating total demand `m * T` (and unit specialization `T`) in a single peak period `tHat`.
- `Papers.arxiv_2301_05077.isMPFeasible_worstCaseNetwork`,
  `Papers.arxiv_2301_05077.isSPOptimal_worstCaseNetwork_iff`,
  `Papers.arxiv_2301_05077.worstCase_tight_greedy`,
  `Papers.arxiv_2301_05077.worstCase_tight_all_partialAllocations`,
  `Papers.arxiv_2301_05077.worstCase_unitSpike_tight_greedy`: Exact characterization of all
  `SP-CFL` optima and sharpness of `1 - 1 / T` across both sequential greedy execution and
  arbitrary partial reallocations.
- `Papers.arxiv_2301_05077.spAvgDist_mem_Icc`,
  `Papers.arxiv_2301_05077.sum_capacity_eq_of_negligible_travelDist`,
  `Papers.arxiv_2301_05077.sum_chargers_eq_of_negligible_travelDist`,
  `Papers.arxiv_2301_05077.sum_openStations_eq_one_of_negligible_travelDist`,
  `Papers.arxiv_2301_05077.worstCase_tight_of_negligible_travelDist`,
  `Papers.arxiv_2301_05077.exists_negligible_travelDist_multiStation_tight`: Multi-node,
  multi-station tightness under negligible travel-distance spread relative to charger installation
  and station opening costs, proving exact aggregate capacity saturation, minimum charger and
  station counts, the `1 - 1 / T` unserved-demand formula under single-period spike demand, and
  joint satisfiability on a concrete `2`-node, `2`-station, `T = 2` network.
- `Papers.arxiv_2301_05077.worst_case_unserved_fraction_bound_and_tight`: Main worst-case
  theorem establishing both the universal `1 - 1 / T` unserved-demand upper bound and its exact
  tightness for every positive horizon `0 < T`.

## Source correspondence

- Worst-case theorem, negligible-travel-distance capacity saturation, and spike-demand proof:
  `\label{sec:WCAnalysis}` and `\label{prp:errorbound}` (Section 4, lines 494–543) of
  `arXiv:2301.05077v1`.
- Unit-multiplier spike-demand illustration (`totalMPDemand = T`, single charger):
  `\label{fig:WC_bound}` (Section 4, lines 544–558).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05077

/-- Single-node, single-station, single-charger-type, single-zone charging network with uniform
charger capacity `uCap`, travel distance `c`, station opening cost `F`, charger cost `f`, and
full zone share requirement `1`. -/
def worstCaseNetwork (uCap : ℕ) (c F f : ℝ) :
    ChargingNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  travelDist := fun _ _ ↦ c
  openCost := fun _ ↦ F
  installCost := fun _ _ ↦ f
  maxTypeChargers := fun _ _ ↦ uCap
  maxTotalChargers := fun _ ↦ uCap
  stationZone := fun _ ↦ 0
  demandZone := fun _ ↦ 0
  minZoneShare := fun _ _ ↦ 1

theorem worstCaseNetwork_def (uCap : ℕ) (c F f : ℝ) :
    worstCaseNetwork uCap c F f =
      { travelDist := fun _ _ ↦ c
        openCost := fun _ ↦ F
        installCost := fun _ _ ↦ f
        maxTypeChargers := fun _ _ ↦ uCap
        maxTotalChargers := fun _ ↦ uCap
        stationZone := fun _ ↦ 0
        demandZone := fun _ ↦ 0
        minZoneShare := fun _ _ ↦ 1 } := by
  rfl

@[simp]
theorem worstCaseNetwork_travelDist (uCap : ℕ) (c F f : ℝ) (i j : Fin 1) :
    (worstCaseNetwork uCap c F f).travelDist i j = c := by rfl

@[simp]
theorem worstCaseNetwork_openCost (uCap : ℕ) (c F f : ℝ) (j : Fin 1) :
    (worstCaseNetwork uCap c F f).openCost j = F := by rfl

@[simp]
theorem worstCaseNetwork_installCost (uCap : ℕ) (c F f : ℝ) (j k : Fin 1) :
    (worstCaseNetwork uCap c F f).installCost j k = f := by rfl

@[simp]
theorem worstCaseNetwork_maxTypeChargers (uCap : ℕ) (c F f : ℝ) (j k : Fin 1) :
    (worstCaseNetwork uCap c F f).maxTypeChargers j k = uCap := by rfl

@[simp]
theorem worstCaseNetwork_maxTotalChargers (uCap : ℕ) (c F f : ℝ) (j : Fin 1) :
    (worstCaseNetwork uCap c F f).maxTotalChargers j = uCap := by rfl

@[simp]
theorem worstCaseNetwork_stationZone (uCap : ℕ) (c F f : ℝ) (j : Fin 1) :
    (worstCaseNetwork uCap c F f).stationZone j = 0 := by rfl

@[simp]
theorem worstCaseNetwork_minZoneShare (uCap : ℕ) (c F f : ℝ) (ℓ k : Fin 1) :
    (worstCaseNetwork uCap c F f).minZoneShare ℓ k = 1 := by rfl

@[simp]
theorem worstCaseNetwork_zoneStations (uCap : ℕ) (c F f : ℝ) (ℓ : Fin 1) :
    (worstCaseNetwork uCap c F f).zoneStations ℓ = Finset.univ := by
  ext j
  simp [ChargingNetwork.mem_zoneStations_iff, Fin.eq_zero ℓ, Fin.eq_zero j]

/-- Cost nonnegativity on `worstCaseNetwork` when `0 ≤ c`, `0 ≤ F`, and `0 ≤ f`. -/
theorem isNonnegCosts_worstCaseNetwork {uCap : ℕ} {c F f : ℝ}
    (hc : 0 ≤ c) (hF : 0 ≤ F) (hf : 0 ≤ f) :
    IsNonnegCosts (worstCaseNetwork uCap c F f) := by
  rw [isNonnegCosts_iff]
  exact ⟨fun _ _ ↦ hc, fun _ ↦ hF, fun _ _ ↦ hf⟩

/-- Extreme multi-period demand concentrating total demand `m * T` into a single peak period
`tHat : Fin T`, with zero demand in all other periods. -/
def singlePeriodSpikeDemand (T : ℕ) (tHat : Fin T) (m : ℕ) : Fin T → Fin 1 → ℝ :=
  fun t _ ↦ if t = tHat then (m : ℝ) * (T : ℝ) else 0

theorem singlePeriodSpikeDemand_def (T : ℕ) (tHat : Fin T) (m : ℕ) :
    singlePeriodSpikeDemand T tHat m =
      fun t _ ↦ if t = tHat then (m : ℝ) * (T : ℝ) else 0 := by rfl

@[simp, grind =]
theorem singlePeriodSpikeDemand_apply (T : ℕ) (tHat : Fin T) (m : ℕ) (t : Fin T) (i : Fin 1) :
    singlePeriodSpikeDemand T tHat m t i = if t = tHat then (m : ℝ) * (T : ℝ) else 0 := by rfl

/-- Unit-multiplier specialization (`m = 1`) of `singlePeriodSpikeDemand`, having total horizon
demand equal to `T`. -/
def unitSpikeDemand (T : ℕ) (tHat : Fin T) : Fin T → Fin 1 → ℝ :=
  singlePeriodSpikeDemand T tHat 1

theorem unitSpikeDemand_def (T : ℕ) (tHat : Fin T) :
    unitSpikeDemand T tHat = singlePeriodSpikeDemand T tHat 1 := by rfl

@[simp, grind =]
theorem unitSpikeDemand_apply (T : ℕ) (tHat : Fin T) (t : Fin T) (i : Fin 1) :
    unitSpikeDemand T tHat t i = if t = tHat then (T : ℝ) else 0 := by
  simp [unitSpikeDemand_def]

/-- Every entry of `singlePeriodSpikeDemand` is nonnegative. -/
theorem singlePeriodSpikeDemand_nonneg (T : ℕ) (tHat : Fin T) (m : ℕ) (t : Fin T) (i : Fin 1) :
    0 ≤ singlePeriodSpikeDemand T tHat m t i := by
  rw [singlePeriodSpikeDemand_apply]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Total multi-period demand of `singlePeriodSpikeDemand T tHat m` equals `m * T`. -/
@[simp]
theorem totalMPDemand_singlePeriodSpikeDemand (T : ℕ) (tHat : Fin T) (m : ℕ) :
    totalMPDemand (singlePeriodSpikeDemand T tHat m) = (m : ℝ) * (T : ℝ) := by
  rw [totalMPDemand_def]; simp [Finset.sum_ite_eq']

/-- Aggregate node demand of `singlePeriodSpikeDemand T tHat m` at node `0` equals `m * T`. -/
@[simp]
theorem aggNodeDemand_singlePeriodSpikeDemand (T : ℕ) (tHat : Fin T) (m : ℕ) (i : Fin 1) :
    aggNodeDemand (singlePeriodSpikeDemand T tHat m) i = (m : ℝ) * (T : ℝ) := by
  rw [aggNodeDemand_def]; simp [Finset.sum_ite_eq']

/-- Total multi-period demand of `unitSpikeDemand T tHat` equals `T`. -/
@[simp]
theorem totalMPDemand_unitSpikeDemand (T : ℕ) (tHat : Fin T) :
    totalMPDemand (unitSpikeDemand T tHat) = (T : ℝ) := by
  rw [unitSpikeDemand_def, totalMPDemand_singlePeriodSpikeDemand, Nat.cast_one, one_mul]

/-- The multi-period model `MP-CFL` is feasible on `worstCaseNetwork (m * T) c F f` for
`singlePeriodSpikeDemand T tHat m` and `R = fun _ ↦ 1` by installing `m * T` chargers. -/
theorem isMPFeasible_worstCaseNetwork {T : ℕ} (tHat : Fin T) {m : ℕ} (hm : 0 < m)
    (c F f : ℝ) :
    IsMPFeasible (worstCaseNetwork (m * T) c F f) (fun _ ↦ 1)
      (singlePeriodSpikeDemand T tHat m)
      (fun _ ↦ 1) (fun _ _ ↦ m * T) (fun _ _ _ _ ↦ 1) := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) tHat.isLt
  have hmT : 1 ≤ m * T := Nat.mul_pos hm hT
  rw [isMPFeasible_iff_activeChargerLoad]
  refine ⟨?_, fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ by simp, ?_, ?_⟩
  · rw [isDeploymentFeasible_iff]
    refine ⟨fun _ ↦ Or.inr rfl, fun _ _ ↦ by simp, fun _ ↦ by simp, fun ℓ k ↦ ?_⟩
    fin_cases ℓ; fin_cases k
    simp
  · intro t i j k
    have hcast : (1 : ℝ) ≤ (m * T : ℝ) := by exact_mod_cast hmT
    simpa using hcast
  · intro t j k
    have hw1 : activeWindow 1 t = {t} := by
      ext s
      rw [mem_activeWindow_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hle, hlt⟩ ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩
    rw [activeChargerLoad_def, hw1]
    simp only [Finset.sum_singleton, Finset.univ_unique, Fin.default_eq_zero, mul_one,
      singlePeriodSpikeDemand_apply]
    split_ifs
    · simp [Nat.cast_mul]
    · exact Nat.cast_nonneg _

private lemma isSPFeasible_worstCaseNetwork_iff {T : ℕ} (tHat : Fin T) {m : ℕ} (hm : 0 < m)
    (c F f : ℝ) (z : Fin 1 → ℕ) (y : Fin 1 → Fin 1 → ℕ) (x : Fin 1 → Fin 1 → Fin 1 → ℝ) :
    IsSPFeasible (worstCaseNetwork (m * T) c F f)
        (aggNodeDemand (singlePeriodSpikeDemand T tHat m))
        (spThroughput T (fun _ ↦ 1)) z y x ↔
      z 0 = 1 ∧ m ≤ y 0 0 ∧ y 0 0 ≤ m * T ∧ x 0 0 0 = 1 := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) tHat.isLt
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [isSPFeasible_iff, isDeploymentFeasible_iff]
  constructor
  · rintro ⟨⟨hz, hytype, _, _⟩, _, hsum, hcap, hvub⟩
    have hx0 : x 0 0 0 = 1 := by simpa using hsum 0
    have hz0 : z 0 = 1 := by
      rcases hz 0 with h0 | h1
      · have hle := hytype 0 0
        simp only [worstCaseNetwork_maxTypeChargers, h0, mul_zero, Nat.le_zero] at hle
        have hv : (1 : ℝ) ≤ (y 0 0 : ℝ) := by simpa [hx0] using hvub 0 0 0
        rw [hle, Nat.cast_zero] at hv
        exact absurd hv (by norm_num)
      · exact h1
    have hy_le : y 0 0 ≤ m * T := by
      have hle := hytype 0 0
      simpa [hz0] using hle
    have hy_ge_m : m ≤ y 0 0 := by
      have hc := hcap 0 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        aggNodeDemand_singlePeriodSpikeDemand, hx0, mul_one, spThroughput_def, Nat.cast_one,
        div_one] at hc
      have hcast : (m : ℝ) ≤ (y 0 0 : ℝ) := (mul_le_mul_iff_right₀ hT_pos).mp (by linarith)
      exact_mod_cast hcast
    exact ⟨hz0, hy_ge_m, hy_le, hx0⟩
  · rintro ⟨hz0, hy_ge_m, hy_le, hx0⟩
    have hzx : ∀ j : Fin 1, z j = 1 := fun j ↦ by rw [Fin.eq_zero j]; exact hz0
    have hxx : ∀ i j k : Fin 1, x i j k = 1 := fun i j k ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k]; exact hx0
    have hy_ge1 : (1 : ℝ) ≤ (y 0 0 : ℝ) := by
      have hm1 : 1 ≤ y 0 0 := le_trans hm hy_ge_m
      exact_mod_cast hm1
    refine ⟨⟨fun j ↦ Or.inr (hzx j), fun j k ↦ ?_, fun j ↦ ?_, fun ℓ k ↦ ?_⟩,
      fun i j k ↦ ?_, fun i ↦ ?_, fun j k ↦ ?_, fun i j k ↦ ?_⟩
    · rw [Fin.eq_zero j, Fin.eq_zero k]; simpa [hz0] using hy_le
    · rw [Fin.eq_zero j]; simpa [hz0] using hy_le
    · rw [Fin.eq_zero ℓ, Fin.eq_zero k]; simp
    · simp [hxx i j k]
    · simp [hxx i 0 0]
    · rw [Fin.eq_zero j, Fin.eq_zero k]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        aggNodeDemand_singlePeriodSpikeDemand, spThroughput_def, Nat.cast_one, div_one]
      rw [hxx 0 0 0, mul_one, mul_comm (T : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hy_ge_m) (le_of_lt hT_pos)
    · rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k]
      simpa [hx0] using hy_ge1

private lemma spObjective_worstCaseNetwork_eq {T : ℕ} (tHat : Fin T) {m : ℕ} (hm : 0 < m)
    (c F f lam : ℝ) (z : Fin 1 → ℕ) (y : Fin 1 → Fin 1 → ℕ) (x : Fin 1 → Fin 1 → Fin 1 → ℝ)
    (hz0 : z 0 = 1) (hx0 : x 0 0 0 = 1) :
    spObjective (worstCaseNetwork (m * T) c F f)
        (aggNodeDemand (singlePeriodSpikeDemand T tHat m)) lam z y x =
      lam * c + (1 - lam) * (F + f * (y 0 0 : ℝ)) := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) tHat.isLt
  have hmt_ne : (m : ℝ) * (T : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hT.ne')
  have havg :
      spAvgDist (worstCaseNetwork (m * T) c F f)
          (aggNodeDemand (singlePeriodSpikeDemand T tHat m)) x = c := by
    rw [spAvgDist_def, totalSPDemand_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      aggNodeDemand_singlePeriodSpikeDemand, worstCaseNetwork_travelDist, hx0, mul_one]
    field_simp
  have hinf : infraCost (worstCaseNetwork (m * T) c F f) z y = F + f * (y 0 0 : ℝ) := by
    rw [infraCost_def]
    simp [hz0]
  rw [spObjective_def, havg, hinf]

/-- Exact characterization of all `SP-CFL` optimal solutions on the worst-case spike-demand
instance: `(z, y, x)` is `IsSPOptimal` if and only if it opens the station (`z 0 = 1`), installs
the minimum `m` chargers (`y 0 0 = m`), and assigns all demand to it (`x 0 0 0 = 1`). -/
theorem isSPOptimal_worstCaseNetwork_iff {T : ℕ} (tHat : Fin T) {m : ℕ} (hm : 0 < m)
    (c F f lam : ℝ) (hf : 0 < f) (hlam : lam < 1)
    (z : Fin 1 → ℕ) (y : Fin 1 → Fin 1 → ℕ) (x : Fin 1 → Fin 1 → Fin 1 → ℝ) :
    IsSPOptimal (worstCaseNetwork (m * T) c F f)
        (aggNodeDemand (singlePeriodSpikeDemand T tHat m))
        (spThroughput T (fun _ ↦ 1)) lam z y x ↔
      z 0 = 1 ∧ y 0 0 = m ∧ x 0 0 0 = 1 := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) tHat.isLt
  have hm_le_mT : m ≤ m * T := Nat.le_mul_of_pos_right m hT
  have hfeas_opt :
      IsSPFeasible (worstCaseNetwork (m * T) c F f)
        (aggNodeDemand (singlePeriodSpikeDemand T tHat m))
        (spThroughput T (fun _ ↦ 1)) (fun _ ↦ 1) (fun _ _ ↦ m) (fun _ _ _ ↦ 1) :=
    (isSPFeasible_worstCaseNetwork_iff tHat hm c F f _ _ _).mpr ⟨rfl, le_rfl, hm_le_mT, rfl⟩
  rw [isSPOptimal_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    rcases (isSPFeasible_worstCaseNetwork_iff tHat hm c F f z y x).mp hfeas with
      ⟨hz0, hy_ge_m, _, hx0⟩
    have hle := hmin (fun _ ↦ 1) (fun _ _ ↦ m) (fun _ _ _ ↦ 1) hfeas_opt
    rw [spObjective_worstCaseNetwork_eq tHat hm c F f lam z y x hz0 hx0,
      spObjective_worstCaseNetwork_eq tHat hm c F f lam _ _ _ rfl rfl] at hle
    have hcoeff : 0 < (1 - lam) * f := mul_pos (sub_pos.mpr hlam) hf
    have hmul : (1 - lam) * f * (y 0 0 : ℝ) ≤ (1 - lam) * f * (m : ℝ) := by linarith
    have hy_le_m : (y 0 0 : ℝ) ≤ (m : ℝ) := le_of_mul_le_mul_left hmul hcoeff
    have hy_le_m_nat : y 0 0 ≤ m := by exact_mod_cast hy_le_m
    exact ⟨hz0, le_antisymm hy_le_m_nat hy_ge_m, hx0⟩
  · rintro ⟨hz0, hy0, hx0⟩
    refine ⟨(isSPFeasible_worstCaseNetwork_iff tHat hm c F f z y x).mpr
      ⟨hz0, le_of_eq hy0.symm, hy0 ▸ hm_le_mT, hx0⟩, fun z' y' x' hfeas' ↦ ?_⟩
    rcases (isSPFeasible_worstCaseNetwork_iff tHat hm c F f z' y' x').mp hfeas' with
      ⟨hz0', hy_ge_m', _, hx0'⟩
    rw [spObjective_worstCaseNetwork_eq tHat hm c F f lam z y x hz0 hx0,
      spObjective_worstCaseNetwork_eq tHat hm c F f lam z' y' x' hz0' hx0']
    have hcast : (m : ℝ) ≤ (y' 0 0 : ℝ) := by exact_mod_cast hy_ge_m'
    have hcoeff : 0 ≤ (1 - lam) * f := mul_nonneg (sub_nonneg.mpr (le_of_lt hlam)) (le_of_lt hf)
    have hmul : (1 - lam) * f * (m : ℝ) ≤ (1 - lam) * f * (y' 0 0 : ℝ) :=
      mul_le_mul_of_nonneg_left hcast hcoeff
    calc
      lam * c + (1 - lam) * (F + f * (y 0 0 : ℝ))
          = lam * c + (1 - lam) * F + (1 - lam) * f * (m : ℝ) := by rw [hy0]; ring
      _ ≤ lam * c + (1 - lam) * F + (1 - lam) * f * (y' 0 0 : ℝ) := by linarith
      _ = lam * c + (1 - lam) * (F + f * (y' 0 0 : ℝ)) := by ring

/-- Exact tightness under sequential greedy charger occupancy: for every `SP-CFL`-optimal
solution `(z, y, x)` on the spike-demand instance, sequential greedy execution leaves `m * (T - 1)`
demand unserved, giving unserved fraction `1 - 1 / T`. -/
theorem worstCase_tight_greedy {T : ℕ} (tHat : Fin T) {m : ℕ} (hm : 0 < m)
    {c F f lam : ℝ} (hf : 0 < f) (hlam : lam < 1)
    {z : Fin 1 → ℕ} {y : Fin 1 → Fin 1 → ℕ} {x : Fin 1 → Fin 1 → Fin 1 → ℝ}
    (hopt : IsSPOptimal (worstCaseNetwork (m * T) c F f)
      (aggNodeDemand (singlePeriodSpikeDemand T tHat m))
      (spThroughput T (fun _ ↦ 1)) lam z y x) :
    spGreedyUnserved (fun _ ↦ 1) (singlePeriodSpikeDemand T tHat m) y x =
        (m : ℝ) * ((T : ℝ) - 1) ∧
      spGreedyUnservedFraction (fun _ ↦ 1) (singlePeriodSpikeDemand T tHat m) y x =
        1 - 1 / (T : ℝ) := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) tHat.isLt
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rcases (isSPOptimal_worstCaseNetwork_iff tHat hm c F f lam hf hlam z y x).mp hopt with
    ⟨_, hy0, hx0⟩
  have harr_eq : ∀ t, spAssignedArrival (singlePeriodSpikeDemand T tHat m) x 0 0 t =
      if t = tHat then (m : ℝ) * (T : ℝ) else 0 := by
    intro t
    simp [spAssignedArrival_def, singlePeriodSpikeDemand_apply, hx0]
  have hgreedy_t : ∀ t,
      greedyPoolServed 1 (y 0 0 : ℝ)
          (spAssignedArrival (singlePeriodSpikeDemand T tHat m) x 0 0) t =
        if t = tHat then (m : ℝ) else 0 := by
    intro t
    rw [greedyPoolServed_one_eq_min (Nat.cast_nonneg _), harr_eq t, hy0]
    split_ifs
    · have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hm_le : (m : ℝ) ≤ (m : ℝ) * (T : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hT1
      exact min_eq_right hm_le
    · exact min_eq_left (Nat.cast_nonneg _)
  have hserved : spGreedyServed (fun _ ↦ 1) (singlePeriodSpikeDemand T tHat m) y x = (m : ℝ) := by
    rw [spGreedyServed_def]
    simp [hgreedy_t]
  have hunserved :
      spGreedyUnserved (fun _ ↦ 1) (singlePeriodSpikeDemand T tHat m) y x =
        (m : ℝ) * ((T : ℝ) - 1) := by
    rw [spGreedyUnserved_def, totalMPDemand_singlePeriodSpikeDemand, hserved]
    ring
  refine ⟨hunserved, ?_⟩
  rw [spGreedyUnservedFraction_def, hunserved, totalMPDemand_singlePeriodSpikeDemand]
  field_simp

/-- Universal tightness across all partial multi-period allocations: for every `SP-CFL`-optimal
solution `(z, y, x)` on the spike-demand instance and every partial allocation `xPart` respecting
the installed chargers `y`, at least fraction `1 - 1 / T` of total demand remains unserved. -/
theorem worstCase_tight_all_partialAllocations {T : ℕ} (tHat : Fin T) {m : ℕ} (hm : 0 < m)
    {c F f lam : ℝ} (hf : 0 < f) (hlam : lam < 1)
    {z : Fin 1 → ℕ} {y : Fin 1 → Fin 1 → ℕ} {x : Fin 1 → Fin 1 → Fin 1 → ℝ}
    (hopt : IsSPOptimal (worstCaseNetwork (m * T) c F f)
      (aggNodeDemand (singlePeriodSpikeDemand T tHat m))
      (spThroughput T (fun _ ↦ 1)) lam z y x)
    {xPart : Fin T → Fin 1 → Fin 1 → Fin 1 → ℝ}
    (hpart : IsMPPartialAllocation (fun _ ↦ 1) (singlePeriodSpikeDemand T tHat m) y xPart) :
    1 - 1 / (T : ℝ) ≤ unservedMPFraction (singlePeriodSpikeDemand T tHat m) xPart := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) tHat.isLt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have htot_pos : 0 < totalMPDemand (singlePeriodSpikeDemand T tHat m) := by
    rw [totalMPDemand_singlePeriodSpikeDemand]
    exact mul_pos hm_pos hT_pos
  rcases (isSPOptimal_worstCaseNetwork_iff tHat hm c F f lam hf hlam z y x).mp hopt with
    ⟨_, hy0, _⟩
  have hact_tHat :
      activeChargerLoad (fun _ ↦ 1) (singlePeriodSpikeDemand T tHat m) xPart tHat 0 0 =
        ((m : ℝ) * (T : ℝ)) * xPart tHat 0 0 0 := by
    have hw1 : activeWindow 1 tHat = {tHat} := by
      ext s
      rw [mem_activeWindow_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hle, hlt⟩ ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩
    rw [activeChargerLoad_def, hw1]
    simp
  have hserv_eq :
      servedMPDemand (singlePeriodSpikeDemand T tHat m) xPart =
        ((m : ℝ) * (T : ℝ)) * xPart tHat 0 0 0 := by
    rw [servedMPDemand_def]
    simp [singlePeriodSpikeDemand_apply]
  have hserv_le : servedMPDemand (singlePeriodSpikeDemand T tHat m) xPart ≤ (m : ℝ) := by
    calc
      servedMPDemand (singlePeriodSpikeDemand T tHat m) xPart
          = activeChargerLoad (fun _ ↦ 1) (singlePeriodSpikeDemand T tHat m) xPart tHat 0 0 :=
            hserv_eq.trans hact_tHat.symm
      _ ≤ (y 0 0 : ℝ) := ((isMPPartialAllocation_iff _ _ _ _).mp hpart).2.2 tHat 0 0
      _ = (m : ℝ) := by rw [hy0]
  rw [unservedMPFraction_eq_one_sub (ne_of_gt htot_pos)]
  have hfrac_le :
      servedMPDemand (singlePeriodSpikeDemand T tHat m) xPart /
          totalMPDemand (singlePeriodSpikeDemand T tHat m) ≤ 1 / (T : ℝ) := by
    rw [totalMPDemand_singlePeriodSpikeDemand]
    calc
      servedMPDemand (singlePeriodSpikeDemand T tHat m) xPart / ((m : ℝ) * (T : ℝ))
          ≤ (m : ℝ) / ((m : ℝ) * (T : ℝ)) :=
            div_le_div_of_nonneg_right hserv_le (le_of_lt (mul_pos hm_pos hT_pos))
      _ = 1 / (T : ℝ) := by
            have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
            have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
            field_simp
  linarith

/-- Unit-multiplier (`m = 1`) tight instance specialization: total demand equals `T`, a single
charger is installed (`y 0 0 = 1`), and sequential greedy execution leaves `T - 1` unserved
demand (fraction `1 - 1 / T`). -/
theorem worstCase_unitSpike_tight_greedy {T : ℕ} (tHat : Fin T)
    {c F f lam : ℝ} (hf : 0 < f) (hlam : lam < 1)
    {z : Fin 1 → ℕ} {y : Fin 1 → Fin 1 → ℕ} {x : Fin 1 → Fin 1 → Fin 1 → ℝ}
    (hopt : IsSPOptimal (worstCaseNetwork T c F f)
      (aggNodeDemand (unitSpikeDemand T tHat))
      (spThroughput T (fun _ ↦ 1)) lam z y x) :
    z 0 = 1 ∧ y 0 0 = 1 ∧ x 0 0 0 = 1 ∧
      spGreedyUnserved (fun _ ↦ 1) (unitSpikeDemand T tHat) y x = (T : ℝ) - 1 ∧
      spGreedyUnservedFraction (fun _ ↦ 1) (unitSpikeDemand T tHat) y x = 1 - 1 / (T : ℝ) := by
  have hopt' :
      IsSPOptimal (worstCaseNetwork (1 * T) c F f)
        (aggNodeDemand (singlePeriodSpikeDemand T tHat 1))
        (spThroughput T (fun _ ↦ 1)) lam z y x := by
    simpa [unitSpikeDemand_def, one_mul] using hopt
  have hsol := (isSPOptimal_worstCaseNetwork_iff tHat zero_lt_one c F f lam hf hlam z y x).mp
    hopt'
  have htight := worstCase_tight_greedy tHat zero_lt_one hf hlam hopt'
  refine ⟨hsol.1, hsol.2.1, hsol.2.2, ?_, ?_⟩
  · simpa [unitSpikeDemand_def] using htight.1
  · simpa [unitSpikeDemand_def] using htight.2

/-! ### Multi-Node, Multi-Station Negligible Travel-Distance Tightness -/

section NegligibleTravelDist

variable {I J K L : Type*}

/-- For every feasible single-period solution with nonnegative node demands and positive total
demand, the demand-weighted average travel distance lies in `[cMin, cMax]` whenever all
node-station travel distances lie in `[cMin, cMax]`. -/
theorem spAvgDist_mem_Icc [Fintype I] [Fintype J] [Fintype K]
    {net : ChargingNetwork I J K L} {cMin cMax : ℝ}
    (hc : ∀ i j, cMin ≤ net.travelDist i j ∧ net.travelDist i j ≤ cMax)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hd_pos : 0 < totalSPDemand d) {p : K → ℝ}
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ} (hfeas : IsSPFeasible net d p z y x) :
    cMin ≤ spAvgDist net d x ∧ spAvgDist net d x ≤ cMax := by
  rcases (isSPFeasible_iff net d p z y x).mp hfeas with ⟨_, hbox, hsum, _, _⟩
  have hw : ∀ i j, 0 ≤ ∑ k : K, x i j k := fun i j ↦ Finset.sum_nonneg fun k _ ↦ (hbox i j k).1
  have hlow : ∀ i : I, cMin ≤ ∑ j : J, net.travelDist i j * ∑ k : K, x i j k := fun i ↦ by
    rw [show cMin = ∑ j : J, cMin * ∑ k : K, x i j k by rw [← Finset.mul_sum, hsum i, mul_one]]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc i j).1 (hw i j)
  have hhigh : ∀ i : I, ∑ j : J, net.travelDist i j * ∑ k : K, x i j k ≤ cMax := fun i ↦ by
    rw [show cMax = ∑ j : J, cMax * ∑ k : K, x i j k by rw [← Finset.mul_sum, hsum i, mul_one]]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc i j).2 (hw i j)
  rw [spAvgDist_def, le_div_iff₀ hd_pos, div_le_iff₀ hd_pos, totalSPDemand_def]
  constructor
  · rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlow i) (hd i)
  · rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hhigh i) (hd i)

private lemma min_counts_and_cost_gap_of_isSPOptimal [Fintype I] [Fintype J] [Unique K]
    {net : ChargingNetwork I J K L} {cMin cMax F f lam : ℝ}
    (hc : ∀ i j, cMin ≤ net.travelDist i j ∧ net.travelDist i j ≤ cMax)
    (hF_eq : ∀ j, net.openCost j = F) (hf_eq : ∀ j, net.installCost j default = f)
    (hlam0 : 0 ≤ lam) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {p : K → ℝ} (hp : 0 < p default)
    {m : ℕ} (hm : 0 < m) (hmult : totalSPDemand d = p default * (m : ℝ)) {j₀ : J}
    (hm_type : m ≤ net.maxTypeChargers j₀ default) (hm_tot : m ≤ net.maxTotalChargers j₀)
    (hshare : net.minZoneShare (net.stationZone j₀) default ≤ 1)
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ} (hopt : IsSPOptimal net d p lam z y x) :
    m ≤ ∑ j : J, y j default ∧ 1 ≤ ∑ j : J, z j ∧
      (1 - lam) * ((F * ((∑ j : J, z j : ℕ) : ℝ) + f * ((∑ j : J, y j default : ℕ) : ℝ)) -
        (F * 1 + f * (m : ℝ))) ≤ lam * (cMax - cMin) := by
  classical
  rcases (isSPOptimal_iff net d p lam z y x).mp hopt with ⟨hfeas, hmin⟩
  have hcap : p default * (m : ℝ) ≤ p default * ((∑ j : J, y j default : ℕ) : ℝ) := by
    simpa [Finset.univ_unique, ← Finset.mul_sum, ← hmult] using hfeas.totalSPDemand_le_sum_capacity
  have hm_le : m ≤ ∑ j : J, y j default := by exact_mod_cast le_of_mul_le_mul_left hcap hp
  have hz_ge1 : 1 ≤ ∑ j : J, z j := by
    by_contra hnot
    have hz0 : ∑ j : J, z j = 0 := by omega
    have hy0 : ∑ j : J, y j default = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hzj : z j = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj).trans (le_of_eq hz0))
      exact ((isSPFeasible_iff _ _ _ _ _ _).mp hfeas).1.chargers_eq_zero_of_closed hzj default
    omega
  let z₀ : J → ℕ := fun j ↦ if j = j₀ then 1 else 0
  let y₀ : J → K → ℕ := fun j _ ↦ if j = j₀ then m else 0
  let x₀ : I → J → K → ℝ := fun _ j _ ↦ if j = j₀ then 1 else 0
  have hfeas₀ : IsSPFeasible net d p z₀ y₀ x₀ := by
    rw [isSPFeasible_iff, isDeploymentFeasible_iff]
    refine ⟨⟨fun j ↦ ?_, fun j k ↦ ?_, fun j ↦ ?_, fun ℓ k ↦ ?_⟩,
      fun i j k ↦ ?_, fun i ↦ ?_, fun j k ↦ ?_, fun i j k ↦ ?_⟩
    · dsimp [z₀]; split_ifs <;> simp
    · rw [Subsingleton.elim k default]; dsimp [z₀, y₀]; split_ifs with hj <;> simp [hj, hm_type]
    · simp only [Finset.univ_unique, Finset.sum_singleton, z₀, y₀]
      split_ifs with hj <;> simp [hj, hm_tot]
    · rw [Subsingleton.elim k default]; simp only [Finset.univ_unique, Finset.sum_singleton]
      by_cases hℓ : ℓ = net.stationZone j₀
      · subst hℓ; exact mul_le_of_le_one_left (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _) hshare
      · have hzero : (∑ j ∈ net.zoneStations ℓ, (y₀ j default : ℝ)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj_ne : j ≠ j₀ := fun hjeq ↦
              hℓ (hjeq ▸ ((ChargingNetwork.mem_zoneStations_iff net ℓ j).mp hj).symm)
            simp [y₀, hj_ne]
        simp [hzero]
    · dsimp [x₀]; split_ifs <;> simp
    · simp [Finset.univ_unique, x₀]
    · rw [Subsingleton.elim k default]; dsimp [y₀, x₀]
      split_ifs <;> simp [← totalSPDemand_def, hmult]
    · dsimp [y₀, x₀]; split_ifs <;> [exact_mod_cast hm; simp]
  have hd_pos : 0 < totalSPDemand d := hmult ▸ mul_pos hp (Nat.cast_pos.mpr hm)
  have hle := hmin z₀ y₀ x₀ hfeas₀
  have hinf : ∀ (z' : J → ℕ) (y' : J → K → ℕ), infraCost net z' y' =
      F * ((∑ j : J, z' j : ℕ) : ℝ) + f * ((∑ j : J, y' j default : ℕ) : ℝ) := fun z' y' ↦ by
    rw [infraCost_def]; simp [Finset.univ_unique, hF_eq, hf_eq, ← Finset.mul_sum]
  rw [spObjective_def, spObjective_def, hinf z y, hinf z₀ y₀,
    show (∑ j : J, z₀ j) = 1 by simp [z₀], show (∑ j : J, y₀ j default) = m by simp [y₀],
    Nat.cast_one] at hle
  have havg_x := (spAvgDist_mem_Icc hc hd hd_pos hfeas).1
  have havg_x₀ := (spAvgDist_mem_Icc hc hd hd_pos hfeas₀).2
  have hdist := mul_le_mul_of_nonneg_left (show spAvgDist net d x₀ - spAvgDist net d x ≤
    cMax - cMin by linarith) hlam0
  exact ⟨hm_le, hz_ge1, by linarith⟩

/-- Under a single charger type and travel-distance spread negligible relative to per-charger
installation cost (`lam * (cMax - cMin) < (1 - lam) * f`), every optimal `SP-CFL` solution
installs the minimum `m` chargers needed to serve demand `p default * m`, saturating aggregate
horizon charging capacity. -/
theorem sum_capacity_eq_of_negligible_travelDist [Fintype I] [Fintype J] [Unique K]
    {net : ChargingNetwork I J K L} {cMin cMax F f lam : ℝ}
    (hc : ∀ i j, cMin ≤ net.travelDist i j ∧ net.travelDist i j ≤ cMax)
    (hF_eq : ∀ j, net.openCost j = F) (hF : 0 ≤ F)
    (hf_eq : ∀ j, net.installCost j default = f) (hf : 0 < f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hnegl : lam * (cMax - cMin) < (1 - lam) * f)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {p : K → ℝ} (hp : 0 < p default)
    {m : ℕ} (hm : 0 < m) (hmult : totalSPDemand d = p default * (m : ℝ)) {j₀ : J}
    (hm_type : m ≤ net.maxTypeChargers j₀ default) (hm_tot : m ≤ net.maxTotalChargers j₀)
    (hshare : net.minZoneShare (net.stationZone j₀) default ≤ 1)
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ} (hopt : IsSPOptimal net d p lam z y x) :
    (∑ j : J, y j default) = m ∧ (∑ j : J, p default * (y j default : ℝ)) = totalSPDemand d := by
  rcases min_counts_and_cost_gap_of_isSPOptimal hc hF_eq hf_eq hlam0 hd hp hm hmult
    hm_type hm_tot hshare hopt with ⟨hm_le, hz_ge1, hgap⟩
  have hy_eq : (∑ j : J, y j default) = m := by
    by_contra hne
    have hZ : (1 : ℝ) ≤ ((∑ j : J, z j : ℕ) : ℝ) := by exact_mod_cast hz_ge1
    have hY : (m : ℝ) + 1 ≤ ((∑ j : J, y j default : ℕ) : ℝ) := by
      exact_mod_cast (show m + 1 ≤ ∑ j : J, y j default by omega)
    have hopen := mul_le_mul_of_nonneg_left hZ hF
    have hinst := mul_le_mul_of_nonneg_left hY hf.le
    have hlow := mul_le_mul_of_nonneg_left (show f ≤ (F * ((∑ j : J, z j : ℕ) : ℝ) +
      f * ((∑ j : J, y j default : ℕ) : ℝ)) - (F * 1 + f * (m : ℝ)) by linarith)
      (sub_nonneg.mpr hlam1.le)
    linarith
  exact ⟨hy_eq, by rw [← Finset.mul_sum, ← Nat.cast_sum, hy_eq, hmult]⟩

/-- Under horizon throughput `spThroughput T R` and travel-distance spread negligible relative to
per-charger installation cost, every optimal `SP-CFL` solution installs
`(R default * totalSPDemand d) / T` chargers across all stations. -/
theorem sum_chargers_eq_of_negligible_travelDist [Fintype I] [Fintype J] [Unique K]
    {T : ℕ} (hT : 0 < T) {net : ChargingNetwork I J K L} {R : K → ℕ} (hR : 0 < R default)
    {cMin cMax F f lam : ℝ} (hc : ∀ i j, cMin ≤ net.travelDist i j ∧ net.travelDist i j ≤ cMax)
    (hF_eq : ∀ j, net.openCost j = F) (hF : 0 ≤ F)
    (hf_eq : ∀ j, net.installCost j default = f) (hf : 0 < f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hnegl : lam * (cMax - cMin) < (1 - lam) * f)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {m : ℕ} (hm : 0 < m)
    (hmult : totalSPDemand d = spThroughput T R default * (m : ℝ)) {j₀ : J}
    (hm_type : m ≤ net.maxTypeChargers j₀ default) (hm_tot : m ≤ net.maxTotalChargers j₀)
    (hshare : net.minZoneShare (net.stationZone j₀) default ≤ 1)
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (hopt : IsSPOptimal net d (spThroughput T R) lam z y x) :
    (∑ j : J, (y j default : ℝ)) = ((R default : ℝ) * totalSPDemand d) / (T : ℝ) :=
  sum_chargers_eq_of_sum_capacity_eq hT hR
    (sum_capacity_eq_of_negligible_travelDist hc hF_eq hF hf_eq hf hlam0 hlam1 hnegl hd
      (spThroughput_pos hT hR) hm hmult hm_type hm_tot hshare hopt).2

/-- Under travel-distance spread negligible relative to fixed station opening cost
(`lam * (cMax - cMin) < (1 - lam) * F`), every optimal `SP-CFL` solution opens the minimum number
of charging stations (`1`) whenever a single station can accommodate the required `m` chargers. -/
theorem sum_openStations_eq_one_of_negligible_travelDist [Fintype I] [Fintype J] [Unique K]
    {net : ChargingNetwork I J K L} {cMin cMax F f lam : ℝ}
    (hc : ∀ i j, cMin ≤ net.travelDist i j ∧ net.travelDist i j ≤ cMax)
    (hF_eq : ∀ j, net.openCost j = F) (hF : 0 < F)
    (hf_eq : ∀ j, net.installCost j default = f) (hf : 0 ≤ f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hneglF : lam * (cMax - cMin) < (1 - lam) * F)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {p : K → ℝ} (hp : 0 < p default)
    {m : ℕ} (hm : 0 < m) (hmult : totalSPDemand d = p default * (m : ℝ)) {j₀ : J}
    (hm_type : m ≤ net.maxTypeChargers j₀ default) (hm_tot : m ≤ net.maxTotalChargers j₀)
    (hshare : net.minZoneShare (net.stationZone j₀) default ≤ 1)
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ} (hopt : IsSPOptimal net d p lam z y x) :
    (∑ j : J, z j) = 1 := by
  rcases min_counts_and_cost_gap_of_isSPOptimal hc hF_eq hf_eq hlam0 hd hp hm hmult
    hm_type hm_tot hshare hopt with ⟨hm_le, hz_ge1, hgap⟩
  by_contra hne
  have hZ : (2 : ℝ) ≤ ((∑ j : J, z j : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ ∑ j : J, z j by omega)
  have hY : (m : ℝ) ≤ ((∑ j : J, y j default : ℕ) : ℝ) := by exact_mod_cast hm_le
  have hopen := mul_le_mul_of_nonneg_left hZ hF.le
  have hinst := mul_le_mul_of_nonneg_left hY hf
  have hlow := mul_le_mul_of_nonneg_left (show F ≤ (F * ((∑ j : J, z j : ℕ) : ℝ) +
    f * ((∑ j : J, y j default : ℕ) : ℝ)) - (F * 1 + f * (m : ℝ)) by linarith)
    (sub_nonneg.mpr hlam1.le)
  linarith

/-- Multi-node, multi-station spike-demand worst-case tightness: when all multi-period demand
`totalMPDemand d = m * T` arises in a single peak period `tHat`, recharge duration is `1` period
(`R default = 1`), and travel-distance spread is negligible relative to charger installation cost,
every optimal `SP-CFL` solution installs `totalMPDemand d / T` chargers in total, leaves
`totalMPDemand d - totalMPDemand d / T` demand (fraction `1 - 1 / T`) unserved under sequential
greedy execution, and leaves at least fraction `1 - 1 / T` unserved under every feasible partial
multi-period allocation. -/
theorem worstCase_tight_of_negligible_travelDist [Fintype I] [Fintype J] [Unique K]
    {T : ℕ} (tHat : Fin T) {net : ChargingNetwork I J K L} {R : K → ℕ} (hR1 : R default = 1)
    {d : Fin T → I → ℝ} (hd_tHat : ∀ i, 0 ≤ d tHat i) (hd_off : ∀ t, t ≠ tHat → ∀ i, d t i = 0)
    {m : ℕ} (hm : 0 < m) (htot : totalMPDemand d = (m : ℝ) * (T : ℝ)) {cMin cMax F f lam : ℝ}
    (hc : ∀ i j, cMin ≤ net.travelDist i j ∧ net.travelDist i j ≤ cMax)
    (hF_eq : ∀ j, net.openCost j = F) (hF : 0 ≤ F)
    (hf_eq : ∀ j, net.installCost j default = f) (hf : 0 < f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hnegl : lam * (cMax - cMin) < (1 - lam) * f) {j₀ : J}
    (hm_type : m ≤ net.maxTypeChargers j₀ default) (hm_tot : m ≤ net.maxTotalChargers j₀)
    (hshare : net.minZoneShare (net.stationZone j₀) default ≤ 1)
    {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ}
    (hopt : IsSPOptimal net (aggNodeDemand d) (spThroughput T R) lam z y x) :
    (∑ j : J, (y j default : ℝ)) = totalMPDemand d / (T : ℝ) ∧
      spGreedyServed R d y x = totalMPDemand d / (T : ℝ) ∧
      spGreedyUnserved R d y x = totalMPDemand d - totalMPDemand d / (T : ℝ) ∧
      spGreedyUnservedFraction R d y x = 1 - 1 / (T : ℝ) ∧
      ∀ xPart, IsMPPartialAllocation R d y xPart →
        1 - 1 / (T : ℝ) ≤ unservedMPFraction d xPart := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) tHat.isLt
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have htot_pos : 0 < totalMPDemand d := htot ▸ mul_pos (Nat.cast_pos.mpr hm) hT_pos
  have htp_eq : spThroughput T R default = (T : ℝ) := by simp [spThroughput_def, hR1]
  have hagg_eq : ∀ i, aggNodeDemand d i = d tHat i := fun i ↦ (aggNodeDemand_def d i).trans <|
    Finset.sum_eq_single tHat (fun t _ ht ↦ hd_off t ht i) fun h ↦ absurd (Finset.mem_univ _) h
  have hmult : totalSPDemand (aggNodeDemand d) = spThroughput T R default * (m : ℝ) := by
    rw [totalSPDemand_aggNodeDemand, htot, htp_eq, mul_comm]
  have hsat := (sum_capacity_eq_of_negligible_travelDist hc hF_eq hF hf_eq hf hlam0 hlam1 hnegl
    (fun i ↦ (hagg_eq i).symm ▸ hd_tHat i) (htp_eq ▸ hT_pos) hm hmult hm_type hm_tot hshare hopt).2
  have hy_sum : (∑ j : J, (y j default : ℝ)) = totalMPDemand d / (T : ℝ) := by
    simpa [totalSPDemand_aggNodeDemand] using
      sum_chargers_eq_div_horizon_of_sum_capacity_eq hT hR1 hsat
  have hfeas := ((isSPOptimal_iff _ _ _ _ _ _ _).mp hopt).1
  have hcap : ∀ j : J, ∑ i : I, aggNodeDemand d i * x i j default ≤ (T : ℝ) * (y j default : ℝ) :=
    fun j ↦ htp_eq ▸ ((isSPFeasible_iff _ _ _ _ _ _).mp hfeas).2.2.2.1 j default
  have hsum_eq : (∑ j : J, ∑ i : I, aggNodeDemand d i * x i j default) =
      ∑ j : J, (T : ℝ) * (y j default : ℝ) := by
    rw [← Finset.mul_sum, hy_sum, mul_div_cancel₀ _ hT_pos.ne']
    simpa [Finset.univ_unique, totalSPDemand_aggNodeDemand] using
      hfeas.totalSPDemand_eq_sum_station_type.symm
  have htight_j : ∀ j : J,
      spAssignedArrival d x j default tHat = (T : ℝ) * (y j default : ℝ) := fun j ↦ by
    simpa [spAssignedArrival_def, hagg_eq] using
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hcap j).mp hsum_eq j (Finset.mem_univ j)
  have hserved : spGreedyServed R d y x = totalMPDemand d / (T : ℝ) := by
    rw [spGreedyServed_def, ← hy_sum]; simp only [Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_eq_single tHat ?_ ?_).trans ?_
    · intro t _ ht
      have harr0 : spAssignedArrival d x j default t = 0 := by
        simp [spAssignedArrival_def, hd_off t ht]
      rw [hR1, greedyPoolServed_one_eq_min (Nat.cast_nonneg _), harr0]
      exact min_eq_left (Nat.cast_nonneg _)
    · intro h; exact absurd (Finset.mem_univ tHat) h
    · rw [hR1, greedyPoolServed_one_eq_min (Nat.cast_nonneg _), htight_j j]
      exact min_eq_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hT1)
  have hunserved : spGreedyUnserved R d y x = totalMPDemand d - totalMPDemand d / (T : ℝ) := by
    rw [spGreedyUnserved_def, hserved]
  have hfrac : spGreedyUnservedFraction R d y x = 1 - 1 / (T : ℝ) := by
    rw [spGreedyUnservedFraction_def, hunserved, sub_div, div_self htot_pos.ne']; field_simp
  refine ⟨hy_sum, hserved, hunserved, hfrac, fun xPart hpart ↦ ?_⟩
  have hw1 : activeWindow (R default) tHat = {tHat} := by
    ext s; rw [mem_activeWindow_iff, hR1, Finset.mem_singleton]
    exact ⟨fun ⟨hle, hlt⟩ ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩
  have hserv_eq : servedMPDemand d xPart = ∑ j : J, activeChargerLoad R d xPart tHat j default := by
    rw [servedMPDemand_def, Finset.sum_eq_single tHat]
    · simp only [Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum, activeChargerLoad_def,
        hw1]
      exact Finset.sum_comm
    · intro t _ ht; exact Finset.sum_eq_zero fun i _ ↦ by simp [hd_off t ht i]
    · intro h; exact absurd (Finset.mem_univ tHat) h
  have hserv_le : servedMPDemand d xPart ≤ totalMPDemand d / (T : ℝ) := by
    rw [hserv_eq, ← hy_sum]
    exact Finset.sum_le_sum fun j _ ↦ ((isMPPartialAllocation_iff R d y xPart).mp hpart).2.2
      tHat j default
  rw [unservedMPFraction_eq_one_sub htot_pos.ne']
  have hdiv : servedMPDemand d xPart / totalMPDemand d ≤ 1 / (T : ℝ) :=
    (div_le_div_of_nonneg_right hserv_le htot_pos.le).trans_eq (by field_simp)
  linarith

/-- Concrete multi-node (`Fin 2`), multi-station (`Fin 2`), `T = 2`, `m = 2` non-vacuity witness
simultaneously satisfying all hypotheses of `worstCase_tight_of_negligible_travelDist` and
`sum_openStations_eq_one_of_negligible_travelDist` with strictly positive heterogeneous travel
distances `cMin = 1 < cMax = 2`, opening/installation costs `F = 10`, `f = 10`, and `lam = 1 / 2`,
establishing exact single-station concentration `(∑ j, z j) = 1`, `2` chargers, and exact
`1 - 1 / 2` unserved greedy demand fraction. -/
theorem exists_negligible_travelDist_multiStation_tight :
    ∃ (net : ChargingNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 1))
      (R : Fin 1 → ℕ) (d : Fin 2 → Fin 2 → ℝ)
      (z : Fin 2 → ℕ) (y : Fin 2 → Fin 1 → ℕ) (x : Fin 2 → Fin 2 → Fin 1 → ℝ),
      IsNonnegCosts net ∧ (∀ i j, 1 ≤ net.travelDist i j ∧ net.travelDist i j ≤ 2) ∧
      0 < (10 : ℝ) ∧ (1 / 2 : ℝ) * (2 - 1) < (1 - 1 / 2) * 10 ∧
      IsSPOptimal net (aggNodeDemand d) (spThroughput 2 R) (1 / 2) z y x ∧
      (∑ j : Fin 2, z j) = 1 ∧
      (∑ j : Fin 2, (y j 0 : ℝ)) = totalMPDemand d / 2 ∧
      spGreedyUnservedFraction R d y x = 1 - 1 / 2 := by
  let net : ChargingNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 1) :=
    { travelDist := fun i j ↦ if i = j then 1 else 2
      openCost := fun _ ↦ 10
      installCost := fun _ _ ↦ 10
      maxTypeChargers := fun _ _ ↦ 2
      maxTotalChargers := fun _ ↦ 2
      stationZone := fun _ ↦ 0
      demandZone := fun _ ↦ 0
      minZoneShare := fun _ _ ↦ 1 }
  let R : Fin 1 → ℕ := fun _ ↦ 1
  let d : Fin 2 → Fin 2 → ℝ := fun t _ ↦ if t = 0 then 2 else 0
  let z : Fin 2 → ℕ := fun j ↦ if j = 0 then 1 else 0
  let y : Fin 2 → Fin 1 → ℕ := fun j _ ↦ if j = 0 then 2 else 0
  let x : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ j _ ↦ if j = 0 then 1 else 0
  have hc : ∀ i j, (1 : ℝ) ≤ net.travelDist i j ∧ net.travelDist i j ≤ 2 := fun i j ↦ by
    dsimp [net]; split_ifs <;> norm_num
  have hcost : IsNonnegCosts net := by
    rw [isNonnegCosts_iff]
    exact ⟨fun i j ↦ by linarith [(hc i j).1], fun _ ↦ by norm_num [net],
      fun _ _ ↦ by norm_num [net]⟩
  have hd_tHat : ∀ i : Fin 2, 0 ≤ d 0 i := fun _ ↦ by simp [d]
  have hd_off : ∀ t : Fin 2, t ≠ 0 → ∀ i : Fin 2, d t i = 0 := fun t ht _ ↦ by simp [d, ht]
  have hsum2_real : ∀ g : Fin 2 → ℝ, (∑ i : Fin 2, g i) = g 0 + g 1 := fun g ↦ by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide, Finset.sum_pair (by decide)]
  have hsum1_real : ∀ g : Fin 1 → ℝ, (∑ k : Fin 1, g k) = g 0 := fun g ↦ by
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from by decide, Finset.sum_singleton]
  have htot : totalMPDemand d = (2 : ℝ) * (2 : ℝ) := by
    rw [totalMPDemand_def, hsum2_real]; simp [hsum2_real, d]; norm_num
  have hagg : ∀ i : Fin 2, aggNodeDemand d i = 2 := fun i ↦ by
    rw [aggNodeDemand_def, hsum2_real]; simp [d]
  have htp : spThroughput 2 R 0 = 2 := by simp [spThroughput_def, R]
  have hnegl : (1 / 2 : ℝ) * (2 - 1) < (1 - 1 / 2) * 10 := by norm_num
  have hfeas : IsSPFeasible net (aggNodeDemand d) (spThroughput 2 R) z y x := by
    rw [isSPFeasible_iff, isDeploymentFeasible_iff]
    refine ⟨⟨fun j ↦ ?_, fun j k ↦ ?_, fun j ↦ ?_, fun ℓ k ↦ ?_⟩,
      fun i j k ↦ ?_, fun i ↦ ?_, fun j k ↦ ?_, fun i j k ↦ ?_⟩
    · fin_cases j <;> simp [z]
    · fin_cases j <;> fin_cases k <;> simp [net, z, y]
    · fin_cases j <;> simp [net, z, y]
    · have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
      have hk : k = 0 := Subsingleton.elim k 0
      subst hℓ hk
      have hzs : net.zoneStations 0 = Finset.univ := by
        ext j; simp [ChargingNetwork.mem_zoneStations_iff, net]
      rw [hzs, hsum2_real, hsum2_real, hsum1_real, hsum1_real]
      norm_num [net, y]
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [x]
    · rw [hsum2_real, hsum1_real, hsum1_real]; simp [x]
    · fin_cases j <;> fin_cases k <;>
        { rw [hsum2_real, hagg 0, hagg 1]; norm_num [spThroughput_def, R, x, y] }
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [x, y]
  have hopt : IsSPOptimal net (aggNodeDemand d) (spThroughput 2 R) (1 / 2) z y x := by
    rw [isSPOptimal_iff]
    refine ⟨hfeas, fun z' y' x' hfeas' ↦ ?_⟩
    have hsp_nonneg : ∀ i, 0 ≤ aggNodeDemand d i := fun i ↦ by rw [hagg i]; norm_num
    have hsp_pos : 0 < totalSPDemand (aggNodeDemand d) := by
      rw [totalSPDemand_aggNodeDemand, htot]; norm_num
    have havg_x : spAvgDist net (aggNodeDemand d) x = 3 / 2 := by
      rw [spAvgDist_def, totalSPDemand_aggNodeDemand, htot]
      simp only [hsum2_real, hsum1_real, hagg]
      norm_num [net, x]
    have havg_x' := (spAvgDist_mem_Icc hc hsp_nonneg hsp_pos hfeas').1
    have hcap' : (∑ j : Fin 2, spThroughput 2 R 0 * (y' j 0 : ℝ)) ≥
        totalSPDemand (aggNodeDemand d) := by
      have h0 := hfeas'.totalSPDemand_le_sum_capacity
      simpa [hsum1_real] using h0
    have hy'_ge : 2 ≤ ∑ j : Fin 2, y' j 0 := by
      have hcap'' : (2 : ℝ) * 2 ≤ 2 * ((∑ j : Fin 2, y' j 0 : ℕ) : ℝ) := by
        simpa [htp, totalSPDemand_aggNodeDemand, htot, ← Finset.mul_sum] using hcap'
      exact_mod_cast le_of_mul_le_mul_left hcap'' (by norm_num)
    have hz'_ge : 1 ≤ ∑ j : Fin 2, z' j := by
      by_contra hnot
      have hz0 : ∑ j : Fin 2, z' j = 0 := by omega
      have hy0 : ∑ j : Fin 2, y' j 0 = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hzj : z' j = 0 := Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj).trans (le_of_eq hz0))
        exact ((isSPFeasible_iff _ _ _ _ _ _).mp hfeas').1.chargers_eq_zero_of_closed hzj 0
      omega
    have hinf_x : infraCost net z y = 30 := by
      rw [infraCost_def, hsum2_real, hsum2_real, hsum1_real, hsum1_real]
      norm_num [net, z, y]
    have hinf_x' : infraCost net z' y' =
        10 * ((∑ j : Fin 2, z' j : ℕ) : ℝ) + 10 * ((∑ j : Fin 2, y' j 0 : ℕ) : ℝ) := by
      rw [infraCost_def, Nat.cast_sum, Nat.cast_sum]
      simp only [hsum2_real, hsum1_real, net]
      ring
    rw [spObjective_def, spObjective_def, havg_x, hinf_x, hinf_x']
    rcases Nat.eq_or_lt_of_le hz'_ge with hz1 | hz2
    · have havg_eq : spAvgDist net (aggNodeDemand d) x' = 3 / 2 := by
        have hsum_z' : z' 0 + z' 1 = 1 := by
          simpa [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide,
            Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] using hz1.symm
        have hx'0 : ∀ j : Fin 2, z' j = 0 → ∀ i : Fin 2, x' i j 0 = 0 := fun j hzj i ↦ by
          have hyj : y' j 0 = 0 :=
            ((isSPFeasible_iff _ _ _ _ _ _).mp hfeas').1.chargers_eq_zero_of_closed hzj 0
          have hvub := ((isSPFeasible_iff _ _ _ _ _ _).mp hfeas').2.2.2.2 i j 0
          have hnn := (((isSPFeasible_iff _ _ _ _ _ _).mp hfeas').2.1 i j 0).1
          rw [hyj, Nat.cast_zero] at hvub
          exact le_antisymm hvub hnn
        have hx'_sum : ∀ i : Fin 2, x' i 0 0 + x' i 1 0 = 1 := fun i ↦ by
          have h := ((isSPFeasible_iff _ _ _ _ _ _).mp hfeas').2.2.1 i
          rwa [hsum2_real, hsum1_real, hsum1_real] at h
        have hzz : z' 0 = 0 ∨ z' 1 = 0 := by omega
        rw [spAvgDist_def, totalSPDemand_aggNodeDemand, htot]
        simp only [hsum2_real, hsum1_real, hagg]
        rcases hzz with hz0 | hz1'
        · have hx00 : x' 0 0 0 = 0 := hx'0 0 hz0 0
          have hx10 : x' 1 0 0 = 0 := hx'0 0 hz0 1
          have hx01 : x' 0 1 0 = 1 := by linarith [hx'_sum 0]
          have hx11 : x' 1 1 0 = 1 := by linarith [hx'_sum 1]
          rw [hx00, hx10, hx01, hx11]
          norm_num [net]
        · have hx01 : x' 0 1 0 = 0 := hx'0 1 hz1' 0
          have hx11 : x' 1 1 0 = 0 := hx'0 1 hz1' 1
          have hx00 : x' 0 0 0 = 1 := by linarith [hx'_sum 0]
          have hx10 : x' 1 0 0 = 1 := by linarith [hx'_sum 1]
          rw [hx00, hx10, hx01, hx11]
          norm_num [net]
      have hz'_real : (1 : ℝ) ≤ ((∑ j : Fin 2, z' j : ℕ) : ℝ) := by exact_mod_cast hz'_ge
      have hy'_real : (2 : ℝ) ≤ ((∑ j : Fin 2, y' j 0 : ℕ) : ℝ) := by exact_mod_cast hy'_ge
      rw [havg_eq]
      nlinarith
    · have hz'_real : (2 : ℝ) ≤ ((∑ j : Fin 2, z' j : ℕ) : ℝ) := by exact_mod_cast hz2
      have hy'_real : (2 : ℝ) ≤ ((∑ j : Fin 2, y' j 0 : ℕ) : ℝ) := by exact_mod_cast hy'_ge
      nlinarith
  have hdef0 : (default : Fin 1) = 0 := rfl
  have hopen_one : (∑ j : Fin 2, z j) = 1 :=
    sum_openStations_eq_one_of_negligible_travelDist (F := 10) (f := 10) (lam := 1 / 2)
      (p := spThroughput 2 R) (m := 2) (j₀ := 0) hc (fun _ ↦ rfl) (by norm_num)
      (fun _ ↦ rfl) (by norm_num) (by norm_num) (by norm_num) hnegl
      (fun i ↦ by rw [hagg i]; norm_num) (by rw [hdef0, htp]; norm_num)
      (by decide) (by rw [totalSPDemand_aggNodeDemand, htot, hdef0, htp]; norm_num)
      (by decide) (by decide) (by norm_num [net]) hopt
  have htight := worstCase_tight_of_negligible_travelDist (0 : Fin 2) (R := R) rfl hd_tHat
    hd_off (m := 2) (by decide) (by rw [htot]; norm_num) (cMin := 1) (cMax := 2) (F := 10)
    (f := 10) (lam := 1 / 2) hc (fun _ ↦ rfl) (by norm_num) (fun _ ↦ rfl) (by norm_num)
    (by norm_num) (by norm_num) hnegl (j₀ := 0) (by decide) (by decide) (by norm_num [net]) hopt
  exact ⟨net, R, d, z, y, x, hcost, hc, by norm_num, hnegl, hopt, hopen_one,
    htight.1, htight.2.2.2.1⟩

end NegligibleTravelDist

/-- Main worst-case theorem: over every positive planning horizon `0 < T`, every optimal `SP-CFL`
solution under sequential greedy execution leaves at most fraction `1 - 1 / T` of total demand
unserved, and this `1 - 1 / T` bound is tight across both sequential greedy execution and every
feasible partial multi-period reallocation. -/
theorem worst_case_unserved_fraction_bound_and_tight {T : ℕ} (hT : 0 < T) :
    (∀ {I : Type*} {J : Type*} {K : Type*} {L : Type*}
        [Fintype I] [Fintype J] [Fintype K]
        {net : ChargingNetwork I J K L} {R : K → ℕ} {d : Fin T → I → ℝ} {lam : ℝ}
        {z : J → ℕ} {y : J → K → ℕ} {x : I → J → K → ℝ},
        (∀ k, 0 < R k) → (∀ t i, 0 ≤ d t i) → 0 < totalMPDemand d →
        IsSPOptimal net (aggNodeDemand d) (spThroughput T R) lam z y x →
        0 ≤ spGreedyUnservedFraction R d y x ∧
          spGreedyUnservedFraction R d y x ≤ 1 - 1 / (T : ℝ)) ∧
      (∃ (net : ChargingNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 1))
          (R : Fin 1 → ℕ) (d : Fin T → Fin 1 → ℝ) (lam : ℝ)
          (z : Fin 1 → ℕ) (y : Fin 1 → Fin 1 → ℕ) (x : Fin 1 → Fin 1 → Fin 1 → ℝ),
          IsNonnegCosts net ∧ 0 ≤ lam ∧ lam < 1 ∧
          (∀ k, 0 < R k) ∧ (∀ t i, 0 ≤ d t i) ∧ 0 < totalMPDemand d ∧
          (∃ zMP yMP xMP, IsMPFeasible net R d zMP yMP xMP) ∧
          IsSPOptimal net (aggNodeDemand d) (spThroughput T R) lam z y x ∧
          spGreedyUnservedFraction R d y x = 1 - 1 / (T : ℝ) ∧
          ∀ xPart, IsMPPartialAllocation R d y xPart →
            1 - 1 / (T : ℝ) ≤ unservedMPFraction d xPart) := by
  constructor
  · intro I J K L _ _ _ net R d lam z y x hR hd hpos hopt
    have hfeas := ((isSPOptimal_iff _ _ _ _ _ _ _).mp hopt).1
    exact ⟨(Papers.arxiv_2301_05077.spGreedyUnservedFraction_mem_Icc hR hd hpos hfeas).1,
      hopt.spGreedyUnservedFraction_le_one_sub_inv hT hR hd hpos⟩
  · let tHat : Fin T := ⟨0, hT⟩
    let net := worstCaseNetwork T 0 1 1
    let R : Fin 1 → ℕ := fun _ ↦ 1
    let d := unitSpikeDemand T tHat
    let z : Fin 1 → ℕ := fun _ ↦ 1
    let y : Fin 1 → Fin 1 → ℕ := fun _ _ ↦ 1
    let x : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    have hopt :
        IsSPOptimal (worstCaseNetwork (1 * T) 0 1 1)
          (aggNodeDemand (singlePeriodSpikeDemand T tHat 1))
          (spThroughput T R) (1 / 2) z y x :=
      (isSPOptimal_worstCaseNetwork_iff tHat zero_lt_one 0 1 1 (1 / 2)
        zero_lt_one (by norm_num) z y x).mpr ⟨rfl, rfl, rfl⟩
    have hmp : IsMPFeasible (worstCaseNetwork (1 * T) 0 1 1) R
        (singlePeriodSpikeDemand T tHat 1) (fun _ ↦ 1) (fun _ _ ↦ 1 * T) (fun _ _ _ _ ↦ 1) :=
      isMPFeasible_worstCaseNetwork tHat zero_lt_one 0 1 1
    have hnet_eq : worstCaseNetwork (1 * T) 0 1 1 = net := by simp [net]
    have hd_eq : singlePeriodSpikeDemand T tHat 1 = d := by rfl
    have hopt' : IsSPOptimal net (aggNodeDemand d) (spThroughput T R) (1 / 2) z y x := by
      rw [← hnet_eq, ← hd_eq]; exact hopt
    have hmp' : IsMPFeasible net R d (fun _ ↦ 1) (fun _ _ ↦ T) (fun _ _ _ _ ↦ 1) := by
      rw [← hnet_eq, ← hd_eq]; simpa using hmp
    refine ⟨net, R, d, 1 / 2, z, y, x,
      isNonnegCosts_worstCaseNetwork le_rfl zero_le_one zero_le_one,
      by norm_num, by norm_num, fun _ ↦ zero_lt_one,
      fun t i ↦ singlePeriodSpikeDemand_nonneg T tHat 1 t i, ?_, ?_, ?_, ?_, ?_⟩
    · rw [totalMPDemand_unitSpikeDemand]; exact Nat.cast_pos.mpr hT
    · exact ⟨fun _ ↦ 1, fun _ _ ↦ T, fun _ _ _ _ ↦ 1, hmp'⟩
    · exact hopt'
    · simpa [d, unitSpikeDemand_def] using
        (worstCase_tight_greedy tHat zero_lt_one zero_lt_one (by norm_num) hopt).2
    · intro xPart hpart
      exact worstCase_tight_all_partialAllocations tHat zero_lt_one zero_lt_one (by norm_num) hopt
        (by simpa [d, unitSpikeDemand_def] using hpart)

end Papers.arxiv_2301_05077
