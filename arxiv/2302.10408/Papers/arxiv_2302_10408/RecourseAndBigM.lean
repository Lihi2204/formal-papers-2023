module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashutosh Shukla, Erhan Kutanoglu, John J.
   Hasenbein, "Scenario-based Optimization Models for Power Grid Resilience to Extreme Flooding
   Events", arXiv:2302.10408v1, https://arxiv.org/abs/2302.10408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10408.GridModel

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Big-M Equivalence, Tightening, Relatively Complete Recourse, and Attainment

Properties of the second-stage DC power flow recourse problem (`arXiv:2302.10408v1`, Sections
3.4--3.6 and 5.1):

1. Exact equivalence between the big-M linking constraints and the threshold indicator `1_{Δ ≤ x}`,
   together with validity and sharpness of `W_i` and `min(H_i, W_i) + 1/2`.
2. Equivalence between the big-M phase-angle constraints and exact DC Ohm's law for any
   `mAngle r ≥ 2 * π * B_r` (including `F_r + 2 * π * B_r`, while showing `2 * π * B_r` is
   already valid and tight).
3. Preservation of first-stage costs and second-stage recourse under `H_i ↦ min(H_i, W_i)`.
4. Relatively complete recourse (`zeroFlowDispatch`), boundedness `0 ≤ L(x, δ) ≤ ∑ j, D_j`,
   second-stage attainment by compactness over binary commitment branches, and equivalence with
   the zero-shed full-demand reformulation.

## Main declarations

- `Papers.arxiv_2302_10408.isBigMLinkingFeasible_iff_eq_exactBusOp`
- `Papers.arxiv_2302_10408.isBigMDispatchFeasible_iff_isExactDispatchFeasible`
- `Papers.arxiv_2302_10408.recourseBigMVal_eq_recourseIndicatorVal`
- `Papers.arxiv_2302_10408.tightenHardeningPlan`
- `Papers.arxiv_2302_10408.zeroFlowDispatch_isIndicatorRecourseFeasible`
- `Papers.arxiv_2302_10408.exists_optimal_recourseIndicator`
- `Papers.arxiv_2302_10408.IsZeroShedDispatchFeasible`
- `Papers.arxiv_2302_10408.recourseIndicatorVal_eq_zero_iff_exists_zeroShed`

## Source correspondence

Corresponds to `model.tex` and `results.tex`.

## Formalization Notes

Notice that `2 * Real.pi * G.susceptance r` suffices for Eqs. (3j)--(3k) (`model.tex:166-173`)
whenever `0 ≤ G.susceptance r`, so `F_r + 2 * π * B_r` (`model.tex:219`) is valid but not minimal
whenever `0 < F_r` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2302_10408

open Optimization

section BigMEquivalence

/-- Any feasible big-M linking indicator `busOp` matches `exactBusOp`. -/
theorem eq_exactBusOp_of_isBigMLinkingFeasible {I J R K : Type*} {G : SubstationGrid I J R}
    {Δ : I → K → ℕ} {mLink1 mLink2 : I → ℝ} {x : I → ℕ} {k : K} {busOp : J → ℝ}
    (hLink : IsBigMLinkingFeasible G Δ mLink1 mLink2 x k busOp) (j : J) :
    busOp j = exactBusOp G (fun i ↦ (Δ i k : ℝ)) x j := by
  obtain ⟨hBin, hL1, hL2, hNot⟩ := isBigMLinkingFeasible_iff.mp hLink
  by_cases hi : G.substation j ∈ floodedSubstations Δ
  · by_cases hLe : Δ (G.substation j) k ≤ x (G.substation j)
    · rw [exactBusOp_eq_one_of_le (G := G) (δ := fun i ↦ (Δ i k : ℝ)) (Nat.cast_le.mpr hLe)]
      rcases hBin j with h0 | h1
      · have h2 := hL2 j hi; rw [h0] at h2
        linarith [show (Δ (G.substation j) k : ℝ) ≤ x (G.substation j) from Nat.cast_le.mpr hLe]
      · exact h1
    · have hLt : x (G.substation j) + 1 ≤ Δ (G.substation j) k := Nat.lt_of_not_ge hLe
      have hGap : (1 : ℝ) ≤ (Δ (G.substation j) k : ℝ) - (x (G.substation j) : ℝ) := by
        have hCast : (x (G.substation j) : ℝ) + 1 ≤ (Δ (G.substation j) k : ℝ) := by
          exact_mod_cast hLt
        linarith
      rw [exactBusOp_eq_zero_of_lt (G := G) (δ := fun i ↦ (Δ i k : ℝ)) (Nat.cast_lt.mpr hLt)]
      rcases hBin j with h0 | h1
      · exact h0
      · have h1c := hL1 j hi; rw [h1] at h1c; linarith
  · have hZ := floodHeight_eq_zero_of_notMem hi k
    rw [hNot j hi, exactBusOp_eq_one_of_le (G := G) (δ := fun i ↦ (Δ i k : ℝ))
      (by rw [hZ, Nat.cast_zero]; exact Nat.cast_nonneg _)]

/-- Equivalence between the big-M linking constraints and `busOp = exactBusOp` whenever
`mLink1 i ≥ Δ i k` and `mLink2 i ≥ (x i : ℝ) + 1 / 2` on `floodedSubstations Δ`. -/
theorem isBigMLinkingFeasible_iff_eq_exactBusOp {I J R K : Type*} {G : SubstationGrid I J R}
    {Δ : I → K → ℕ} {mLink1 mLink2 : I → ℝ} {x : I → ℕ} {k : K} {busOp : J → ℝ}
    (hM1 : ∀ i ∈ floodedSubstations Δ, (Δ i k : ℝ) ≤ mLink1 i)
    (hM2 : ∀ i ∈ floodedSubstations Δ, (x i : ℝ) + 1 / 2 ≤ mLink2 i) :
    IsBigMLinkingFeasible G Δ mLink1 mLink2 x k busOp ↔
      ∀ j : J, busOp j = exactBusOp G (fun i ↦ (Δ i k : ℝ)) x j := by
  refine ⟨fun hLink j ↦ eq_exactBusOp_of_isBigMLinkingFeasible hLink j, fun hEq ↦ ?_⟩
  refine isBigMLinkingFeasible_iff.mpr ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hEq j]; exact exactBusOp_isBinary G _ x j
  · rw [hEq j]
    by_cases hLe : Δ (G.substation j) k ≤ x (G.substation j)
    · rw [exactBusOp_eq_one_of_le (G := G) (δ := fun i ↦ (Δ i k : ℝ)) (Nat.cast_le.mpr hLe)]
      linarith [show (Δ (G.substation j) k : ℝ) ≤ x (G.substation j) from Nat.cast_le.mpr hLe]
    · rw [exactBusOp_eq_zero_of_lt (G := G) (δ := fun i ↦ (Δ i k : ℝ))
        (Nat.cast_lt.mpr (Nat.lt_of_not_ge hLe))]
      have hm := hM1 (G.substation j) hj
      have hx0 : (0 : ℝ) ≤ (x (G.substation j) : ℝ) := Nat.cast_nonneg _
      linarith
  · rw [hEq j]
    by_cases hLe : Δ (G.substation j) k ≤ x (G.substation j)
    · rw [exactBusOp_eq_one_of_le (G := G) (δ := fun i ↦ (Δ i k : ℝ)) (Nat.cast_le.mpr hLe)]
      have hm := hM2 (G.substation j) hj
      have hd0 : (0 : ℝ) ≤ (Δ (G.substation j) k : ℝ) := Nat.cast_nonneg _
      linarith
    · have hLt : x (G.substation j) + 1 ≤ Δ (G.substation j) k := Nat.lt_of_not_ge hLe
      have hCast : (x (G.substation j) : ℝ) + 1 ≤ (Δ (G.substation j) k : ℝ) := by
        exact_mod_cast hLt
      rw [exactBusOp_eq_zero_of_lt (G := G) (δ := fun i ↦ (Δ i k : ℝ)) (Nat.cast_lt.mpr hLt)]
      linarith
  · rw [hEq j]
    have hZ := floodHeight_eq_zero_of_notMem hj k
    exact exactBusOp_eq_one_of_le (G := G) (δ := fun i ↦ (Δ i k : ℝ))
      (by rw [hZ, Nat.cast_zero]; exact Nat.cast_nonneg _)

/-- Every big-M feasible dispatch satisfies exact DC Ohm's law on fully operational branches. -/
theorem isExactDispatchFeasible_of_isBigMDispatchFeasible {I J R : Type*} [Fintype R]
    [DecidableEq J] {G : SubstationGrid I J R} {mAngle : R → ℝ} {d : PowerFlowDispatch J R}
    (hBig : IsBigMDispatchFeasible G mAngle d) : IsExactDispatchFeasible G d := by
  obtain ⟨hBase, hLoad, hLo, hHi⟩ := isBigMDispatchFeasible_iff.mp hBig
  refine isExactDispatchFeasible_iff.mpr ⟨hBase, hLoad, fun r hFrom hTo ↦ ?_⟩
  have h1 := hLo r
  have h2 := hHi r
  rw [hFrom, hTo] at h1 h2
  linarith

/-- Equivalence between big-M dispatch feasibility and exact DC dispatch feasibility whenever
`0 ≤ G.susceptance r` and `2 * Real.pi * G.susceptance r ≤ mAngle r`. -/
theorem isBigMDispatchFeasible_iff_isExactDispatchFeasible {I J R : Type*} [Fintype R]
    [DecidableEq J] {G : SubstationGrid I J R} {mAngle : R → ℝ} {d : PowerFlowDispatch J R}
    (hB : ∀ r : R, 0 ≤ G.susceptance r)
    (hMA : ∀ r : R, 2 * Real.pi * G.susceptance r ≤ mAngle r) :
    IsBigMDispatchFeasible G mAngle d ↔ IsExactDispatchFeasible G d := by
  constructor
  · exact isExactDispatchFeasible_of_isBigMDispatchFeasible
  · intro hExact
    obtain ⟨hBase, hLoad, hOhm⟩ := isExactDispatchFeasible_iff.mp hExact
    obtain ⟨hBinZ, _, _, _, _, _, hFlowFrom, hFlowTo, _, hAng, _⟩ :=
      isBaseDispatchFeasible_iff.mp hBase
    have hBound : ∀ r : R,
        mAngle r * (d.busOp (G.fromBus r) + d.busOp (G.toBus r)) -
          2 * mAngle r + d.branchFlow r ≤
          G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) ∧
        G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) ≤
          -(mAngle r) * (d.busOp (G.fromBus r) + d.busOp (G.toBus r)) +
            2 * mAngle r + d.branchFlow r := by
      intro r
      have hBr : 0 ≤ G.susceptance r := hB r
      have hMa : 2 * Real.pi * G.susceptance r ≤ mAngle r := hMA r
      have hPi : 0 ≤ 2 * Real.pi * G.susceptance r := mul_nonneg (by positivity) hBr
      have hMaNonneg : 0 ≤ mAngle r := hPi.trans hMa
      have hDiffLo : -(2 * Real.pi) ≤ d.angle (G.fromBus r) - d.angle (G.toBus r) := by
        linarith [(hAng (G.fromBus r)).1, (hAng (G.toBus r)).2]
      have hDiffHi : d.angle (G.fromBus r) - d.angle (G.toBus r) ≤ 2 * Real.pi := by
        linarith [(hAng (G.fromBus r)).2, (hAng (G.toBus r)).1]
      have hProdLo : -(2 * Real.pi * G.susceptance r) ≤
          G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) := by
        nlinarith
      have hProdHi : G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) ≤
          2 * Real.pi * G.susceptance r := by
        nlinarith
      rcases hBinZ (G.fromBus r) with hF0 | hF1 <;>
        rcases hBinZ (G.toBus r) with hT0 | hT1
      · have he0 : d.branchFlow r = 0 := by
          have hE := hFlowFrom r; rw [hF0, zero_mul, neg_zero] at hE; linarith
        rw [hF0, hT0, he0]
        constructor <;> linarith
      · have he0 : d.branchFlow r = 0 := by
          have hE := hFlowFrom r; rw [hF0, zero_mul, neg_zero] at hE; linarith
        rw [hF0, hT1, he0]
        constructor <;> linarith
      · have he0 : d.branchFlow r = 0 := by
          have hE := hFlowTo r; rw [hT0, zero_mul, neg_zero] at hE; linarith
        rw [hF1, hT0, he0]
        constructor <;> linarith
      · have hEq := hOhm r hF1 hT1
        rw [hF1, hT1]
        constructor <;> linarith
    exact isBigMDispatchFeasible_iff.mpr
      ⟨hBase, hLoad, fun r ↦ (hBound r).1, fun r ↦ (hBound r).2⟩

/-- Full equivalence between big-M recourse feasibility and exact indicator recourse feasibility
under the tightened big-M bounds of Section 3.6 (`model.tex:214-219`). -/
theorem isBigMRecourseFeasible_iff_isIndicatorRecourseFeasible {I J R K : Type*}
    [Fintype R] [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ}
    {mLink1 mLink2 : I → ℝ} {mAngle : R → ℝ} {x : I → ℕ} {k : K}
    {d : PowerFlowDispatch J R}
    (hM1 : ∀ i ∈ floodedSubstations Δ, (Δ i k : ℝ) ≤ mLink1 i)
    (hM2 : ∀ i ∈ floodedSubstations Δ, (x i : ℝ) + 1 / 2 ≤ mLink2 i)
    (hB : ∀ r : R, 0 ≤ G.susceptance r)
    (hMA : ∀ r : R, 2 * Real.pi * G.susceptance r ≤ mAngle r) :
    IsBigMRecourseFeasible G Δ mLink1 mLink2 mAngle x k d ↔
      IsIndicatorRecourseFeasible G x (fun i ↦ (Δ i k : ℝ)) d := by
  rw [isBigMRecourseFeasible_iff, isIndicatorRecourseFeasible_iff,
    isBigMLinkingFeasible_iff_eq_exactBusOp hM1 hM2,
    isBigMDispatchFeasible_iff_isExactDispatchFeasible hB hMA]

/-- Under valid big-M bounds (`W_i`, `min(H_i, W_i) + 1/2`, and `2 * π * B_r` or
`F_r + 2 * π * B_r`), the big-M recourse optimal value coincides with the exact indicator recourse
optimal value. -/
theorem recourseBigMVal_eq_recourseIndicatorVal {I J R K : Type*}
    [Fintype J] [Fintype R] [DecidableEq J] {G : SubstationGrid I J R} {Δ : I → K → ℕ}
    {mLink1 mLink2 : I → ℝ} {mAngle : R → ℝ} {x : I → ℕ} {k : K}
    (hM1 : ∀ i ∈ floodedSubstations Δ, (Δ i k : ℝ) ≤ mLink1 i)
    (hM2 : ∀ i ∈ floodedSubstations Δ, (x i : ℝ) + 1 / 2 ≤ mLink2 i)
    (hB : ∀ r : R, 0 ≤ G.susceptance r)
    (hMA : ∀ r : R, 2 * Real.pi * G.susceptance r ≤ mAngle r) :
    recourseBigMVal G Δ mLink1 mLink2 mAngle x k =
      recourseIndicatorVal G x (fun i ↦ (Δ i k : ℝ)) := by
  rw [recourseBigMVal_def, recourseIndicatorVal_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, (isBigMRecourseFeasible_iff_isIndicatorRecourseFeasible hM1 hM2 hB hMA).mp hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, (isBigMRecourseFeasible_iff_isIndicatorRecourseFeasible hM1 hM2 hB hMA).mpr hd, rfl⟩

/-- The paper's angle big-M choice `F_r + 2 * π * B_r` is always valid for nonnegative thermal
limits and susceptances. -/
theorem two_pi_susceptance_le_thermalLimit_add {I J R : Type*} {G : SubstationGrid I J R}
    (hG : IsValidGrid G) (r : R) :
    2 * Real.pi * G.susceptance r ≤ G.thermalLimit r + 2 * Real.pi * G.susceptance r := by
  linarith [(isValidGrid_iff.mp hG).2.1 r]

/-- Sharpness of `mLink1`: if `mLink1 i < maxFloodHeight Δ i`, then for `x = 0` at the
worst-flood scenario for `i` (when `i` is assigned to a bus `j`), no `busOp` satisfies
`IsBigMLinkingFeasible`. -/
theorem not_isBigMLinkingFeasible_of_lt_maxFloodHeight {I J R K : Type*} [Fintype K] [Nonempty K]
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {mLink1 mLink2 : I → ℝ}
    {j : J} (hj : G.substation j ∈ floodedSubstations Δ)
    (hLt : mLink1 (G.substation j) < (maxFloodHeight Δ (G.substation j) : ℝ)) :
    ∃ k : K, ¬ ∃ busOp : J → ℝ, IsBigMLinkingFeasible G Δ mLink1 mLink2 0 k busOp := by
  obtain ⟨k, hk⟩ := exists_eq_maxFloodHeight Δ (G.substation j)
  refine ⟨k, fun ⟨busOp, hLink⟩ ↦ ?_⟩
  obtain ⟨hBin, hL1, _, _⟩ := isBigMLinkingFeasible_iff.mp hLink
  have h1 := hL1 j hj
  have hPos : 0 < maxFloodHeight Δ (G.substation j) :=
    mem_floodedSubstations_iff_pos_maxFloodHeight.mp hj
  rw [Pi.zero_apply, Nat.cast_zero, sub_zero, hk] at h1
  rcases hBin j with h0 | hOne
  · rw [h0, sub_zero, one_mul] at h1
    linarith
  · rw [hOne, sub_self, zero_mul] at h1
    have hPosR : (0 : ℝ) < (maxFloodHeight Δ (G.substation j) : ℝ) := Nat.cast_pos.mpr hPos
    linarith

/-- Sharpness of `mLink2`: if `Δ i k₀ = 0` in some dry scenario and `mLink2 i < H' + 1 / 2`, then
at hardening height `x i = H'` no `busOp` satisfies `IsBigMLinkingFeasible`. -/
theorem not_isBigMLinkingFeasible_of_lt_hardening_add_half {I J R K : Type*}
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {mLink1 mLink2 : I → ℝ}
    {j : J} (hj : G.substation j ∈ floodedSubstations Δ)
    {k₀ : K} (hk₀ : Δ (G.substation j) k₀ = 0)
    (x : I → ℕ) (hLt : mLink2 (G.substation j) < (x (G.substation j) : ℝ) + 1 / 2) :
    ¬ ∃ busOp : J → ℝ, IsBigMLinkingFeasible G Δ mLink1 mLink2 x k₀ busOp := by
  rintro ⟨busOp, hLink⟩
  obtain ⟨hBin, _, hL2, _⟩ := isBigMLinkingFeasible_iff.mp hLink
  have h2 := hL2 j hj
  rw [hk₀, Nat.cast_zero, zero_sub] at h2
  rcases hBin j with h0 | h1
  · rw [h0] at h2
    have hx : (0 : ℝ) ≤ (x (G.substation j) : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [h1] at h2
    linarith

/-- Tightened first-stage plan capping hardening height at `min (plan.height i)
(maxFloodHeight Δ i)`. -/
def tightenHardeningPlan {I K : Type*} [Fintype K] (Δ : I → K → ℕ)
    (plan : HardeningPlan I) : HardeningPlan I where
  choose := plan.choose
  height := fun i ↦ min (plan.height i) (maxFloodHeight Δ i)

@[simp, grind =] lemma tightenHardeningPlan_choose {I K : Type*} [Fintype K]
    (Δ : I → K → ℕ) (plan : HardeningPlan I) (i : I) :
    (tightenHardeningPlan Δ plan).choose i = plan.choose i := by rfl

@[simp, grind =] lemma tightenHardeningPlan_height {I K : Type*} [Fintype K]
    (Δ : I → K → ℕ) (plan : HardeningPlan I) (i : I) :
    (tightenHardeningPlan Δ plan).height i = min (plan.height i) (maxFloodHeight Δ i) := by rfl

/-- Tightening a feasible plan maps it into the tightened grid's unbudgeted feasible set. -/
theorem tightenHardeningPlan_isUnbudgetedHardening {I J R K : Type*} [Fintype K]
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {plan : HardeningPlan I}
    (hp : IsUnbudgetedHardening G Δ plan) :
    IsUnbudgetedHardening (tightenGrid G Δ) Δ (tightenHardeningPlan Δ plan) := by
  rw [isUnbudgetedHardening_iff]
  refine ⟨fun i hi ↦ ⟨((isUnbudgetedHardening_iff.mp hp).1 i hi).1, ?_⟩, fun i hi ↦ ?_⟩
  · simp [((isUnbudgetedHardening_iff.mp hp).1 i hi).2]
  · obtain ⟨hBin, hLe⟩ := (isUnbudgetedHardening_iff.mp hp).2 i hi
    refine ⟨hBin, ?_⟩
    rw [tightenHardeningPlan_choose, tightenHardeningPlan_height, tightenGrid_maxHardening]
    rcases hBin with h0 | h1
    · rw [h0, mul_zero] at hLe ⊢
      have hz : plan.height i = 0 := by simpa using hLe
      simp [hz]
    · rw [h1, mul_one] at hLe ⊢
      exact Nat.cast_le.mpr (min_le_min_right _ (Nat.cast_le.mp hLe))

/-- Tightening a plan does not increase its hardening cost when variable costs are nonnegative. -/
theorem hardeningCost_tightenHardeningPlan_le {I J R K : Type*} [Fintype I] [Fintype K]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (Δ : I → K → ℕ) (plan : HardeningPlan I) :
    hardeningCost (tightenGrid G Δ) Δ (tightenHardeningPlan Δ plan) ≤
      hardeningCost G Δ plan := by
  rw [hardeningCost_def, hardeningCost_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hv : 0 ≤ G.varCost i := ((isValidGrid_iff.mp hG).2.2.2.2 i).2
  have hmin : ((tightenHardeningPlan Δ plan).height i : ℝ) ≤ (plan.height i : ℝ) :=
    Nat.cast_le.mpr (min_le_left _ _)
  have hf : (tightenGrid G Δ).fixedCost i = G.fixedCost i := by rfl
  have hv' : (tightenGrid G Δ).varCost i = G.varCost i := by rfl
  rw [hf, hv', tightenHardeningPlan_choose]
  linarith [mul_le_mul_of_nonneg_left hmin hv]

/-- Tightening a plan preserves its bus operational indicators in every scenario `k : K`. -/
theorem exactBusOp_tightenHardeningPlan {I J R K : Type*} [Fintype K]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (plan : HardeningPlan I) (k : K) :
    exactBusOp G (fun i ↦ (Δ i k : ℝ)) (tightenHardeningPlan Δ plan).height =
      exactBusOp G (fun i ↦ (Δ i k : ℝ)) plan.height := by
  ext j
  by_cases hLe : Δ (G.substation j) k ≤ plan.height (G.substation j)
  · have hLeT : Δ (G.substation j) k ≤ (tightenHardeningPlan Δ plan).height (G.substation j) :=
      le_min hLe (le_maxFloodHeight Δ (G.substation j) k)
    have h1 := exactBusOp_eq_one_of_le (G := G) (δ := fun i ↦ (Δ i k : ℝ)) (Nat.cast_le.mpr hLeT)
    have h2 := exactBusOp_eq_one_of_le (G := G) (δ := fun i ↦ (Δ i k : ℝ)) (Nat.cast_le.mpr hLe)
    exact h1.trans h2.symm
  · have hLt : (plan.height (G.substation j) : ℝ) < (Δ (G.substation j) k : ℝ) :=
      Nat.cast_lt.mpr (Nat.lt_of_not_ge hLe)
    have hLtT : ((tightenHardeningPlan Δ plan).height (G.substation j) : ℝ) <
        (Δ (G.substation j) k : ℝ) :=
      lt_of_le_of_lt (Nat.cast_le.mpr (min_le_left _ _)) hLt
    have h1 := exactBusOp_eq_zero_of_lt (G := G) (δ := fun i ↦ (Δ i k : ℝ)) hLtT
    have h2 := exactBusOp_eq_zero_of_lt (G := G) (δ := fun i ↦ (Δ i k : ℝ)) hLt
    exact h1.trans h2.symm

/-- Tightening a plan preserves exact indicator recourse value in every scenario `k : K`. -/
theorem recourseIndicatorVal_tightenHardeningPlan {I J R K : Type*}
    [Fintype J] [Fintype R] [Fintype K] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (plan : HardeningPlan I) (k : K) :
    recourseIndicatorVal (tightenGrid G Δ) (tightenHardeningPlan Δ plan).height
        (fun i ↦ (Δ i k : ℝ)) =
      recourseIndicatorVal G plan.height (fun i ↦ (Δ i k : ℝ)) := by
  rw [recourseIndicatorVal_def, recourseIndicatorVal_def]
  have hOp := exactBusOp_tightenHardeningPlan G Δ plan k
  have hSet : {d | IsIndicatorRecourseFeasible (tightenGrid G Δ)
      (tightenHardeningPlan Δ plan).height (fun i ↦ (Δ i k : ℝ)) d} =
      {d | IsIndicatorRecourseFeasible G plan.height (fun i ↦ (Δ i k : ℝ)) d} := by
    ext d
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isIndicatorRecourseFeasible_tightenGrid_iff,
      isIndicatorRecourseFeasible_iff, isIndicatorRecourseFeasible_iff, hOp]
  rw [hSet]
  simp only [totalLoadShed_tightenGrid]

end BigMEquivalence

section CompleteRecourseAndAttainment

/-- Under `IsValidGrid G`, the zero-flow full-load-shed dispatch with `busOp = exactBusOp G δ x`
is feasible for the exact indicator recourse problem. -/
theorem zeroFlowDispatch_isIndicatorRecourseFeasible {I J R : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (x : I → ℕ) (δ : I → ℝ) :
    IsIndicatorRecourseFeasible G x δ (zeroFlowDispatch (exactBusOp G δ x)) := by
  obtain ⟨hLoad, hTherm, _, _, _⟩ := isValidGrid_iff.mp hG
  have hz0 : ∀ j : J, 0 ≤ exactBusOp G δ x j := fun j ↦ by
    rcases exactBusOp_isBinary G δ x j with h0 | h1 <;> linarith
  refine isIndicatorRecourseFeasible_iff.mpr ⟨fun _ ↦ by simp, isExactDispatchFeasible_iff.mpr ?_⟩
  refine ⟨isBaseDispatchFeasible_iff.mpr ?_, fun j ↦ ?_, fun _ _ _ ↦ by simp⟩
  · refine ⟨fun j ↦ by rw [zeroFlowDispatch_busOp]; exact exactBusOp_isBinary G δ x j,
      fun _ ↦ Or.inl (by simp), fun _ ↦ by simp, fun _ ↦ by simp, fun j ↦ by simp [hz0 j],
      fun _ ↦ by simp, fun r ↦ ?_, fun r ↦ ?_, fun _ ↦ by simp,
      fun _ ↦ by simp [Real.pi_pos.le], by simp⟩
    · have hp := mul_nonneg (hz0 (G.fromBus r)) (hTherm r)
      rw [zeroFlowDispatch_branchFlow, zeroFlowDispatch_busOp]
      exact ⟨neg_nonpos.mpr hp, hp⟩
    · have hp := mul_nonneg (hz0 (G.toBus r)) (hTherm r)
      rw [zeroFlowDispatch_branchFlow, zeroFlowDispatch_busOp]
      exact ⟨neg_nonpos.mpr hp, hp⟩
  · rw [zeroFlowDispatch_loadServed, zeroFlowDispatch_busOp]
    exact mul_nonneg (hz0 j) (hLoad j)

/-- Relatively complete recourse for the big-M second-stage problem. -/
theorem relatively_complete_recourse_bigM {I J R K : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) {Δ : I → K → ℕ}
    {mLink1 mLink2 : I → ℝ} {mAngle : R → ℝ} {x : I → ℕ} {k : K}
    (hM1 : ∀ i ∈ floodedSubstations Δ, (Δ i k : ℝ) ≤ mLink1 i)
    (hM2 : ∀ i ∈ floodedSubstations Δ, (x i : ℝ) + 1 / 2 ≤ mLink2 i)
    (hMA : ∀ r : R, 2 * Real.pi * G.susceptance r ≤ mAngle r) :
    ∃ d : PowerFlowDispatch J R, IsBigMRecourseFeasible G Δ mLink1 mLink2 mAngle x k d :=
  ⟨zeroFlowDispatch (exactBusOp G (fun i ↦ (Δ i k : ℝ)) x),
    (isBigMRecourseFeasible_iff_isIndicatorRecourseFeasible hM1 hM2
      (isValidGrid_iff.mp hG).2.2.1 hMA).mpr
      (zeroFlowDispatch_isIndicatorRecourseFeasible hG x _)⟩

/-- Every feasible exact dispatch has nonnegative load shed `0 ≤ totalLoadShed G d`. -/
theorem totalLoadShed_nonneg_of_isExact {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) {d : PowerFlowDispatch J R}
    (hExact : IsExactDispatchFeasible G d) : 0 ≤ totalLoadShed G d := by
  obtain ⟨hBase, hLoad, _⟩ := isExactDispatchFeasible_iff.mp hExact
  have hBin := (isBaseDispatchFeasible_iff.mp hBase).1
  rw [totalLoadShed_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hzj : d.busOp j ≤ 1 := by rcases hBin j with h0 | h1 <;> linarith
  have hS : d.loadServed j ≤ G.load j :=
    (hLoad j).trans (mul_le_of_le_one_left ((isValidGrid_iff.mp hG).1 j) hzj)
  linarith

/-- The feasible load-shed image for `IsIndicatorRecourseFeasible` is bounded below by `0`. -/
theorem bddBelow_totalLoadShed_indicator {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (x : I → ℕ) (δ : I → ℝ) :
    BddBelow (totalLoadShed G '' {d | IsIndicatorRecourseFeasible G x δ d}) :=
  ⟨0, fun _ ⟨_, hd, hEq⟩ ↦
    hEq ▸ totalLoadShed_nonneg_of_isExact hG (isIndicatorRecourseFeasible_iff.mp hd).2⟩

/-- Nonnegativity of `recourseIndicatorVal G x δ`. -/
theorem recourseIndicatorVal_nonneg {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (x : I → ℕ) (δ : I → ℝ) :
    0 ≤ recourseIndicatorVal G x δ := by
  rw [recourseIndicatorVal_def]
  refine le_csInf ⟨_, ⟨zeroFlowDispatch (exactBusOp G δ x),
    zeroFlowDispatch_isIndicatorRecourseFeasible hG x δ, rfl⟩⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  exact totalLoadShed_nonneg_of_isExact hG (isIndicatorRecourseFeasible_iff.mp hd).2

/-- Upper bound `recourseIndicatorVal G x δ ≤ ∑ j, G.load j` from relatively complete recourse. -/
theorem recourseIndicatorVal_le_sum_load {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (x : I → ℕ) (δ : I → ℝ) :
    recourseIndicatorVal G x δ ≤ ∑ j : J, G.load j := by
  rw [recourseIndicatorVal_def]
  calc
    sInf (totalLoadShed G '' {d | IsIndicatorRecourseFeasible G x δ d})
        ≤ totalLoadShed G (zeroFlowDispatch (exactBusOp G δ x)) :=
          csInf_le (bddBelow_totalLoadShed_indicator hG x δ)
            ⟨zeroFlowDispatch (exactBusOp G δ x),
              zeroFlowDispatch_isIndicatorRecourseFeasible hG x δ, rfl⟩
    _ = ∑ j : J, G.load j := totalLoadShed_zeroFlowDispatch G _

private def mkBranchDispatch {J R : Type*} (z u : J → ℝ)
    (v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ)) : PowerFlowDispatch J R :=
  ⟨z, v.1, v.2.1, u, v.2.2.1, v.2.2.2⟩

private lemma continuous_finset_sum_fn {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := funext fun x ↦ Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isClosed_branchFeas {I J R : Type*} [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (x : I → ℕ) (δ : I → ℝ)
    (box : Set ((J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ))) (hBox : IsClosed box)
    (ub : J → Bool) :
    IsClosed {v | v ∈ box ∧
      IsIndicatorRecourseFeasible G x δ
        (mkBranchDispatch (exactBusOp G δ x) (fun j ↦ if ub j then 1 else 0) v)} := by
  let z : J → ℝ := exactBusOp G δ x
  let u : J → ℝ := fun j ↦ if ub j then 1 else 0
  have cS : ∀ j, Continuous (fun v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) ↦ v.1 j) :=
    fun j ↦ (continuous_apply j).comp continuous_fst
  have cG : ∀ j, Continuous (fun v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) ↦ v.2.1 j) :=
    fun j ↦ (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have cA : ∀ j, Continuous (fun v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) ↦ v.2.2.1 j) :=
    fun j ↦ (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have cE : ∀ r, Continuous (fun v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) ↦ v.2.2.2 r) :=
    fun r ↦ (continuous_apply r).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hBinZ : ∀ j, IsBinary (z j) := exactBusOp_isBinary G δ x
  have hBinU : ∀ j, IsBinary (u j) := fun j ↦ by
    by_cases hb : ub j
    · exact Or.inr (by simp [u, hb])
    · exact Or.inl (by simp [u, hb])
  have h1 : IsClosed {v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) |
      (∀ j, 0 ≤ v.1 j) ∧ (∀ j, 0 ≤ v.2.1 j)} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (cS j)).inter
      (isClosed_iInter fun j ↦ isClosed_le continuous_const (cG j))
  have h2 : IsClosed {v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) |
      (∀ j, u j ≤ z j) ∧ (∀ j, u j * G.genMin j ≤ v.2.1 j ∧ v.2.1 j ≤ u j * G.genMax j)} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun _ ↦ isClosed_const).inter
      (isClosed_iInter fun j ↦ (isClosed_le continuous_const (cG j)).inter
        (isClosed_le (cG j) continuous_const))
  have h3 : IsClosed {v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) |
      (∀ r, -(z (G.fromBus r) * G.thermalLimit r) ≤ v.2.2.2 r ∧
        v.2.2.2 r ≤ z (G.fromBus r) * G.thermalLimit r) ∧
      (∀ r, -(z (G.toBus r) * G.thermalLimit r) ≤ v.2.2.2 r ∧
        v.2.2.2 r ≤ z (G.toBus r) * G.thermalLimit r)} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun r ↦ (isClosed_le continuous_const (cE r)).inter
      (isClosed_le (cE r) continuous_const)).inter
      (isClosed_iInter fun r ↦ (isClosed_le continuous_const (cE r)).inter
        (isClosed_le (cE r) continuous_const))
  have h4 : IsClosed {v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) |
      ∀ j, (∑ r ∈ Finset.univ.filter (fun r ↦ G.fromBus r = j), v.2.2.2 r) -
        (∑ r ∈ Finset.univ.filter (fun r ↦ G.toBus r = j), v.2.2.2 r) = v.2.1 j - v.1 j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_eq
      ((continuous_finset_sum_fn _ _ fun r _ ↦ cE r).sub
        (continuous_finset_sum_fn _ _ fun r _ ↦ cE r))
      ((cG j).sub (cS j))
  have h5 : IsClosed {v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) |
      (∀ j, -Real.pi ≤ v.2.2.1 j ∧ v.2.2.1 j ≤ Real.pi) ∧ v.2.2.1 G.slackBus = 0} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j ↦ (isClosed_le continuous_const (cA j)).inter
      (isClosed_le (cA j) continuous_const)).inter (isClosed_eq (cA G.slackBus) continuous_const)
  have h6 : IsClosed {v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) |
      (∀ j, v.1 j ≤ z j * G.load j) ∧
      (∀ r, z (G.fromBus r) = 1 → z (G.toBus r) = 1 →
        G.susceptance r * (v.2.2.1 (G.fromBus r) - v.2.2.1 (G.toBus r)) = v.2.2.2 r)} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j ↦ isClosed_le (cS j) continuous_const).inter
      (isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_const.mul ((cA _).sub (cA _))) (cE r))
  have hEq : {v | v ∈ box ∧
      IsIndicatorRecourseFeasible G x δ (mkBranchDispatch z u v)} =
      box ∩ ({v | (∀ j, 0 ≤ v.1 j) ∧ (∀ j, 0 ≤ v.2.1 j)} ∩
        ({v | (∀ j, u j ≤ z j) ∧ (∀ j, u j * G.genMin j ≤ v.2.1 j ∧ v.2.1 j ≤ u j * G.genMax j)} ∩
        ({v | (∀ r, -(z (G.fromBus r) * G.thermalLimit r) ≤ v.2.2.2 r ∧
            v.2.2.2 r ≤ z (G.fromBus r) * G.thermalLimit r) ∧
          (∀ r, -(z (G.toBus r) * G.thermalLimit r) ≤ v.2.2.2 r ∧
            v.2.2.2 r ≤ z (G.toBus r) * G.thermalLimit r)} ∩
        ({v | ∀ j, (∑ r ∈ Finset.univ.filter (fun r ↦ G.fromBus r = j), v.2.2.2 r) -
            (∑ r ∈ Finset.univ.filter (fun r ↦ G.toBus r = j), v.2.2.2 r) = v.2.1 j - v.1 j} ∩
        ({v | (∀ j, -Real.pi ≤ v.2.2.1 j ∧ v.2.2.1 j ≤ Real.pi) ∧ v.2.2.1 G.slackBus = 0} ∩
        {v | (∀ j, v.1 j ≤ z j * G.load j) ∧
          (∀ r, z (G.fromBus r) = 1 → z (G.toBus r) = 1 →
            G.susceptance r * (v.2.2.1 (G.fromBus r) - v.2.2.1 (G.toBus r)) = v.2.2.2 r)}))))) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isIndicatorRecourseFeasible_iff,
      isExactDispatchFeasible_iff, isBaseDispatchFeasible_iff, mkBranchDispatch]
    tauto
  rw [hEq]
  exact hBox.inter (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6)))))

/-- Second-stage attainment: for every valid grid `G`, hardening vector `x`, and flood profile
`δ`, there exists an optimal feasible dispatch attaining `recourseIndicatorVal G x δ`. -/
theorem exists_optimal_recourseIndicator {I J R : Type*} [Fintype J] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (x : I → ℕ) (δ : I → ℝ) :
    ∃ dStar : PowerFlowDispatch J R,
      IsIndicatorRecourseFeasible G x δ dStar ∧
        totalLoadShed G dStar = recourseIndicatorVal G x δ := by
  classical
  let z : J → ℝ := exactBusOp G δ x
  let box : Set ((J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ)) :=
    (Set.pi Set.univ fun j ↦ Set.Icc 0 (G.load j)) ×ˢ
      ((Set.pi Set.univ fun j ↦ Set.Icc 0 (G.genMax j)) ×ˢ
      ((Set.pi Set.univ fun _ ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      (Set.pi Set.univ fun r ↦ Set.Icc (-G.thermalLimit r) (G.thermalLimit r))))
  have hBoxCompact : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
  let branchFeas : (J → Bool) → Set ((J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ)) :=
    fun ub ↦ {v | v ∈ box ∧
      IsIndicatorRecourseFeasible G x δ (mkBranchDispatch z (fun j ↦ if ub j then 1 else 0) v)}
  have hObjCont : Continuous (fun v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) ↦
      ∑ j : J, (G.load j - v.1 j)) :=
    continuous_finset_sum_fn _ _ fun j _ ↦
      continuous_const.sub ((continuous_apply j).comp continuous_fst)
  let nonemptyBranches : Finset (J → Bool) :=
    Finset.univ.filter fun ub ↦ (branchFeas ub).Nonempty
  have hZeroMem : (fun _ : J ↦ false) ∈ nonemptyBranches := by
    simp only [nonemptyBranches, Finset.mem_filter, Finset.mem_univ, true_and]
    let v0 : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) := (0, 0, 0, 0)
    refine ⟨v0, ?_, ?_⟩
    · have ⟨hL, hT, _, hGen, _⟩ := isValidGrid_iff.mp hG
      refine ⟨fun j _ ↦ ⟨le_rfl, hL j⟩, fun j _ ↦ ⟨le_rfl, (hGen j).1.trans (hGen j).2⟩,
        fun j _ ↦ ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩,
        fun r _ ↦ ⟨neg_nonpos.mpr (hT r), hT r⟩⟩
    · have hEqZ : mkBranchDispatch z (fun j ↦ if (fun _ : J ↦ false) j then 1 else 0) v0 =
          zeroFlowDispatch z := by
        ext j <;> simp [mkBranchDispatch, v0, zeroFlowDispatch_busOp, zeroFlowDispatch_loadServed,
          zeroFlowDispatch_genPower, zeroFlowDispatch_genCommit, zeroFlowDispatch_angle,
          zeroFlowDispatch_branchFlow]
      rw [hEqZ]
      exact zeroFlowDispatch_isIndicatorRecourseFeasible hG x δ
  have hBranchMin : ∀ ub ∈ nonemptyBranches, ∃ v, v ∈ branchFeas ub ∧
      IsMinOn (fun v ↦ ∑ j : J, (G.load j - v.1 j)) (branchFeas ub) v := by
    intro ub hub
    have hComp : IsCompact (branchFeas ub) :=
      hBoxCompact.of_isClosed_subset (isClosed_branchFeas G x δ box hBoxCompact.isClosed ub)
        (fun _ hv ↦ hv.1)
    exact hComp.exists_isMinOn (Finset.mem_filter.mp hub).2 hObjCont.continuousOn
  choose vMin hvMinMem hvMin using hBranchMin
  let objBranch : (ub : J → Bool) → ℝ := fun ub ↦
    if h : ub ∈ nonemptyBranches then ∑ j : J, (G.load j - (vMin ub h).1 j) else 0
  obtain ⟨ubStar, hubStar, hLeast⟩ := nonemptyBranches.exists_min_image objBranch
    ⟨fun _ ↦ false, hZeroMem⟩
  let dStar := mkBranchDispatch z (fun j ↦ if ubStar j then 1 else 0) (vMin ubStar hubStar)
  have hdStarFeas : IsIndicatorRecourseFeasible G x δ dStar := (hvMinMem ubStar hubStar).2
  refine ⟨dStar, hdStarFeas, le_antisymm ?_ ?_⟩
  · rw [recourseIndicatorVal_def]
    refine le_csInf ⟨_, ⟨dStar, hdStarFeas, rfl⟩⟩ ?_
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨hdOp, hdExact⟩ := isIndicatorRecourseFeasible_iff.mp hd
    obtain ⟨hdBase, hLoad, _⟩ := isExactDispatchFeasible_iff.mp hdExact
    obtain ⟨hBinZ, hBinU, hs0, hg0, _, hGenB, hFrom, _, _, hAng, _⟩ :=
      isBaseDispatchFeasible_iff.mp hdBase
    let ub : J → Bool := fun j ↦ decide (d.genCommit j = 1)
    let v : (J → ℝ) × (J → ℝ) × (J → ℝ) × (R → ℝ) :=
      (d.loadServed, d.genPower, d.angle, d.branchFlow)
    have huEq : (fun j ↦ if ub j then (1 : ℝ) else 0) = d.genCommit := by
      ext j
      rcases hBinU j with h0 | h1
      · simp [ub, h0]
      · simp [ub, h1]
    have hMkEq : mkBranchDispatch z (fun j ↦ if ub j then 1 else 0) v = d := by
      ext j <;> simp [mkBranchDispatch, huEq, v, hdOp, z]
    have hvBox : v ∈ box := by
      have ⟨hL, hT, _, hGen, _⟩ := isValidGrid_iff.mp hG
      refine ⟨fun j _ ↦ ⟨hs0 j, ?_⟩, fun j _ ↦ ⟨hg0 j, ?_⟩, fun j _ ↦ hAng j, fun r _ ↦ ?_⟩
      · have hzj : d.busOp j ≤ 1 := by rcases hBinZ j with h0 | h1 <;> linarith
        exact (hLoad j).trans (mul_le_of_le_one_left (hL j) hzj)
      · have huj : d.genCommit j ≤ 1 := by rcases hBinU j with h0 | h1 <;> linarith
        exact (hGenB j).2.trans (mul_le_of_le_one_left ((hGen j).1.trans (hGen j).2) huj)
      · have hzf : d.busOp (G.fromBus r) ≤ 1 := by
          rcases hBinZ (G.fromBus r) with h0 | h1 <;> linarith
        have hBd := mul_le_of_le_one_left (hT r) hzf
        exact ⟨by linarith [(hFrom r).1], (hFrom r).2.trans hBd⟩
    have hvBranch : v ∈ branchFeas ub := ⟨hvBox, by simpa [hMkEq] using hd⟩
    have hubMem : ub ∈ nonemptyBranches := by
      simp only [nonemptyBranches, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hvBranch⟩
    have hStep1 := hLeast ub hubMem
    have hStep2 := isMinOn_iff.mp (hvMin ub hubMem) v hvBranch
    simp only [objBranch, hubStar, hubMem, ↓reduceDIte] at hStep1
    simpa [totalLoadShed_def, dStar, mkBranchDispatch, v] using hStep1.trans hStep2
  · rw [recourseIndicatorVal_def]
    exact csInf_le (bddBelow_totalLoadShed_indicator hG x δ) ⟨dStar, hdStarFeas, rfl⟩

/-- Any dispatch satisfying `IsBaseDispatchFeasible` at a flooded bus `busOp j = 0` must have
zero load served at `j`. -/
theorem loadServed_eq_zero_of_busOp_eq_zero {I J R : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} {d : PowerFlowDispatch J R}
    (hBase : IsBaseDispatchFeasible G d) {j : J} (hz : d.busOp j = 0) :
    d.loadServed j = 0 := by
  obtain ⟨_, hBinU, _, hg0, hCommit, hGen, hFrom, hTo, hBal, _, _⟩ :=
    isBaseDispatchFeasible_iff.mp hBase
  have hu0 : d.genCommit j ≤ 0 := (hCommit j).trans_eq hz
  have hgp : d.genPower j = 0 := by
    have h1 := (hGen j).1
    have h2 := (hGen j).2
    have h0 := hg0 j
    rcases hBinU j with hu | hu
    · rw [hu, zero_mul] at h2; linarith
    · linarith
  have hOut : ∑ r ∈ Finset.univ.filter (fun r ↦ G.fromBus r = j), d.branchFlow r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : G.fromBus r = j := (Finset.mem_filter.mp hr).2
    have hFr := hFrom r
    rw [hrj, hz, zero_mul, neg_zero] at hFr
    linarith
  have hIn : ∑ r ∈ Finset.univ.filter (fun r ↦ G.toBus r = j), d.branchFlow r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : G.toBus r = j := (Finset.mem_filter.mp hr).2
    have hTr := hTo r
    rw [hrj, hz, zero_mul, neg_zero] at hTr
    linarith
  have hj := hBal j
  rw [hOut, hIn, sub_zero, hgp, zero_sub] at hj
  linarith

/-- Modified second-stage feasibility forcing full demand satisfaction `s_j = D_j` in place of
`s_j ≤ z_j * D_j`, used to determine the minimum zero-load-shed budget. -/
def IsZeroShedDispatchFeasible {I J R : Type*} [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (d : PowerFlowDispatch J R) : Prop :=
  IsBaseDispatchFeasible G d ∧
    (∀ j : J, d.loadServed j = G.load j) ∧
    (∀ r : R, d.busOp (G.fromBus r) = 1 → d.busOp (G.toBus r) = 1 →
      G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) = d.branchFlow r)

@[simp, grind =] lemma isZeroShedDispatchFeasible_iff {I J R : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} {d : PowerFlowDispatch J R} :
    IsZeroShedDispatchFeasible G d ↔
      IsBaseDispatchFeasible G d ∧
        (∀ j : J, d.loadServed j = G.load j) ∧
        (∀ r : R, d.busOp (G.fromBus r) = 1 → d.busOp (G.toBus r) = 1 →
          G.susceptance r * (d.angle (G.fromBus r) - d.angle (G.toBus r)) = d.branchFlow r) := by
  exact Iff.rfl

/-- A hardening plan `plan` can achieve zero load shed across all scenarios `k : K`. -/
def IsZeroShedPlan {I J R K : Type*} [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) (plan : HardeningPlan I) : Prop :=
  IsUnbudgetedHardening G Δ plan ∧
    ∀ k : K, ∃ d : PowerFlowDispatch J R,
      (∀ j : J, d.busOp j = exactBusOp G (fun i ↦ (Δ i k : ℝ)) plan.height j) ∧
        IsZeroShedDispatchFeasible G d

@[simp, grind =] lemma isZeroShedPlan_iff {I J R K : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} {Δ : I → K → ℕ} {plan : HardeningPlan I} :
    IsZeroShedPlan G Δ plan ↔
      IsUnbudgetedHardening G Δ plan ∧
        ∀ k : K, ∃ d : PowerFlowDispatch J R,
          (∀ j : J, d.busOp j = exactBusOp G (fun i ↦ (Δ i k : ℝ)) plan.height j) ∧
            IsZeroShedDispatchFeasible G d := by exact Iff.rfl

/-- Minimum substation-hardening budget required to guarantee zero load shed across all
scenarios. -/
noncomputable def minZeroShedBudget {I J R K : Type*} [Fintype I] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) : ℝ :=
  sInf (hardeningCost G Δ '' {plan | IsZeroShedPlan G Δ plan})

lemma minZeroShedBudget_def {I J R K : Type*} [Fintype I] [Fintype R] [DecidableEq J]
    (G : SubstationGrid I J R) (Δ : I → K → ℕ) :
    minZeroShedBudget G Δ = sInf (hardeningCost G Δ '' {plan | IsZeroShedPlan G Δ plan}) :=
  by rfl

/-- Equivalence between `IsZeroShedDispatchFeasible` (replacing `s_j ≤ z_j * D_j` with `s_j = D_j`)
and `IsExactDispatchFeasible G d ∧ ∀ j, d.loadServed j = G.load j`. -/
theorem isZeroShedDispatchFeasible_iff_exact_fullLoad {I J R : Type*} [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} {d : PowerFlowDispatch J R} :
    IsZeroShedDispatchFeasible G d ↔
      IsExactDispatchFeasible G d ∧ ∀ j : J, d.loadServed j = G.load j := by
  constructor
  · intro hZ
    obtain ⟨hBase, hFull, hOhm⟩ := isZeroShedDispatchFeasible_iff.mp hZ
    refine ⟨isExactDispatchFeasible_iff.mpr ⟨hBase, fun j ↦ ?_, hOhm⟩, hFull⟩
    rcases (isBaseDispatchFeasible_iff.mp hBase).1 j with h0 | h1
    · have hs0 := loadServed_eq_zero_of_busOp_eq_zero hBase h0
      rw [h0, zero_mul, hs0]
    · rw [h1, one_mul, hFull j]
  · rintro ⟨hExact, hFull⟩
    obtain ⟨hBase, _, hOhm⟩ := isExactDispatchFeasible_iff.mp hExact
    exact isZeroShedDispatchFeasible_iff.mpr ⟨hBase, hFull, hOhm⟩

/-- For a valid grid, `recourseIndicatorVal G x δ = 0` iff some exact indicator dispatch
satisfies full demand (`s_j = D_j` for all `j`). -/
theorem recourseIndicatorVal_eq_zero_iff_exists_zeroShed {I J R : Type*}
    [Fintype J] [Fintype R] [DecidableEq J]
    {G : SubstationGrid I J R} (hG : IsValidGrid G) (x : I → ℕ) (δ : I → ℝ) :
    recourseIndicatorVal G x δ = 0 ↔
      ∃ d : PowerFlowDispatch J R,
        (∀ j : J, d.busOp j = exactBusOp G δ x j) ∧ IsZeroShedDispatchFeasible G d := by
  constructor
  · intro hZero
    obtain ⟨dStar, hdFeas, hdVal⟩ := exists_optimal_recourseIndicator hG x δ
    obtain ⟨hdOp, hdExact⟩ := isIndicatorRecourseFeasible_iff.mp hdFeas
    obtain ⟨hdBase, hdLoad, _⟩ := isExactDispatchFeasible_iff.mp hdExact
    have hSum : ∑ j : J, (G.load j - dStar.loadServed j) = 0 := by
      simpa [totalLoadShed_def, hZero] using hdVal
    have hTermNonneg : ∀ j ∈ (Finset.univ : Finset J), 0 ≤ G.load j - dStar.loadServed j := by
      intro j _
      have hBin := (isBaseDispatchFeasible_iff.mp hdBase).1 j
      have hzj : dStar.busOp j ≤ 1 := by
        rcases hBin with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]
      have hD := (isValidGrid_iff.mp hG).1 j
      linarith [hdLoad j, mul_le_of_le_one_left hD hzj]
    have hFull : ∀ j : J, dStar.loadServed j = G.load j := by
      have hEq := (Finset.sum_eq_zero_iff_of_nonneg hTermNonneg).mp hSum
      intro j
      linarith [hEq j (Finset.mem_univ j)]
    exact ⟨dStar, hdOp, isZeroShedDispatchFeasible_iff_exact_fullLoad.mpr ⟨hdExact, hFull⟩⟩
  · rintro ⟨d, hOp, hZ⟩
    obtain ⟨hExact, hFull⟩ := isZeroShedDispatchFeasible_iff_exact_fullLoad.mp hZ
    have hFeas : IsIndicatorRecourseFeasible G x δ d :=
      isIndicatorRecourseFeasible_iff.mpr ⟨hOp, hExact⟩
    have hShed : totalLoadShed G d = 0 := by
      simp [totalLoadShed_def, hFull]
    refine le_antisymm ?_ (recourseIndicatorVal_nonneg hG x δ)
    rw [recourseIndicatorVal_def, ← hShed]
    exact csInf_le (bddBelow_totalLoadShed_indicator hG x δ) ⟨d, hFeas, rfl⟩

end CompleteRecourseAndAttainment

end Papers.arxiv_2302_10408
