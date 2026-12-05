module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Pourghorban, Dipankar Maity, "Target
   Defense against Periodically Arriving Intruders", arXiv:2303.05577v1,
   https://arxiv.org/abs/2303.05577v1. Original paper copyright (c) 2023 Arman Pourghorban and
   Dipankar Maity, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05577.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target Defense against Periodically Arriving Intruders: Defender Strategies

Formalization of Section IV (`sec:GameAnalysis`) and Section VI strategy comparisons of
Pourghorban and Maity (`arXiv:2303.05577`):
* **Engagement optimization (`eq:optimization`)**: `engagementFeasible`, `engagementTimes`,
  and `earliestEngagementTime`.
* **Weighted distance prioritization (`Algorithm 1`, `Algorithm 2`)**: `weightedScore`,
  `capturableSubset`, `weightedTarget`, `earliestBreachTarget` (`w = 1`), `nearestAgentTarget`
  (`w = 0`), `radialInwardDir`, and Section IV Remark 1 fallback-mode coincidence
  (`weightedTarget_eq_none_of_not_capturable`).
* **Initial arrival non-detection (`sec:ProbFormulation`, `eq:Asm`)**:
  `rhoA_le_dist_of_norm_le_captureRadius`.
* **Witnesses & source discrepancy**: `stdSimParams_engagementFeasible_witness`,
  `stdSimParams_strategy_selection_witness`, `weightedScore_zero_not_earliestBreach`, and
  `weightedScore_one_not_nearestAgent`.

## Source correspondence

* `main.tex`, Section II (`main.tex:231`), Section IV
  (`sec:GameAnalysis`, `eq:optimization`, Remark 1 `main.tex:540-541`, Algorithms `euclid` and
  `algorithm3`, Remark 2 `main.tex:634-636`), and Section VI (`main.tex:964, 971, 1001`).

## Formalization notes

* Section VI (`main.tex`, lines 964, 971, 1001) identifies `w = 0` with Earliest Breach and `w = 1`
  with Nearest Agent, reversing the formula `dist_n = w ‖x_A‖ + (1 - w) ‖x_A - x_D‖` in
  Algorithm 2 (`main.tex`, line 601). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2303_05577

open EuclideanGeometry

public section

/-- Under `StandingAssumptions`, a defender inside `Metric.closedBall 0 p.captureRadius` is at
distance at least `ρ_A` from every intruder arriving on `tsrBoundary` (`main.tex:231`). -/
theorem rhoA_le_dist_of_norm_le_captureRadius (p : GameParams) (hAsm : p.StandingAssumptions)
    {xA xD : EuclideanSpace ℝ (Fin 2)} (hxA : xA ∈ p.tsrBoundary)
    (hxD : ‖xD‖ ≤ p.captureRadius) :
    p.rhoA ≤ dist xA xD := by
  rw [GameParams.mem_tsrBoundary_iff, GameParams.tsrOuterRadius_def] at hxA
  rw [GameParams.captureRadius_def] at hxD
  have h1 := hAsm.one_add_two_gamma_mul_rhoA_le
  have htri : ‖xA‖ ≤ dist xA xD + ‖xD‖ := by
    rw [dist_eq_norm]
    simpa [sub_add_cancel] using norm_add_le (xA - xD) xD
  linarith

/-- Feasible engagement time-angle pairs `(τ_eng, θ_eng)` for an intruder at polar `(r_A, θ_A)`
and defender at `x_D` (`eq:optimization`). -/
def engagementFeasible (p : GameParams) (rA θA : ℝ) (xD : EuclideanSpace ℝ (Fin 2)) :
    Set (ℝ × ℝ) :=
  {q | p.OnEngagementSurface rA θA q.1 q.2 ∧ dist (p.engagementPoint rA θA q.1 q.2) xD ≤ q.1}

theorem engagementFeasible_def (p : GameParams) (rA θA : ℝ) (xD : EuclideanSpace ℝ (Fin 2)) :
    engagementFeasible p rA θA xD =
      {q | p.OnEngagementSurface rA θA q.1 q.2 ∧
        dist (p.engagementPoint rA θA q.1 q.2) xD ≤ q.1} := by rfl

@[simp]
theorem mem_engagementFeasible_iff {p : GameParams} {rA θA τEng θEng : ℝ}
    {xD : EuclideanSpace ℝ (Fin 2)} :
    (τEng, θEng) ∈ engagementFeasible p rA θA xD ↔
      p.OnEngagementSurface rA θA τEng θEng ∧
        dist (p.engagementPoint rA θA τEng θEng) xD ≤ τEng := Iff.rfl

/-- Set of feasible engagement times `τ_eng` (`eq:optimization`). -/
def engagementTimes (p : GameParams) (rA θA : ℝ) (xD : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  {τEng | ∃ θEng, (τEng, θEng) ∈ engagementFeasible p rA θA xD}

theorem engagementTimes_def (p : GameParams) (rA θA : ℝ) (xD : EuclideanSpace ℝ (Fin 2)) :
    engagementTimes p rA θA xD =
      {τEng | ∃ θEng, (τEng, θEng) ∈ engagementFeasible p rA θA xD} := by rfl

@[simp]
theorem mem_engagementTimes_iff {p : GameParams} {rA θA τEng : ℝ}
    {xD : EuclideanSpace ℝ (Fin 2)} :
    τEng ∈ engagementTimes p rA θA xD ↔
      ∃ θEng, (τEng, θEng) ∈ engagementFeasible p rA θA xD := Iff.rfl

lemma engagementFeasible_nonneg {p : GameParams} {rA θA τEng θEng : ℝ}
    {xD : EuclideanSpace ℝ (Fin 2)} (h : (τEng, θEng) ∈ engagementFeasible p rA θA xD) :
    0 ≤ τEng := ((mem_engagementFeasible_iff.mp h).1).1

lemma bddBelow_engagementTimes (p : GameParams) (rA θA : ℝ) (xD : EuclideanSpace ℝ (Fin 2)) :
    BddBelow (engagementTimes p rA θA xD) :=
  ⟨0, fun _ ⟨_, hθ⟩ ↦ engagementFeasible_nonneg hθ⟩

/-- Earliest feasible engagement time `inf {τ_eng | ∃ θ_eng, (τ_eng, θ_eng) ∈ feasible}`
(`eq:optimization`). -/
noncomputable def earliestEngagementTime (p : GameParams) (rA θA : ℝ)
    (xD : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (engagementTimes p rA θA xD)

theorem earliestEngagementTime_def (p : GameParams) (rA θA : ℝ)
    (xD : EuclideanSpace ℝ (Fin 2)) :
    earliestEngagementTime p rA θA xD = sInf (engagementTimes p rA θA xD) := by rfl

lemma earliestEngagementTime_nonneg {p : GameParams} {rA θA : ℝ}
    {xD : EuclideanSpace ℝ (Fin 2)} (hne : (engagementFeasible p rA θA xD).Nonempty) :
    0 ≤ earliestEngagementTime p rA θA xD := by
  rcases hne with ⟨⟨τ, θ⟩, h⟩; rw [earliestEngagementTime_def]
  exact le_csInf ⟨τ, θ, h⟩ fun _ ⟨_, h'⟩ ↦ engagementFeasible_nonneg h'

lemma earliestEngagementTime_le {p : GameParams} {rA θA τEng θEng : ℝ}
    {xD : EuclideanSpace ℝ (Fin 2)} (h : (τEng, θEng) ∈ engagementFeasible p rA θA xD) :
    earliestEngagementTime p rA θA xD ≤ τEng := by
  rw [earliestEngagementTime_def]; exact csInf_le (bddBelow_engagementTimes p rA θA xD) ⟨θEng, h⟩

lemma earliestEngagementTime_lt_breach_time {p : GameParams} {rA θA : ℝ}
    {xD : EuclideanSpace ℝ (Fin 2)} (hne : (engagementFeasible p rA θA xD).Nonempty) :
    earliestEngagementTime p rA θA xD < (rA - p.rT) / p.nu := by
  rcases hne with ⟨⟨τ, θ⟩, h⟩
  have hlt : τ < (rA - p.rT) / p.nu := by
    rw [lt_div_iff₀ p.nu_pos]; linarith [(mem_engagementFeasible_iff.mp h).1.2.1]
  exact (earliestEngagementTime_le h).trans_lt hlt

/-- Weighted distance priority score `w ‖x_A‖ + (1 - w) ‖x_A - x_D‖` from Algorithm 2
(`algorithm3` line 6, `main.tex` line 601). -/
noncomputable def weightedScore (w : ℝ) (xA xD : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  w * ‖xA‖ + (1 - w) * dist xA xD

theorem weightedScore_def (w : ℝ) (xA xD : EuclideanSpace ℝ (Fin 2)) :
    weightedScore w xA xD = w * ‖xA‖ + (1 - w) * dist xA xD := by rfl

/-- At `w = 1`, Algorithm 2's score reduces to `‖x_A‖` (Earliest Breach). -/
@[simp] theorem weightedScore_one (xA xD : EuclideanSpace ℝ (Fin 2)) :
    weightedScore 1 xA xD = ‖xA‖ := by simp [weightedScore_def]

/-- At `w = 0`, Algorithm 2's score reduces to `dist x_A x_D` (Nearest Agent). -/
@[simp] theorem weightedScore_zero (xA xD : EuclideanSpace ℝ (Fin 2)) :
    weightedScore 0 xA xD = dist xA xD := by simp [weightedScore_def]

lemma weightedScore_nonneg {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (xA xD : EuclideanSpace ℝ (Fin 2)) : 0 ≤ weightedScore w xA xD := by
  rw [weightedScore_def]
  exact add_nonneg (mul_nonneg hw.1 (norm_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hw.2) dist_nonneg)

lemma min_le_weightedScore {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (xA xD : EuclideanSpace ℝ (Fin 2)) : min ‖xA‖ (dist xA xD) ≤ weightedScore w xA xD := by
  rw [weightedScore_def]
  nlinarith [min_le_left ‖xA‖ (dist xA xD), min_le_right ‖xA‖ (dist xA xD), hw.1, hw.2]

lemma weightedScore_le_max {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (xA xD : EuclideanSpace ℝ (Fin 2)) : weightedScore w xA xD ≤ max ‖xA‖ (dist xA xD) := by
  rw [weightedScore_def]
  nlinarith [le_max_left ‖xA‖ (dist xA xD), le_max_right ‖xA‖ (dist xA xD), hw.1, hw.2]

/-- Active intruders in `S` whose polar coordinates `(r_A, θ_A)` lie in `capturableSet`. -/
noncomputable def capturableSubset {ι : Type*} (p : GameParams)
    (thetaMaxOpt : ℝ → ℝ → ℝ) (rD θD : ℝ) (S : Finset ι) (coords : ι → ℝ × ℝ) : Finset ι := by
  classical
  exact S.filter (fun i ↦ coords i ∈ p.capturableSet thetaMaxOpt rD θD)

@[simp]
theorem mem_capturableSubset_iff {ι : Type*} {p : GameParams} {thetaMaxOpt : ℝ → ℝ → ℝ}
    {rD θD : ℝ} {S : Finset ι} {coords : ι → ℝ × ℝ} {i : ι} :
    i ∈ capturableSubset p thetaMaxOpt rD θD S coords ↔
      i ∈ S ∧ coords i ∈ p.capturableSet thetaMaxOpt rD θD := by
  classical
  change i ∈ S.filter (fun j ↦ coords j ∈ p.capturableSet thetaMaxOpt rD θD) ↔ _
  rw [Finset.mem_filter]

/-- Existence of a `weightedScore`-minimizing intruder whenever `capturableSubset` is nonempty. -/
theorem exists_min_weightedScore_of_nonempty {ι : Type*} (p : GameParams)
    (thetaMaxOpt : ℝ → ℝ → ℝ) (w rD θD : ℝ) (S : Finset ι) (coords : ι → ℝ × ℝ)
    (hne : (capturableSubset p thetaMaxOpt rD θD S coords).Nonempty) :
    ∃ i ∈ capturableSubset p thetaMaxOpt rD θD S coords,
      ∀ j ∈ capturableSubset p thetaMaxOpt rD θD S coords,
        weightedScore w (polarPoint (coords i).1 (coords i).2) (polarPoint rD θD) ≤
          weightedScore w (polarPoint (coords j).1 (coords j).2) (polarPoint rD θD) :=
  Finset.exists_min_image _
    (fun i ↦ weightedScore w (polarPoint (coords i).1 (coords i).2) (polarPoint rD θD)) hne

/-- Defender target selection under Algorithm 2 with weight `w`: returns `some i*` minimizing
`weightedScore w` over `capturableSubset`, or `none` if no intruder is capturable. -/
noncomputable def weightedTarget {ι : Type*} (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ)
    (w rD θD : ℝ) (S : Finset ι) (coords : ι → ℝ × ℝ) : Option ι := by
  classical
  exact if hne : (capturableSubset p thetaMaxOpt rD θD S coords).Nonempty then
    some (exists_min_weightedScore_of_nonempty p thetaMaxOpt w rD θD S coords hne).choose
  else none

theorem weightedTarget_isSome_iff {ι : Type*} {p : GameParams} {thetaMaxOpt : ℝ → ℝ → ℝ}
    {w rD θD : ℝ} {S : Finset ι} {coords : ι → ℝ × ℝ} :
    (weightedTarget p thetaMaxOpt w rD θD S coords).isSome ↔
      (capturableSubset p thetaMaxOpt rD θD S coords).Nonempty := by
  classical
  change (if hne : (capturableSubset p thetaMaxOpt rD θD S coords).Nonempty then
    some (exists_min_weightedScore_of_nonempty p thetaMaxOpt w rD θD S coords hne).choose
    else none).isSome ↔ _
  split_ifs with hne <;> simp [hne]

theorem weightedTarget_eq_none_iff {ι : Type*} {p : GameParams} {thetaMaxOpt : ℝ → ℝ → ℝ}
    {w rD θD : ℝ} {S : Finset ι} {coords : ι → ℝ × ℝ} :
    weightedTarget p thetaMaxOpt w rD θD S coords = none ↔
      capturableSubset p thetaMaxOpt rD θD S coords = ∅ := by
  classical
  change (if hne : (capturableSubset p thetaMaxOpt rD θD S coords).Nonempty then
    some (exists_min_weightedScore_of_nonempty p thetaMaxOpt w rD θD S coords hne).choose
    else none) = none ↔ _
  split_ifs with hne
  · simp [hne.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem weightedTarget_eq_some_spec {ι : Type*} {p : GameParams} {thetaMaxOpt : ℝ → ℝ → ℝ}
    {w rD θD : ℝ} {S : Finset ι} {coords : ι → ℝ × ℝ} {i : ι}
    (h : weightedTarget p thetaMaxOpt w rD θD S coords = some i) :
    i ∈ capturableSubset p thetaMaxOpt rD θD S coords ∧
      ∀ j ∈ capturableSubset p thetaMaxOpt rD θD S coords,
        weightedScore w (polarPoint (coords i).1 (coords i).2) (polarPoint rD θD) ≤
          weightedScore w (polarPoint (coords j).1 (coords j).2) (polarPoint rD θD) := by
  classical
  change (if hne : (capturableSubset p thetaMaxOpt rD θD S coords).Nonempty then
    some (exists_min_weightedScore_of_nonempty p thetaMaxOpt w rD θD S coords hne).choose
    else none) = some i at h
  split_ifs at h with hne
  rw [(Option.some.inj h).symm]
  exact (exists_min_weightedScore_of_nonempty p thetaMaxOpt w rD θD S coords hne).choose_spec

theorem weightedTarget_eq_some_of_unique_min {ι : Type*} {p : GameParams}
    {thetaMaxOpt : ℝ → ℝ → ℝ} {w rD θD : ℝ} {S : Finset ι} {coords : ι → ℝ × ℝ} {iStar : ι}
    (hiStar : iStar ∈ capturableSubset p thetaMaxOpt rD θD S coords)
    (hstrict : ∀ j ∈ capturableSubset p thetaMaxOpt rD θD S coords, j ≠ iStar →
      weightedScore w (polarPoint (coords iStar).1 (coords iStar).2) (polarPoint rD θD) <
        weightedScore w (polarPoint (coords j).1 (coords j).2) (polarPoint rD θD)) :
    weightedTarget p thetaMaxOpt w rD θD S coords = some iStar := by
  obtain ⟨i, hi_eq⟩ := Option.isSome_iff_exists.mp
    (weightedTarget_isSome_iff.mpr ⟨iStar, hiStar⟩)
  obtain ⟨hi_mem, hi_min⟩ := weightedTarget_eq_some_spec hi_eq
  by_cases heq : i = iStar
  · rwa [← heq]
  · exfalso; linarith [hstrict i hi_mem heq, hi_min iStar hiStar]

/-- Earliest Breach target selection (`w = 1` in Algorithm 2). -/
noncomputable def earliestBreachTarget {ι : Type*} (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ)
    (rD θD : ℝ) (S : Finset ι) (coords : ι → ℝ × ℝ) : Option ι :=
  weightedTarget p thetaMaxOpt 1 rD θD S coords

theorem earliestBreachTarget_def {ι : Type*} (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ)
    (rD θD : ℝ) (S : Finset ι) (coords : ι → ℝ × ℝ) :
    earliestBreachTarget p thetaMaxOpt rD θD S coords =
      weightedTarget p thetaMaxOpt 1 rD θD S coords := by rfl

theorem earliestBreachTarget_eq_some_spec {ι : Type*} {p : GameParams}
    {thetaMaxOpt : ℝ → ℝ → ℝ} {rD θD : ℝ} {S : Finset ι} {coords : ι → ℝ × ℝ} {i : ι}
    (h : earliestBreachTarget p thetaMaxOpt rD θD S coords = some i) :
    i ∈ capturableSubset p thetaMaxOpt rD θD S coords ∧
      ∀ j ∈ capturableSubset p thetaMaxOpt rD θD S coords,
        ‖polarPoint (coords i).1 (coords i).2‖ ≤ ‖polarPoint (coords j).1 (coords j).2‖ := by
  rw [earliestBreachTarget_def] at h
  obtain ⟨hi_mem, hi_min⟩ := weightedTarget_eq_some_spec h
  exact ⟨hi_mem, fun j hj ↦ by simpa only [weightedScore_one] using hi_min j hj⟩

theorem earliestBreachTarget_radius_le {ι : Type*} {p : GameParams}
    {thetaMaxOpt : ℝ → ℝ → ℝ} {rD θD : ℝ} {S : Finset ι} {coords : ι → ℝ × ℝ} {i : ι}
    (h : earliestBreachTarget p thetaMaxOpt rD θD S coords = some i)
    (hpos : ∀ j ∈ capturableSubset p thetaMaxOpt rD θD S coords, 0 ≤ (coords j).1) :
    ∀ j ∈ capturableSubset p thetaMaxOpt rD θD S coords, (coords i).1 ≤ (coords j).1 := by
  obtain ⟨hi_mem, hi_min⟩ := earliestBreachTarget_eq_some_spec h
  exact fun j hj ↦ by simpa [norm_polarPoint_of_nonneg (hpos i hi_mem),
    norm_polarPoint_of_nonneg (hpos j hj)] using hi_min j hj

/-- Nearest Agent target selection (`w = 0` in Algorithm 2). -/
noncomputable def nearestAgentTarget {ι : Type*} (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ)
    (rD θD : ℝ) (S : Finset ι) (coords : ι → ℝ × ℝ) : Option ι :=
  weightedTarget p thetaMaxOpt 0 rD θD S coords

theorem nearestAgentTarget_def {ι : Type*} (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ)
    (rD θD : ℝ) (S : Finset ι) (coords : ι → ℝ × ℝ) :
    nearestAgentTarget p thetaMaxOpt rD θD S coords =
      weightedTarget p thetaMaxOpt 0 rD θD S coords := by rfl

theorem nearestAgentTarget_eq_some_spec {ι : Type*} {p : GameParams}
    {thetaMaxOpt : ℝ → ℝ → ℝ} {rD θD : ℝ} {S : Finset ι} {coords : ι → ℝ × ℝ} {i : ι}
    (h : nearestAgentTarget p thetaMaxOpt rD θD S coords = some i) :
    i ∈ capturableSubset p thetaMaxOpt rD θD S coords ∧
      ∀ j ∈ capturableSubset p thetaMaxOpt rD θD S coords,
        dist (polarPoint (coords i).1 (coords i).2) (polarPoint rD θD) ≤
          dist (polarPoint (coords j).1 (coords j).2) (polarPoint rD θD) := by
  rw [nearestAgentTarget_def] at h
  obtain ⟨hi_mem, hi_min⟩ := weightedTarget_eq_some_spec h
  exact ⟨hi_mem, fun j hj ↦ by simpa only [weightedScore_zero] using hi_min j hj⟩

/-- Unit radial direction toward the target center `0` (fallback motion when `Ω_cap` contains
no intruders). -/
noncomputable def radialInwardDir (xD : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := by
  classical exact if xD = 0 then 0 else -(‖xD‖⁻¹ • xD)

theorem radialInwardDir_of_eq_zero {xD : EuclideanSpace ℝ (Fin 2)} (hxD : xD = 0) :
    radialInwardDir xD = 0 := by
  classical
  change (if xD = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else -(‖xD‖⁻¹ • xD)) = 0; simp [hxD]

theorem radialInwardDir_of_ne_zero {xD : EuclideanSpace ℝ (Fin 2)} (hxD : xD ≠ 0) :
    radialInwardDir xD = -(‖xD‖⁻¹ • xD) := by
  classical
  change (if xD = 0 then (0 : EuclideanSpace ℝ (Fin 2)) else -(‖xD‖⁻¹ • xD)) = _; simp [hxD]

lemma norm_radialInwardDir_of_ne_zero {xD : EuclideanSpace ℝ (Fin 2)} (hxD : xD ≠ 0) :
    ‖radialInwardDir xD‖ = 1 := by
  rw [radialInwardDir_of_ne_zero hxD, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxD)]

lemma radialInwardDir_polarPoint {rD θD : ℝ} (hrD : 0 < rD) :
    radialInwardDir (polarPoint rD θD) = -unitDir θD := by
  have hnorm : ‖polarPoint rD θD‖ = rD := norm_polarPoint_of_nonneg hrD.le θD
  have hne : polarPoint rD θD ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
  rw [radialInwardDir_of_ne_zero hne, hnorm, polarPoint_def, smul_smul,
    inv_mul_cancel₀ hrD.ne', one_smul]

/-- **Section IV Remark 1 (fallback-mode coincidence)**: when no intruder in `S` belongs to
`capturableSet`, `weightedTarget` returns `none` for every weight `w : ℝ`. -/
theorem weightedTarget_eq_none_of_not_capturable {ι : Type*} (p : GameParams)
    (thetaMaxOpt : ℝ → ℝ → ℝ) (w₁ w₂ rD θD : ℝ) (S : Finset ι) (coords : ι → ℝ × ℝ)
    (hnone : ∀ i ∈ S, coords i ∉ p.capturableSet thetaMaxOpt rD θD) :
    weightedTarget p thetaMaxOpt w₁ rD θD S coords = none ∧
      weightedTarget p thetaMaxOpt w₁ rD θD S coords =
        weightedTarget p thetaMaxOpt w₂ rD θD S coords ∧
      earliestBreachTarget p thetaMaxOpt rD θD S coords =
        nearestAgentTarget p thetaMaxOpt rD θD S coords := by
  have hsub : ∀ w : ℝ, weightedTarget p thetaMaxOpt w rD θD S coords = none := fun w ↦ by
    rw [weightedTarget_eq_none_iff, Finset.eq_empty_iff_forall_notMem]
    exact fun i hi ↦ hnone i (mem_capturableSubset_iff.mp hi).1 (mem_capturableSubset_iff.mp hi).2
  rw [earliestBreachTarget_def, nearestAgentTarget_def]
  exact ⟨hsub w₁, (hsub w₁).trans (hsub w₂).symm, (hsub 1).trans (hsub 0).symm⟩

/-- Counterexample showing `w = 0` in Algorithm 2 (`main.tex`, line 601) does **not** select the
Earliest Breach intruder, contradicting Section VI (`main.tex`, lines 964, 971, 1001). -/
theorem weightedScore_zero_not_earliestBreach :
    ∃ xA1 xA2 xD : EuclideanSpace ℝ (Fin 2),
      weightedScore 0 xA1 xD < weightedScore 0 xA2 xD ∧ ‖xA2‖ < ‖xA1‖ := by
  refine ⟨polarPoint 6 0, polarPoint 5 0, polarPoint (52 / 7) 0, ?_, ?_⟩
  · rw [weightedScore_zero, weightedScore_zero, dist_eq_norm, dist_eq_norm, polarPoint_def,
      polarPoint_def, polarPoint_def, ← sub_smul, ← sub_smul, norm_smul, norm_smul, norm_unitDir,
      mul_one, mul_one]; norm_num
  · rw [norm_polarPoint_of_nonneg (by norm_num), norm_polarPoint_of_nonneg (by norm_num)]; norm_num

/-- Counterexample showing `w = 1` in Algorithm 2 (`main.tex`, line 601) does **not** select the
Nearest Agent intruder, contradicting Section VI (`main.tex`, lines 964, 971, 1001). -/
theorem weightedScore_one_not_nearestAgent :
    ∃ xA1 xA2 xD : EuclideanSpace ℝ (Fin 2),
      weightedScore 1 xA2 xD < weightedScore 1 xA1 xD ∧ dist xA1 xD < dist xA2 xD := by
  refine ⟨polarPoint 6 0, polarPoint 5 0, polarPoint (52 / 7) 0, ?_, ?_⟩
  · rw [weightedScore_one, weightedScore_one, norm_polarPoint_of_nonneg (by norm_num),
      norm_polarPoint_of_nonneg (by norm_num)]; norm_num
  · rw [dist_eq_norm, dist_eq_norm, polarPoint_def, polarPoint_def, polarPoint_def, ← sub_smul,
      ← sub_smul, norm_smul, norm_smul, norm_unitDir, mul_one, mul_one]; norm_num

/-- Concrete feasible engagement point on `stdSimParams` for the first intruder arriving at
`r_A = 9, θ_A = 0` with defender at `0` (`τ_eng = 128 / 21`, `θ_eng = π`). -/
theorem stdSimParams_engagementFeasible_witness :
    (128 / 21, Real.pi) ∈ engagementFeasible stdSimParams 9 0 0 ∧
      earliestEngagementTime stdSimParams 9 0 0 ≤ 128 / 21 := by
  have hrT : stdSimParams.rT = 4 := rfl
  have hρA : stdSimParams.rhoA = 1 := rfl
  have hν : stdSimParams.nu = 3 / 4 := rfl
  have hgamma : stdSimParams.gamma = 12 / 7 := by
    rw [stdSimParams.gamma_def, stdSimParams.alpha_def, hν]; norm_num
  have hbeta : stdSimParams.beta = 9 / 7 := by
    rw [stdSimParams.beta_def, hgamma, hν]; norm_num
  have hfeas : (128 / 21, Real.pi) ∈ engagementFeasible stdSimParams 9 0 0 := by
    rw [mem_engagementFeasible_iff, GameParams.onEngagementSurface_iff]
    refine ⟨⟨by norm_num, by rw [hrT, hν]; norm_num, ?_⟩, ?_⟩
    · rw [sub_zero, Real.sin_pi_div_two, one_pow, hgamma, hbeta, hrT, hρA, hν]; norm_num
    · rw [dist_zero_right, stdSimParams.engagementPoint_def, stdSimParams.radialIntruderPos_def,
        polarPoint_def, hν, hρA]
      have hvec : (9 - 3 / 4 * (128 / 21) : ℝ) • unitDir 0 + (1 : ℝ) • unitDir Real.pi =
          (24 / 7 : ℝ) • unitDir 0 := by
        ext i; fin_cases i <;> simp; norm_num
      have hnorm : ‖(9 - 3 / 4 * (128 / 21) : ℝ) • unitDir 0 + (1 : ℝ) • unitDir Real.pi‖ =
          24 / 7 := by
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitDir, mul_one]
      linarith
  exact ⟨hfeas, earliestEngagementTime_le hfeas⟩

/-- Concrete 2-intruder selection witness on `stdSimParams` showing `earliestBreachTarget` (`w = 1`)
selects `1` (`r = 5`) while `nearestAgentTarget` (`w = 0`) selects `0` (`r = 6`). -/
theorem stdSimParams_strategy_selection_witness :
    let coords : Fin 2 → ℝ × ℝ := ![(6, 0), (5, 0)]
    let thetaMaxConst : ℝ → ℝ → ℝ := fun _ _ ↦ Real.pi / 4
    earliestBreachTarget stdSimParams thetaMaxConst (52 / 7) 0 Finset.univ coords = some 1 ∧
      nearestAgentTarget stdSimParams thetaMaxConst (52 / 7) 0 Finset.univ coords = some 0 ∧
      (∀ w₁ w₂,
        weightedTarget stdSimParams (fun _ _ ↦ -1) w₁ (52 / 7) 0 Finset.univ coords = none ∧
        weightedTarget stdSimParams (fun _ _ ↦ -1) w₁ (52 / 7) 0 Finset.univ coords =
          weightedTarget stdSimParams (fun _ _ ↦ -1) w₂ (52 / 7) 0 Finset.univ coords) := by
  intro coords thetaMaxConst
  have hang0 : angularDist 0 0 = 0 := by
    rw [angularDist_def, sub_self, Real.sin_zero, Real.cos_zero,
      Real.arctan2_eq_zero_iff.mpr ⟨zero_le_one, rfl⟩, abs_zero]
  have hc0 : (0 : Fin 2) ∈ capturableSubset stdSimParams thetaMaxConst (52 / 7) 0 Finset.univ
      coords := by
    rw [mem_capturableSubset_iff]; refine ⟨Finset.mem_univ _, ?_⟩
    change angularDist 0 0 ≤ Real.pi / 4; rw [hang0]; positivity
  have hc1 : (1 : Fin 2) ∈ capturableSubset stdSimParams thetaMaxConst (52 / 7) 0 Finset.univ
      coords := by
    rw [mem_capturableSubset_iff]; refine ⟨Finset.mem_univ _, ?_⟩
    change angularDist 0 0 ≤ Real.pi / 4; rw [hang0]; positivity
  have hEB : earliestBreachTarget stdSimParams thetaMaxConst (52 / 7) 0 Finset.univ coords =
      some 1 := by
    rw [earliestBreachTarget_def]
    refine weightedTarget_eq_some_of_unique_min hc1 fun j _ hj ↦ ?_
    fin_cases j
    · change weightedScore 1 (polarPoint 5 0) (polarPoint (52 / 7) 0) <
        weightedScore 1 (polarPoint 6 0) (polarPoint (52 / 7) 0)
      rw [weightedScore_one, weightedScore_one, norm_polarPoint_of_nonneg (by norm_num),
        norm_polarPoint_of_nonneg (by norm_num)]; norm_num
    · contradiction
  have hNA : nearestAgentTarget stdSimParams thetaMaxConst (52 / 7) 0 Finset.univ coords =
      some 0 := by
    rw [nearestAgentTarget_def]
    refine weightedTarget_eq_some_of_unique_min hc0 fun j _ hj ↦ ?_
    fin_cases j
    · contradiction
    · change weightedScore 0 (polarPoint 6 0) (polarPoint (52 / 7) 0) <
        weightedScore 0 (polarPoint 5 0) (polarPoint (52 / 7) 0)
      rw [weightedScore_zero, weightedScore_zero, dist_eq_norm, dist_eq_norm, polarPoint_def,
        polarPoint_def, polarPoint_def, ← sub_smul, ← sub_smul, norm_smul, norm_smul, norm_unitDir,
        mul_one, mul_one]; norm_num
  have hFB : ∀ w₁ w₂,
      weightedTarget stdSimParams (fun _ _ ↦ -1) w₁ (52 / 7) 0 Finset.univ coords = none ∧
      weightedTarget stdSimParams (fun _ _ ↦ -1) w₁ (52 / 7) 0 Finset.univ coords =
        weightedTarget stdSimParams (fun _ _ ↦ -1) w₂ (52 / 7) 0 Finset.univ coords := by
    intro w₁ w₂
    have hnone : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        coords i ∉ stdSimParams.capturableSet (fun _ _ ↦ -1) (52 / 7) 0 := by
      intro i _ hmem; rw [GameParams.mem_capturableSet_iff] at hmem
      linarith [angularDist_nonneg (coords i).2 0]
    have hc := weightedTarget_eq_none_of_not_capturable stdSimParams (fun _ _ ↦ -1) w₁ w₂
      (52 / 7) 0 Finset.univ coords hnone
    exact ⟨hc.1, hc.2.1⟩
  exact ⟨hEB, hNA, hFB⟩

end

end Papers.arxiv_2303_05577
