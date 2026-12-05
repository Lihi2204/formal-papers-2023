/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Cieutat, "On Bochner's
   Almost-periodicity criterion", arXiv:2301.00263, https://arxiv.org/abs/2301.00263v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2301_00263.BochnerCriteria

/-!
# Dafermos Evolution Processes and Haraux's Periodic Process Theorem (`arXiv:2301.00263v1`)

Formalization of the Dafermos evolution-process results in Section 4 of Philippe Cieutat,
*On Bochner's almost-periodicity criterion* (`arXiv:2301.00263v1`), together with concrete
intended-domain non-vacuity witnesses on `ℝ`.

## Main declarations

* **Dafermos evolution processes and trajectories (Section 4)**: `IsProcess`, `isProcess_def`,
  `isProcess_iff`, `IsProcessPositiveTrajectory`, `isProcessPositiveTrajectory_def`,
  `isProcessPositiveTrajectory_iff`, `IsProcess.isProcessPositiveTrajectory_orbit`,
  `IsProcess.isProcessPositiveTrajectory_iff_exists_orbit`, `IsProcessCompleteTrajectory`,
  `isProcessCompleteTrajectory_def`, `isProcessCompleteTrajectory_iff`, `IsPeriodicProcess`,
  `isPeriodicProcess_def`, `isPeriodicProcess_iff`, `IsBoundedProcess`, `isBoundedProcess_def`,
  `isBoundedProcess_iff`.
* **Haraux's periodic process theorem (Section 4)**: `corollary_4_5_complete`,
  `corollary_4_5_positive`.
* **Intended-domain non-vacuity witnesses**: `periodicForcingProcess`,
  `periodicForcingProcess_apply`, `periodicForcingTrajectory_isAlmostPeriodic`,
  `periodicForcingPositiveTrajectory_isAsymptoticallyAlmostPeriodic`.

## Source correspondence

* Source: `main.tex` (`arXiv:2301.00263v1`):
  - Section 4: Dafermos evolution processes, positive and complete trajectories,
    periodicity and boundedness (`IsProcess`, `IsProcessPositiveTrajectory`,
    `IsProcess.isProcessPositiveTrajectory_iff_exists_orbit`, `IsProcessCompleteTrajectory`,
    `IsPeriodicProcess`, `IsBoundedProcess`), and Corollary 4.5 (`corollary_4_5_complete`,
    `corollary_4_5_positive`).
  - Concrete time-periodic forcing process witnesses (`periodicForcingProcess`,
    `periodicForcingTrajectory_isAlmostPeriodic`,
    `periodicForcingPositiveTrajectory_isAsymptoticallyAlmostPeriodic`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00263

open Filter Metric Set Topology

open scoped BoundedContinuousFunction NNReal

/-! ### Section 4: Dafermos Evolution Processes and Haraux's Periodic Process Theorem -/

section EvolutionProcesses

/-- A **Dafermos evolution process** on a topological space `X` is a two-parameter family
`U : ℝ → ℝ≥0 → X → X` satisfying `U t 0 x = x`, `U t (σ + τ) x = U (t + σ) τ (U t σ x)`, and
continuity of `τ ↦ U t τ x` on `ℝ≥0` for all `(t, x) : ℝ × X`. -/
def IsProcess {X : Type*} [TopologicalSpace X] (U : ℝ → ℝ≥0 → X → X) : Prop :=
  (∀ (t : ℝ) (x : X), U t 0 x = x) ∧
  (∀ (t : ℝ) (σ τ : ℝ≥0) (x : X), U t (σ + τ) x = U (t + (σ : ℝ)) τ (U t σ x)) ∧
  (∀ (t : ℝ) (x : X), Continuous (fun τ : ℝ≥0 ↦ U t τ x))

/-- Definitional unfolding of `IsProcess`. -/
theorem isProcess_def {X : Type*} [TopologicalSpace X] (U : ℝ → ℝ≥0 → X → X) :
    IsProcess U =
      ((∀ (t : ℝ) (x : X), U t 0 x = x) ∧
       (∀ (t : ℝ) (σ τ : ℝ≥0) (x : X), U t (σ + τ) x = U (t + (σ : ℝ)) τ (U t σ x)) ∧
       (∀ (t : ℝ) (x : X), Continuous (fun τ : ℝ≥0 ↦ U t τ x))) := by
  rfl

/-- Characterization of `IsProcess`. -/
@[simp, grind =]
theorem isProcess_iff {X : Type*} [TopologicalSpace X] {U : ℝ → ℝ≥0 → X → X} :
    IsProcess U ↔
      (∀ (t : ℝ) (x : X), U t 0 x = x) ∧
      (∀ (t : ℝ) (σ τ : ℝ≥0) (x : X), U t (σ + τ) x = U (t + (σ : ℝ)) τ (U t σ x)) ∧
      (∀ (t : ℝ) (x : X), Continuous (fun τ : ℝ≥0 ↦ U t τ x)) := by
  rfl

/-- A **positive trajectory** of a process `U` is a map `u : ℝ≥0 → X` satisfying
`u (t + τ) = U (t : ℝ) τ (u t)` for all `t, τ : ℝ≥0`. -/
def IsProcessPositiveTrajectory {X : Type*} (U : ℝ → ℝ≥0 → X → X) (u : ℝ≥0 → X) : Prop :=
  ∀ t τ : ℝ≥0, u (t + τ) = U (t : ℝ) τ (u t)

/-- Definitional unfolding of `IsProcessPositiveTrajectory`. -/
theorem isProcessPositiveTrajectory_def {X : Type*} (U : ℝ → ℝ≥0 → X → X) (u : ℝ≥0 → X) :
    IsProcessPositiveTrajectory U u = (∀ t τ : ℝ≥0, u (t + τ) = U (t : ℝ) τ (u t)) := by
  rfl

/-- Characterization of `IsProcessPositiveTrajectory`. -/
@[simp, grind =]
theorem isProcessPositiveTrajectory_iff {X : Type*} {U : ℝ → ℝ≥0 → X → X} {u : ℝ≥0 → X} :
    IsProcessPositiveTrajectory U u ↔ ∀ t τ : ℝ≥0, u (t + τ) = U (t : ℝ) τ (u t) := by
  rfl

/-- The positive trajectory `τ ↦ U 0 τ x` starting at `x : X` at time `0`. -/
theorem IsProcess.isProcessPositiveTrajectory_orbit {X : Type*} [TopologicalSpace X]
    {U : ℝ → ℝ≥0 → X → X} (hU : IsProcess U) (x : X) :
    IsProcessPositiveTrajectory U (fun τ : ℝ≥0 ↦ U 0 τ x) := by
  intro t τ
  simpa using hU.2.1 0 t τ x

/-- Characterization of positive trajectories of a Dafermos process `U`: `u : ℝ≥0 → X` is a
positive trajectory of `U` if and only if `u = fun τ : ℝ≥0 ↦ U 0 τ x` for some `x : X`. -/
theorem IsProcess.isProcessPositiveTrajectory_iff_exists_orbit {X : Type*} [TopologicalSpace X]
    {U : ℝ → ℝ≥0 → X → X} (hU : IsProcess U) {u : ℝ≥0 → X} :
    IsProcessPositiveTrajectory U u ↔ ∃ x : X, u = fun τ : ℝ≥0 ↦ U 0 τ x := by
  constructor
  · intro hu
    refine ⟨u 0, funext fun τ ↦ ?_⟩
    simpa using hu 0 τ
  · rintro ⟨x, rfl⟩
    exact hU.isProcessPositiveTrajectory_orbit x

/-- A **complete trajectory** of a process `U` is a map `u : ℝ → X` satisfying
`u (t + τ) = U t τ (u t)` for all `t : ℝ` and `τ : ℝ≥0`. -/
def IsProcessCompleteTrajectory {X : Type*} (U : ℝ → ℝ≥0 → X → X) (u : ℝ → X) : Prop :=
  ∀ (t : ℝ) (τ : ℝ≥0), u (t + (τ : ℝ)) = U t τ (u t)

/-- Definitional unfolding of `IsProcessCompleteTrajectory`. -/
theorem isProcessCompleteTrajectory_def {X : Type*} (U : ℝ → ℝ≥0 → X → X) (u : ℝ → X) :
    IsProcessCompleteTrajectory U u =
      (∀ (t : ℝ) (τ : ℝ≥0), u (t + (τ : ℝ)) = U t τ (u t)) := by
  rfl

/-- Characterization of `IsProcessCompleteTrajectory`. -/
@[simp, grind =]
theorem isProcessCompleteTrajectory_iff {X : Type*} {U : ℝ → ℝ≥0 → X → X} {u : ℝ → X} :
    IsProcessCompleteTrajectory U u ↔
      ∀ (t : ℝ) (τ : ℝ≥0), u (t + (τ : ℝ)) = U t τ (u t) := by
  rfl

/-- A process `U` is **`ω`-periodic** (`ω > 0`) if `U (t + ω) τ x = U t τ x` for all
`t : ℝ`, `τ : ℝ≥0`, and `x : X`. -/
def IsPeriodicProcess {X : Type*} (U : ℝ → ℝ≥0 → X → X) (ω : ℝ) : Prop :=
  0 < ω ∧ ∀ (t : ℝ) (τ : ℝ≥0) (x : X), U (t + ω) τ x = U t τ x

/-- Definitional unfolding of `IsPeriodicProcess`. -/
theorem isPeriodicProcess_def {X : Type*} (U : ℝ → ℝ≥0 → X → X) (ω : ℝ) :
    IsPeriodicProcess U ω =
      (0 < ω ∧ ∀ (t : ℝ) (τ : ℝ≥0) (x : X), U (t + ω) τ x = U t τ x) := by
  rfl

/-- Characterization of `IsPeriodicProcess`. -/
@[simp, grind =]
theorem isPeriodicProcess_iff {X : Type*} {U : ℝ → ℝ≥0 → X → X} {ω : ℝ} :
    IsPeriodicProcess U ω ↔
      0 < ω ∧ ∀ (t : ℝ) (τ : ℝ≥0) (x : X), U (t + ω) τ x = U t τ x := by
  rfl

/-- A process `U` is **bounded** if there exists `M ≥ 1` such that
`dist (U 0 τ x₁) (U 0 τ x₂) ≤ M * dist x₁ x₂` for all `τ : ℝ≥0` and `x₁, x₂ : X`. -/
def IsBoundedProcess {X : Type*} [PseudoMetricSpace X] (U : ℝ → ℝ≥0 → X → X) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ (τ : ℝ≥0) (x₁ x₂ : X), dist (U 0 τ x₁) (U 0 τ x₂) ≤ M * dist x₁ x₂

/-- Definitional unfolding of `IsBoundedProcess`. -/
theorem isBoundedProcess_def {X : Type*} [PseudoMetricSpace X] (U : ℝ → ℝ≥0 → X → X) :
    IsBoundedProcess U =
      (∃ M : ℝ, 1 ≤ M ∧
        ∀ (τ : ℝ≥0) (x₁ x₂ : X), dist (U 0 τ x₁) (U 0 τ x₂) ≤ M * dist x₁ x₂) := by
  rfl

/-- Characterization of `IsBoundedProcess`. -/
@[simp, grind =]
theorem isBoundedProcess_iff {X : Type*} [PseudoMetricSpace X] {U : ℝ → ℝ≥0 → X → X} :
    IsBoundedProcess U ↔
      ∃ M : ℝ, 1 ≤ M ∧
        ∀ (τ : ℝ≥0) (x₁ x₂ : X), dist (U 0 τ x₁) (U 0 τ x₂) ≤ M * dist x₁ x₂ := by
  rfl

private lemma isPeriodicProcess_int_mul {X : Type*} {U : ℝ → ℝ≥0 → X → X} {ω : ℝ}
    (hper : ∀ (t : ℝ) (τ : ℝ≥0) (x : X), U (t + ω) τ x = U t τ x)
    (k : ℤ) (t : ℝ) (τ : ℝ≥0) (x : X) :
    U (t + (k : ℝ) * ω) τ x = U t τ x := by
  have hnat : ∀ (n : ℕ) (s : ℝ), U (s + (n : ℝ) * ω) τ x = U s τ x := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ m ih =>
      intro s
      have harg : s + ((m + 1 : ℕ) : ℝ) * ω = (s + (m : ℝ) * ω) + ω := by push_cast; ring
      rw [harg, hper, ih]
  cases k with
  | ofNat n => simpa using hnat n t
  | negSucc n =>
    have harg : t = (t + (Int.negSucc n : ℝ) * ω) + ((n + 1 : ℕ) : ℝ) * ω := by
      push_cast; ring
    conv_rhs => rw [harg]
    rw [hnat (n + 1)]

private lemma continuous_process_uncurry {X : Type*} [PseudoMetricSpace X]
    {U : ℝ → ℝ≥0 → X → X} (hU : IsProcess U) {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ (τ : ℝ≥0) (x₁ x₂ : X), dist (U 0 τ x₁) (U 0 τ x₂) ≤ M * dist x₁ x₂) :
    Continuous (fun p : ℝ≥0 × X ↦ U 0 p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨τ₀, x₀⟩ ε hε
  obtain ⟨δ₁, hδ₁, hcont_τ⟩ :=
    Metric.continuousAt_iff.1 (hU.2.2 0 x₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ ((ε / 2) / M), lt_min hδ₁ (div_pos (half_pos hε) hM_pos), ?_⟩
  rintro ⟨τ, x⟩ hdist
  have hτ : dist τ τ₀ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hx : dist x x₀ < (ε / 2) / M :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have d1 : dist (U 0 τ x) (U 0 τ x₀) < ε / 2 := by
    calc
      dist (U 0 τ x) (U 0 τ x₀) ≤ M * dist x x₀ := hM τ x x₀
      _ < M * ((ε / 2) / M) := mul_lt_mul_of_pos_left hx hM_pos
      _ = ε / 2 := mul_div_cancel₀ _ hM_pos.ne'
  have d2 : dist (U 0 τ x₀) (U 0 τ₀ x₀) < ε / 2 := hcont_τ hτ
  exact ((dist_triangle (U 0 τ x) (U 0 τ x₀) (U 0 τ₀ x₀)).trans_lt
    (add_lt_add d1 d2)).trans_eq (add_halves ε)

/-- **Haraux's periodic process theorem (complete trajectories, part (i))**: if `U` is an
`ω`-periodic (`ω > 0`) bounded process on a complete metric space `X` and `u : ℝ → X` is a complete
trajectory of `U` such that `{u (-n * ω) | n ∈ ℕ}` is relatively compact in `X`, then `u` is
Bohr almost periodic. -/
theorem corollary_4_5_complete {X : Type*} [MetricSpace X] [CompleteSpace X]
    {U : ℝ → ℝ≥0 → X → X} (hU : IsProcess U) {ω : ℝ}
    (hper : IsPeriodicProcess U ω) (hbdd : IsBoundedProcess U)
    {u : ℝ → X} (hu : IsProcessCompleteTrajectory U u)
    (hneg_comp : IsCompact (closure (Set.range fun n : ℕ ↦ u (-(n : ℝ) * ω)))) :
    IsAlmostPeriodic u := by
  obtain ⟨hω, hU_per⟩ := hper
  obtain ⟨M, hM1, hM⟩ := hbdd
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hU_int : ∀ (k : ℤ) (τ : ℝ≥0) (x : X), U ((k : ℝ) * ω) τ x = U 0 τ x := by
    intro k τ x
    simpa using isPeriodicProcess_int_mul hU_per k 0 τ x
  have hpos_comp : IsCompact (closure (Set.range fun n : ℕ ↦ u ((n : ℝ) * ω))) := by
    refine lemma_3_2_relCompact (M := M) (fun n m ↦ ?_) hneg_comp
    let τnm : ℝ≥0 := NNReal.mk (((n + m : ℕ) : ℝ) * ω) (by positivity)
    have hn_eq : u ((n : ℝ) * ω) = U 0 τnm (u (-(m : ℝ) * ω)) := by
      have harg : (-(m : ℝ) * ω) + (τnm : ℝ) = (n : ℝ) * ω := by
        change -(m : ℝ) * ω + ((n + m : ℕ) : ℝ) * ω = (n : ℝ) * ω
        push_cast; ring
      rw [← harg, hu (-(m : ℝ) * ω) τnm]
      simpa using hU_int (-m) τnm (u (-(m : ℝ) * ω))
    have hm_eq : u ((m : ℝ) * ω) = U 0 τnm (u (-(n : ℝ) * ω)) := by
      have harg : (-(n : ℝ) * ω) + (τnm : ℝ) = (m : ℝ) * ω := by
        change -(n : ℝ) * ω + ((n + m : ℕ) : ℝ) * ω = (m : ℝ) * ω
        push_cast; ring
      rw [← harg, hu (-(n : ℝ) * ω) τnm]
      simpa using hU_int (-n) τnm (u (-(n : ℝ) * ω))
    rw [hn_eq, hm_eq, dist_comm (u (-(n : ℝ) * ω)) (u (-(m : ℝ) * ω))]
    exact hM τnm _ _
  have hint_comp : IsCompact (closure (Set.range fun k : ℤ ↦ u ((k : ℝ) * ω))) := by
    have hrange : (Set.range fun k : ℤ ↦ u ((k : ℝ) * ω)) =
        (Set.range fun n : ℕ ↦ u ((n : ℝ) * ω)) ∪
          (Set.range fun n : ℕ ↦ u (-(n : ℝ) * ω)) := by
      ext x
      simp only [Set.mem_range, Set.mem_union]
      constructor
      · rintro ⟨k, rfl⟩
        cases k with
        | ofNat n => exact Or.inl ⟨n, by simp⟩
        | negSucc n => exact Or.inr ⟨n + 1, by push_cast; ring_nf⟩
      · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
        · exact ⟨(n : ℤ), by simp⟩
        · exact ⟨-(n : ℤ), by push_cast; ring_nf⟩
    rw [hrange, closure_union]
    exact hpos_comp.union hneg_comp
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let k : ℤ := ⌊t₀ / ω⌋ - 1
    have hk_lt : (k : ℝ) * ω < t₀ := by
      have hfl : ((⌊t₀ / ω⌋ : ℤ) : ℝ) * ω ≤ t₀ := by
        simpa [div_mul_cancel₀ _ hω.ne'] using
          mul_le_mul_of_nonneg_right (Int.floor_le (t₀ / ω)) hω.le
      simp only [k, Int.cast_sub, Int.cast_one]
      linarith
    have hcont : ContinuousAt
        (fun t : ℝ ↦ U 0 (Real.toNNReal (t - (k : ℝ) * ω)) (u ((k : ℝ) * ω))) t₀ :=
      ((hU.2.2 0 (u ((k : ℝ) * ω))).comp
        (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).continuousAt
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hk_lt] with t ht
    have hnonneg : 0 ≤ t - (k : ℝ) * ω := by linarith [Set.mem_Ioi.1 ht]
    have harg : (k : ℝ) * ω + ((Real.toNNReal (t - (k : ℝ) * ω) : ℝ≥0) : ℝ) = t := by
      rw [Real.coe_toNNReal _ hnonneg]
      ring
    calc
      u t = u ((k : ℝ) * ω + ((Real.toNNReal (t - (k : ℝ) * ω) : ℝ≥0) : ℝ)) := by rw [harg]
      _ = U ((k : ℝ) * ω) (Real.toNNReal (t - (k : ℝ) * ω)) (u ((k : ℝ) * ω)) :=
          hu ((k : ℝ) * ω) _
      _ = U 0 (Real.toNNReal (t - (k : ℝ) * ω)) (u ((k : ℝ) * ω)) :=
          hU_int k _ _
  have hu_bdd : ∃ C, ∀ t₁ t₂ : ℝ, dist (u t₁) (u t₂) ≤ C := by
    let K_Z : Set X := closure (Set.range fun k : ℤ ↦ u ((k : ℝ) * ω))
    have hprod_comp : IsCompact (Set.Icc (0 : ℝ≥0) (NNReal.mk ω hω.le) ×ˢ K_Z) :=
      isCompact_Icc.prod hint_comp
    have himg_comp : IsCompact ((fun p : ℝ≥0 × X ↦ U 0 p.1 p.2) ''
        (Set.Icc (0 : ℝ≥0) (NNReal.mk ω hω.le) ×ˢ K_Z)) :=
      hprod_comp.image (continuous_process_uncurry hU hM_pos hM)
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 himg_comp.isBounded
    refine ⟨C, fun t₁ t₂ ↦ ?_⟩
    have hmem : ∀ t : ℝ, u t ∈ (fun p : ℝ≥0 × X ↦ U 0 p.1 p.2) ''
        (Set.Icc (0 : ℝ≥0) (NNReal.mk ω hω.le) ×ˢ K_Z) := by
      intro t
      let k : ℤ := ⌊t / ω⌋
      have hσ_ge : 0 ≤ t - (k : ℝ) * ω := by
        have hfl : ((k : ℤ) : ℝ) * ω ≤ t := by
          simpa [div_mul_cancel₀ _ hω.ne'] using
            mul_le_mul_of_nonneg_right (Int.floor_le (t / ω)) hω.le
        linarith
      have hσ_le : t - (k : ℝ) * ω ≤ ω := by
        have hfl : t < ((k : ℤ) + 1) * ω := by
          simpa [div_mul_cancel₀ _ hω.ne'] using
            mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / ω)) hω
        linarith
      let σ : ℝ≥0 := NNReal.mk (t - (k : ℝ) * ω) hσ_ge
      refine ⟨(σ, u ((k : ℝ) * ω)),
        ⟨⟨bot_le, NNReal.coe_le_coe.1 hσ_le⟩, subset_closure ⟨k, rfl⟩⟩, ?_⟩
      have harg : (k : ℝ) * ω + (σ : ℝ) = t := by
        change (k : ℝ) * ω + (t - (k : ℝ) * ω) = t
        ring
      calc
        U 0 σ (u ((k : ℝ) * ω)) = U ((k : ℝ) * ω) σ (u ((k : ℝ) * ω)) := (hU_int k σ _).symm
        _ = u ((k : ℝ) * ω + (σ : ℝ)) := (hu ((k : ℝ) * ω) σ).symm
        _ = u t := by rw [harg]
    exact hC (hmem t₁) (hmem t₂)
  let ub : ℝ →ᵇ X := ⟨⟨u, hu_cont⟩, hu_bdd⟩
  let D₂ : Set ℝ := {t : ℝ | ∃ n : ℤ, t = n * ω}
  have hD₂_comp : IsCompact
      (closure ((fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ ub).restrictNonneg) '' D₂)) := by
    have himg : (fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ ub).restrictNonneg) '' D₂ =
        Set.range (fun n : ℤ ↦
          (BoundedContinuousFunction.shift ((n : ℝ) * ω) ub).restrictNonneg) := by
      ext f
      simp [D₂]
    rw [himg]
    refine lemma_3_2_relCompact (M := M) (fun n m ↦ ?_) hint_comp
    rw [BoundedContinuousFunction.dist_le (mul_nonneg hM_pos.le dist_nonneg)]
    intro τ
    have hn_eq : (BoundedContinuousFunction.shift ((n : ℝ) * ω) ub).restrictNonneg τ =
        U 0 τ (u ((n : ℝ) * ω)) := by
      have harg : (τ : ℝ) + (n : ℝ) * ω = (n : ℝ) * ω + (τ : ℝ) := add_comm _ _
      change u ((τ : ℝ) + (n : ℝ) * ω) = _
      rw [harg, hu ((n : ℝ) * ω) τ, hU_int n τ _]
    have hm_eq : (BoundedContinuousFunction.shift ((m : ℝ) * ω) ub).restrictNonneg τ =
        U 0 τ (u ((m : ℝ) * ω)) := by
      have harg : (τ : ℝ) + (m : ℝ) * ω = (m : ℝ) * ω + (τ : ℝ) := add_comm _ _
      change u ((τ : ℝ) + (m : ℝ) * ω) = _
      rw [harg, hu ((m : ℝ) * ω) τ, hU_int m τ _]
    rw [hn_eq, hm_eq]
    exact hM τ _ _
  exact ((corollary_4_1 ub isRelativelyDenseNonneg_univ (isRelativelyDense_zsmul hω)).out 3 1).1
    hD₂_comp

/-- **Haraux's periodic process theorem (positive trajectories, part (ii))**: if `U` is an
`ω`-periodic (`ω > 0`) bounded process on a complete metric space `X` and `u : ℝ≥0 → X` is a
positive trajectory of `U` such that `{u (n • ω) | n ∈ ℕ}` is relatively compact in `X`, then
`u` is asymptotically almost periodic. -/
theorem corollary_4_5_positive {X : Type*} [MetricSpace X] [CompleteSpace X]
    {U : ℝ → ℝ≥0 → X → X} (hU : IsProcess U) {ω : ℝ≥0}
    (hper : IsPeriodicProcess U (ω : ℝ)) (hbdd : IsBoundedProcess U)
    {u : ℝ≥0 → X} (hu : IsProcessPositiveTrajectory U u)
    (hpos_comp : IsCompact (closure (Set.range fun n : ℕ ↦ u (n • ω)))) :
    IsAsymptoticallyAlmostPeriodic u := by
  have hω : 0 < ω := NNReal.coe_pos.mp hper.1
  obtain ⟨hω_pos, hU_per⟩ := hper
  obtain ⟨M, hM1, hM⟩ := hbdd
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hU_nat : ∀ (n : ℕ) (τ : ℝ≥0) (x : X), U ((n • ω : ℝ≥0) : ℝ) τ x = U 0 τ x := by
    intro n τ x
    have hcast : ((n • ω : ℝ≥0) : ℝ) = (n : ℤ) * (ω : ℝ) := by simp
    rw [hcast]
    simpa using isPeriodicProcess_int_mul hU_per (n : ℤ) 0 τ x
  have hu_cont : Continuous u := by
    have heq : u = fun t : ℝ≥0 ↦ U 0 t (u 0) := funext fun t ↦ by simpa using hu 0 t
    rw [heq]
    exact hU.2.2 0 (u 0)
  have hu_bdd : ∃ C, ∀ t₁ t₂ : ℝ≥0, dist (u t₁) (u t₂) ≤ C := by
    let K_N : Set X := closure (Set.range fun n : ℕ ↦ u (n • ω))
    have hprod_comp : IsCompact (Set.Icc (0 : ℝ≥0) ω ×ˢ K_N) := isCompact_Icc.prod hpos_comp
    have himg_comp : IsCompact
        ((fun p : ℝ≥0 × X ↦ U 0 p.1 p.2) '' (Set.Icc (0 : ℝ≥0) ω ×ˢ K_N)) :=
      hprod_comp.image (continuous_process_uncurry hU hM_pos hM)
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 himg_comp.isBounded
    refine ⟨C, fun t₁ t₂ ↦ ?_⟩
    have hmem : ∀ t : ℝ≥0, u t ∈ (fun p : ℝ≥0 × X ↦ U 0 p.1 p.2) ''
        (Set.Icc (0 : ℝ≥0) ω ×ˢ K_N) := by
      intro t
      let n : ℕ := ⌊(t : ℝ) / (ω : ℝ)⌋₊
      have hn_le : ((n • ω : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
        have hfl_div : (n : ℝ) ≤ (t : ℝ) / (ω : ℝ) :=
          Nat.floor_le (div_nonneg t.coe_nonneg hω_pos.le)
        have hfl := mul_le_mul_of_nonneg_right hfl_div hω_pos.le
        rw [div_mul_cancel₀ _ hω_pos.ne'] at hfl
        simpa [NNReal.coe_nsmul, nsmul_eq_mul] using hfl
      have ht_lt : (t : ℝ) < (((n + 1 : ℕ) • ω : ℝ≥0) : ℝ) := by
        have hfl_div : (t : ℝ) / (ω : ℝ) < ((n : ℝ) + 1) :=
          Nat.lt_floor_add_one ((t : ℝ) / (ω : ℝ))
        have hfl := mul_lt_mul_of_pos_right hfl_div hω_pos
        rw [add_mul, div_mul_cancel₀ _ hω_pos.ne', one_mul] at hfl
        simpa [NNReal.coe_nsmul, nsmul_eq_mul, add_mul, one_mul] using hfl
      let σ : ℝ≥0 := t - n • ω
      have hσ_le : σ ≤ ω := by
        rw [← NNReal.coe_le_coe, NNReal.coe_sub (NNReal.coe_le_coe.1 hn_le),
          NNReal.coe_nsmul, nsmul_eq_mul]
        have ht_lt' : (t : ℝ) < ((n : ℝ) + 1) * (ω : ℝ) := by
          simpa [NNReal.coe_nsmul, nsmul_eq_mul] using ht_lt
        linarith
      refine ⟨(σ, u (n • ω)), ⟨⟨bot_le, hσ_le⟩, subset_closure ⟨n, rfl⟩⟩, ?_⟩
      have harg : n • ω + σ = t := add_tsub_cancel_of_le (NNReal.coe_le_coe.1 hn_le)
      calc
        U 0 σ (u (n • ω)) = U ((n • ω : ℝ≥0) : ℝ) σ (u (n • ω)) := (hU_nat n σ _).symm
        _ = u (n • ω + σ) := (hu (n • ω) σ).symm
        _ = u t := by rw [harg]
    exact hC (hmem t₁) (hmem t₂)
  let ub : ℝ≥0 →ᵇ X := ⟨⟨u, hu_cont⟩, hu_bdd⟩
  let D : Set ℝ≥0 := {t : ℝ≥0 | ∃ n : ℕ, t = n • ω}
  have hD_comp : IsCompact
      (closure ((fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ ub) '' D)) := by
    have himg : (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ ub) '' D =
        Set.range (fun n : ℕ ↦ BoundedContinuousFunction.shiftNonneg (n • ω) ub) := by
      ext f
      simp [D]
    rw [himg]
    refine lemma_3_2_relCompact (M := M) (fun n m ↦ ?_) hpos_comp
    rw [BoundedContinuousFunction.dist_le (mul_nonneg hM_pos.le dist_nonneg)]
    intro τ
    have hn_eq : BoundedContinuousFunction.shiftNonneg (n • ω) ub τ = U 0 τ (u (n • ω)) := by
      change u (τ + n • ω) = _
      rw [add_comm, hu (n • ω) τ, hU_nat n τ _]
    have hm_eq : BoundedContinuousFunction.shiftNonneg (m • ω) ub τ = U 0 τ (u (m • ω)) := by
      change u (τ + m • ω) = _
      rw [add_comm, hu (m • ω) τ, hU_nat m τ _]
    rw [hn_eq, hm_eq]
    exact hM τ _ _
  exact (corollary_4_3 ub (isRelativelyDenseNonneg_nsmul hω)).2 hD_comp

end EvolutionProcesses

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Time-periodic evolution process `U t τ x = x + Real.sin (t + τ) - Real.sin t` on `ℝ`
associated with the `2π`-periodic ODE `x'(t) = cos t`. -/
noncomputable def periodicForcingProcess (t : ℝ) (τ : ℝ≥0) (x : ℝ) : ℝ :=
  x + Real.sin (t + (τ : ℝ)) - Real.sin t

/-- Evaluation formula for `periodicForcingProcess`. -/
@[simp, grind =]
theorem periodicForcingProcess_apply (t : ℝ) (τ : ℝ≥0) (x : ℝ) :
    periodicForcingProcess t τ x = x + Real.sin (t + (τ : ℝ)) - Real.sin t := by
  rfl

/-- `periodicForcingProcess` is a `2π`-periodic bounded Dafermos process on `ℝ` whose complete
trajectory `u t = Real.sin t` is non-degenerate and Bohr almost periodic by
`corollary_4_5_complete`. -/
theorem periodicForcingTrajectory_isAlmostPeriodic :
    IsProcess periodicForcingProcess ∧
      IsPeriodicProcess periodicForcingProcess (2 * Real.pi) ∧
      IsBoundedProcess periodicForcingProcess ∧
      IsProcessCompleteTrajectory periodicForcingProcess Real.sin ∧
      IsAlmostPeriodic Real.sin ∧
      Real.sin 0 ≠ Real.sin (Real.pi / 2) := by
  have hU : IsProcess periodicForcingProcess :=
    ⟨fun t x ↦ by simp [periodicForcingProcess_apply],
     fun t σ τ x ↦ by
       simp only [periodicForcingProcess_apply, NNReal.coe_add]
       ring_nf,
     fun t x ↦ (continuous_const.add
       (Real.continuous_sin.comp (continuous_const.add NNReal.continuous_coe))).sub
       continuous_const⟩
  have hper : IsPeriodicProcess periodicForcingProcess (2 * Real.pi) :=
    ⟨Real.two_pi_pos, fun t τ x ↦ by
      have h1 : Real.sin ((t + 2 * Real.pi) + (τ : ℝ)) = Real.sin (t + (τ : ℝ)) := by
        have harg : (t + 2 * Real.pi) + (τ : ℝ) = (t + (τ : ℝ)) + 2 * Real.pi := by ring
        rw [harg, Real.sin_add_two_pi]
      simp only [periodicForcingProcess_apply, h1, Real.sin_add_two_pi]⟩
  have hbdd : IsBoundedProcess periodicForcingProcess :=
    ⟨1, le_rfl, fun τ x₁ x₂ ↦ by
      rw [one_mul, Real.dist_eq, Real.dist_eq]
      simp only [periodicForcingProcess_apply]
      ring_nf
      exact le_rfl⟩
  have hu_traj : IsProcessCompleteTrajectory periodicForcingProcess Real.sin := fun t τ ↦ by
    simp only [periodicForcingProcess_apply]
    ring
  have hneg_comp : IsCompact
      (closure (Set.range fun n : ℕ ↦ Real.sin (-(n : ℝ) * (2 * Real.pi)))) := by
    have hsub : (Set.range fun n : ℕ ↦ Real.sin (-(n : ℝ) * (2 * Real.pi))) ⊆ Set.Icc (-1) 1 := by
      rintro _ ⟨n, rfl⟩
      exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    exact IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
      (closure_minimal hsub isClosed_Icc)
  have hne : Real.sin 0 ≠ Real.sin (Real.pi / 2) := by
    simp [Real.sin_zero, Real.sin_pi_div_two]
  exact ⟨hU, hper, hbdd, hu_traj,
    corollary_4_5_complete hU hper hbdd hu_traj hneg_comp, hne⟩

/-- Nontrivial `2π`-periodic positive trajectory `u t = Real.sin (t : ℝ)` of
`periodicForcingProcess`, satisfying all hypotheses and conclusions of
`corollary_4_5_positive`. -/
theorem periodicForcingPositiveTrajectory_isAsymptoticallyAlmostPeriodic :
    let u : ℝ≥0 → ℝ := fun t ↦ Real.sin (t : ℝ)
    IsProcessPositiveTrajectory periodicForcingProcess u ∧
      IsAsymptoticallyAlmostPeriodic u ∧
      u 0 ≠ u (NNReal.mk (Real.pi / 2) (by positivity)) := by
  intro u
  let ω : ℝ≥0 := NNReal.mk (2 * Real.pi) Real.two_pi_pos.le
  obtain ⟨hU, hper, hbdd, _, _, _⟩ := periodicForcingTrajectory_isAlmostPeriodic
  have hu_traj : IsProcessPositiveTrajectory periodicForcingProcess u := fun t τ ↦ by
    simp only [u, periodicForcingProcess_apply, NNReal.coe_add]
    ring
  have hpos_comp : IsCompact (closure (Set.range fun n : ℕ ↦ u (n • ω))) := by
    have hsub : (Set.range fun n : ℕ ↦ u (n • ω)) ⊆ Set.Icc (-1) 1 := by
      rintro _ ⟨n, rfl⟩
      exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    exact IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
      (closure_minimal hsub isClosed_Icc)
  have haap : IsAsymptoticallyAlmostPeriodic u :=
    corollary_4_5_positive hU (ω := ω) hper hbdd hu_traj hpos_comp
  have hne : u 0 ≠ u (NNReal.mk (Real.pi / 2) (by positivity)) := by
    simp [u, Real.sin_zero, Real.sin_pi_div_two]
  exact ⟨hu_traj, haap, hne⟩

end NonVacuityWitnesses

end Papers.arxiv_2301_00263
