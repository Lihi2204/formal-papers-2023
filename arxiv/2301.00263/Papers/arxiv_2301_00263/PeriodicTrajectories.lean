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
public import Papers.arxiv_2301_00263.DynamicalSystems

/-!
# Periodic Trajectories and Backward Uniqueness (`arXiv:2301.00263v1`)

Formalization of Section 5 (Bochner's Criterion in the Periodic Case: Corollaries 5.4 and 5.7)
of Philippe Cieutat, *On Bochner's almost-periodicity criterion* (`arXiv:2301.00263v1`), together
with concrete unitary circle-rotation non-vacuity witnesses on `ℂ`.

## Main declarations

* **Periodic trajectories of dynamical systems (Section 5)**: `corollary_5_4_positive`,
  `corollary_5_4_complete`, `corollary_5_4_exists_periodic`.
* **Backward uniqueness and extendability (Section 5)**: `HasBackwardUniqueness`,
  `hasBackwardUniqueness_def`, `hasBackwardUniqueness_iff`, `hasBackwardUniqueness_iff_injective`,
  `IsExtendableToPeriodicCompleteTrajectory`, `isExtendableToPeriodicCompleteTrajectory_def`,
  `isExtendableToPeriodicCompleteTrajectory_iff`, `corollary_5_7_positive`,
  `corollary_5_7_complete`.
* **Intended-domain non-vacuity witnesses**: `circleRotationSemigroup`,
  `circleRotationSemigroup_apply`, `circleRotationSemigroup_isDynamicalSystem`,
  `circleRotationOrbit_isPeriodic`, `circleRotationPositiveOrbit_isExtendable`.

## Source correspondence

* Source: `main.tex` (`arXiv:2301.00263v1`),
  Section 5:
  - Corollary 5.4  (`corollary_5_4_positive`, `corollary_5_4_complete`,
    `corollary_5_4_exists_periodic`): compactness and equicontinuity characterizations of
    eventual periodicity for positive trajectories, periodicity for complete trajectories, and
    existence of periodic complete trajectories.
  - Backward uniqueness and extendability (`HasBackwardUniqueness`,
    `hasBackwardUniqueness_iff_injective`, `IsExtendableToPeriodicCompleteTrajectory`).
  - Corollary 5.7 (`corollary_5_7_positive`, `corollary_5_7_complete`): periodicity on `ℝ≥0` and
    extendability to a periodic complete trajectory under backward uniqueness.
  - Concrete unitary rotation flow witnesses on `ℂ` (`circleRotationSemigroup`,
    `circleRotationSemigroup_isDynamicalSystem`, `circleRotationOrbit_isPeriodic`,
    `circleRotationPositiveOrbit_isExtendable`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00263

open Filter Metric Set Topology

open scoped BoundedContinuousFunction NNReal

/-! ### Section 5: Periodic Trajectories and Backward Uniqueness -/

section PeriodicTrajectories

/-- **Eventual periodicity of positive trajectories (part (i))**: if `(S t)_{t ≥ 0}` is a
dynamical system on a complete metric space `X` and `u : ℝ≥0 → X` is a positive trajectory, then
`u` is `ω`-periodic on `[t₀, ∞)` for some `ω > 0` and `t₀ ≥ 0` if and only if `Set.range u` is
compact and `(S t)_{t ≥ 0}` is equicontinuous on `Set.range u`. -/
theorem corollary_5_4_positive {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) {u : ℝ≥0 → X}
    (hu : IsPositiveTrajectory S u) :
    (∃ ω > 0, ∃ t₀ : ℝ≥0, IsEventuallyPeriodicOn u ω t₀) ↔
      IsCompact (Set.range u) ∧ IsEquicontinuousOn S (Set.range u) := by
  constructor
  · rintro ⟨ω, hω, t₀, hper⟩
    have hrange_eq : Set.range u = u '' Set.Icc 0 (t₀ + ω) := by
      refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
      rintro _ ⟨t, rfl⟩
      rcases le_total t (t₀ + ω) with hle | hge
      · exact ⟨t, ⟨bot_le, hle⟩, rfl⟩
      · let v : ℝ → X := periodicExtension u t₀ ω hω
        have hv_per : Function.Periodic v (ω : ℝ) := periodicExtension_periodic u t₀ hω
        have hω_pos : (0 : ℝ) < ω := NNReal.coe_pos.mpr hω
        let k : ℤ := ⌊((t : ℝ) - (t₀ : ℝ)) / (ω : ℝ)⌋
        have hk_ge : (t₀ : ℝ) ≤ (t : ℝ) - (k : ℝ) * (ω : ℝ) := by
          have hfl := mul_le_mul_of_nonneg_right
            (Int.floor_le (((t : ℝ) - (t₀ : ℝ)) / (ω : ℝ))) hω_pos.le
          rw [div_mul_cancel₀ _ hω_pos.ne'] at hfl
          linarith
        have hk_lt : (t : ℝ) - (k : ℝ) * (ω : ℝ) < (t₀ : ℝ) + (ω : ℝ) := by
          have hfl := mul_lt_mul_of_pos_right
            (Int.lt_floor_add_one (((t : ℝ) - (t₀ : ℝ)) / (ω : ℝ))) hω_pos
          rw [add_mul, div_mul_cancel₀ _ hω_pos.ne', one_mul] at hfl
          linarith
        let s : ℝ≥0 := NNReal.mk ((t : ℝ) - (k : ℝ) * (ω : ℝ)) (t₀.coe_nonneg.trans hk_ge)
        have hs_ge : t₀ ≤ s := NNReal.coe_le_coe.1 hk_ge
        have hs_le : s ≤ t₀ + ω := NNReal.coe_le_coe.1 hk_lt.le
        have hv_s : v (s : ℝ) = u s :=
          periodicExtension_eq_of_le hω (isEventuallyPeriodicOn_iff.1 hper) hs_ge
        have hv_t : v (t : ℝ) = u t :=
          periodicExtension_eq_of_le hω (isEventuallyPeriodicOn_iff.1 hper) (le_self_add.trans hge)
        have hv_eq : v (s : ℝ) = v (t : ℝ) := by
          have harg : (t : ℝ) = (s : ℝ) + (k : ℝ) * (ω : ℝ) := by
            change (t : ℝ) = ((t : ℝ) - (k : ℝ) * (ω : ℝ)) + (k : ℝ) * (ω : ℝ)
            ring
          rw [harg, hv_per.int_mul k (s : ℝ)]
        exact ⟨s, ⟨bot_le, hs_le⟩, hv_s.symm.trans (hv_eq.trans hv_t)⟩
    have hcomp : IsCompact (Set.range u) := by
      rw [hrange_eq]
      exact isCompact_Icc.image (hu.continuous hS)
    have haap : IsAsymptoticallyAlmostPeriodic u :=
      (remark_5_3_asymptoticallyAlmostPeriodic hω (hu.continuous hS) hper).1
    have heq : IsEquicontinuousOn S (Set.range u) := by
      have hcl : closure (Set.range u) = Set.range u := hcomp.isClosed.closure_eq
      rw [← hcl]
      exact (corollary_3_5 hS hu (by rwa [hcl])).1 haap
    exact ⟨hcomp, heq⟩
  · rintro ⟨hcomp, heq⟩
    obtain ⟨Cu, hCu⟩ := Metric.isBounded_iff.1 hcomp.isBounded
    let ub : ℝ≥0 →ᵇ X := ⟨⟨u, hu.continuous hS⟩,
      ⟨Cu, fun t₁ t₂ ↦ hCu (Set.mem_range_self t₁) (Set.mem_range_self t₂)⟩⟩
    let Φ : Set.range u → ℝ≥0 →ᵇ X := fun x ↦
      { toFun := fun t : ℝ≥0 ↦ S t x.1
        continuous_toFun := hS.continuous_orbit x.1
        map_bounded' := by
          obtain ⟨s, hs⟩ := x.2
          refine ⟨Cu, fun t₁ t₂ ↦ ?_⟩
          have hm1 : S t₁ x.1 ∈ Set.range u :=
            ⟨s + t₁, by rw [← hs, isPositiveTrajectory_iff.1 hu s t₁]⟩
          have hm2 : S t₂ x.1 ∈ Set.range u :=
            ⟨s + t₂, by rw [← hs, isPositiveTrajectory_iff.1 hu s t₂]⟩
          exact hCu hm1 hm2 }
    have hΦ_cont : Continuous Φ := by
      rw [Metric.continuous_iff]
      intro x₀ ε hε
      obtain ⟨δ, hδ, hbound⟩ := isEquicontinuousOn_iff.1 heq (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun x hx ↦ lt_of_le_of_lt
        ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t ↦ ?_) (half_lt_self hε)⟩
      exact hbound x.1 x.2 x₀.1 x₀.2 hx.le t
    have hrange_shift : Set.range (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ ub) =
        Set.range Φ := by
      ext f
      simp only [Set.mem_range]
      constructor
      · rintro ⟨τ, rfl⟩
        refine ⟨⟨u τ, Set.mem_range_self τ⟩, ?_⟩
        ext t
        change S t (u τ) = u (t + τ)
        rw [add_comm, isPositiveTrajectory_iff.1 hu τ t]
      · rintro ⟨⟨_, τ, rfl⟩, rfl⟩
        refine ⟨τ, ?_⟩
        ext t
        change u (t + τ) = S t (u τ)
        rw [add_comm, isPositiveTrajectory_iff.1 hu τ t]
    rw [show (∃ ω > 0, ∃ t₀ : ℝ≥0, IsEventuallyPeriodicOn u ω t₀) ↔
      ∃ ω > 0, ∃ t₀ : ℝ≥0, IsEventuallyPeriodicOn ub ω t₀ from Iff.rfl,
      corollary_5_2 ub, hrange_shift]
    exact @isCompact_range _ _ _ _ (isCompact_iff_compactSpace.1 hcomp) Φ hΦ_cont

private lemma periodic_range_eq_image_Icc {X : Type*} {u : ℝ → X} {ω : ℝ}
    (hω : 0 < ω) (hper : Function.Periodic u ω) :
    Set.range u = u '' Set.Icc 0 ω := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  let k : ℤ := ⌊t / ω⌋
  have hk_ge : 0 ≤ t - (k : ℝ) * ω := by
    have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (t / ω)) hω.le
    rw [div_mul_cancel₀ _ hω.ne'] at hfl
    linarith
  have hk_le : t - (k : ℝ) * ω ≤ ω := by
    have hfl := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / ω)) hω
    rw [add_mul, div_mul_cancel₀ _ hω.ne', one_mul] at hfl
    linarith
  exact ⟨t - (k : ℝ) * ω, ⟨hk_ge, hk_le⟩, by simpa using hper.sub_int_mul_eq (x := t) k⟩

private lemma periodic_range_restrictNonneg {X : Type*} {v : ℝ → X} {ω : ℝ}
    (hω : 0 < ω) (hv_per : Function.Periodic v ω) :
    Set.range (fun t : ℝ≥0 ↦ v (t : ℝ)) = Set.range v := by
  refine Set.Subset.antisymm (fun _ ⟨t, ht⟩ ↦ ⟨(t : ℝ), ht⟩) ?_
  rintro _ ⟨t, rfl⟩
  let k : ℤ := ⌊t / ω⌋
  have hk_ge : 0 ≤ t - (k : ℝ) * ω := by
    have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (t / ω)) hω.le
    rw [div_mul_cancel₀ _ hω.ne'] at hfl
    linarith
  exact ⟨NNReal.mk (t - (k : ℝ) * ω) hk_ge, hv_per.sub_int_mul_eq (x := t) k⟩

/-- **Periodicity of complete trajectories (part (ii))**: if `(S t)_{t ≥ 0}` is a dynamical system
on a complete metric space `X` and `u : ℝ → X` is a complete trajectory, then `u` is `ω`-periodic
for some `ω > 0` if and only if `Set.range u` is compact and `(S t)_{t ≥ 0}` is equicontinuous on
`Set.range u`. -/
theorem corollary_5_4_complete {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) {u : ℝ → X}
    (hu : IsCompleteTrajectory S u) :
    (∃ ω > 0, Function.Periodic u ω) ↔
      IsCompact (Set.range u) ∧ IsEquicontinuousOn S (Set.range u) := by
  constructor
  · rintro ⟨ω, hω, hper⟩
    have hcomp : IsCompact (Set.range u) := by
      rw [periodic_range_eq_image_Icc hω hper]
      exact isCompact_Icc.image (hu.continuous hS)
    have hap : IsAlmostPeriodic u := hper.isAlmostPeriodic hω (hu.continuous hS)
    have heq : IsEquicontinuousOn S (Set.range u) := by
      have hcl : closure (Set.range u) = Set.range u := hcomp.isClosed.closure_eq
      rw [← hcl]
      exact (corollary_3_3 hS hu (by rwa [hcl])).1 hap
    exact ⟨hcomp, heq⟩
  · rintro ⟨hcomp, heq⟩
    obtain ⟨Cu, hCu⟩ := Metric.isBounded_iff.1 hcomp.isBounded
    let ub : ℝ →ᵇ X := ⟨⟨u, hu.continuous hS⟩,
      ⟨Cu, fun t₁ t₂ ↦ hCu (Set.mem_range_self t₁) (Set.mem_range_self t₂)⟩⟩
    let Φ : Set.range u → ℝ≥0 →ᵇ X := fun x ↦
      { toFun := fun t : ℝ≥0 ↦ S t x.1
        continuous_toFun := hS.continuous_orbit x.1
        map_bounded' := by
          obtain ⟨s, hs⟩ := x.2
          refine ⟨Cu, fun t₁ t₂ ↦ ?_⟩
          have hm1 : S t₁ x.1 ∈ Set.range u :=
            ⟨s + (t₁ : ℝ), by rw [← hs, isCompleteTrajectory_iff.1 hu s t₁]⟩
          have hm2 : S t₂ x.1 ∈ Set.range u :=
            ⟨s + (t₂ : ℝ), by rw [← hs, isCompleteTrajectory_iff.1 hu s t₂]⟩
          exact hCu hm1 hm2 }
    have hΦ_cont : Continuous Φ := by
      rw [Metric.continuous_iff]
      intro x₀ ε hε
      obtain ⟨δ, hδ, hbound⟩ := isEquicontinuousOn_iff.1 heq (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun x hx ↦ lt_of_le_of_lt
        ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t ↦ ?_) (half_lt_self hε)⟩
      exact hbound x.1 x.2 x₀.1 x₀.2 hx.le t
    have hrange_restr :
        Set.range (fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ ub).restrictNonneg) =
          Set.range Φ := by
      ext f
      simp only [Set.mem_range]
      constructor
      · rintro ⟨τ, rfl⟩
        refine ⟨⟨u τ, Set.mem_range_self τ⟩, ?_⟩
        ext t
        change S t (u τ) = u ((t : ℝ) + τ)
        rw [add_comm, isCompleteTrajectory_iff.1 hu τ t]
      · rintro ⟨⟨_, τ, rfl⟩, rfl⟩
        refine ⟨τ, ?_⟩
        ext t
        change u ((t : ℝ) + τ) = S t (u τ)
        rw [add_comm, isCompleteTrajectory_iff.1 hu τ t]
    rw [show (∃ ω > 0, Function.Periodic u ω) ↔ ∃ ω > 0, Function.Periodic ub ω from Iff.rfl]
    refine ((corollary_5_1 ub).out 3 1).1 ?_
    rw [hrange_restr]
    exact @isCompact_range _ _ _ _ (isCompact_iff_compactSpace.1 hcomp) Φ hΦ_cont

private lemma periodicExtension_isCompleteTrajectory {X : Type*} {S : ℝ≥0 → X → X}
    {u : ℝ≥0 → X} (hu : IsPositiveTrajectory S u) {t₀ ω : ℝ≥0} (hω : 0 < ω)
    (hper : IsEventuallyPeriodicOn u ω t₀) :
    IsCompleteTrajectory S (periodicExtension u t₀ ω hω) := by
  rw [isCompleteTrajectory_iff]
  intro t τ
  let v : ℝ → X := periodicExtension u t₀ ω hω
  have hv_per : Function.Periodic v (ω : ℝ) := periodicExtension_periodic u t₀ hω
  have hω_pos : (0 : ℝ) < ω := NNReal.coe_pos.mpr hω
  obtain ⟨n, hn⟩ := exists_nat_ge (((t₀ : ℝ) - t) / (ω : ℝ))
  have htn_ge : (t₀ : ℝ) ≤ t + (n : ℝ) * (ω : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hn hω_pos.le
    rw [div_mul_cancel₀ _ hω_pos.ne'] at hmul
    linarith
  let s : ℝ≥0 := NNReal.mk (t + (n : ℝ) * (ω : ℝ)) (t₀.coe_nonneg.trans htn_ge)
  have hs_ge : t₀ ≤ s := NNReal.coe_le_coe.1 htn_ge
  have hv_shift1 : v (t + (τ : ℝ)) = v ((s + τ : ℝ≥0) : ℝ) := by
    have harg : ((s + τ : ℝ≥0) : ℝ) = (t + (τ : ℝ)) + (n : ℤ) * (ω : ℝ) := by
      change (t + (n : ℝ) * (ω : ℝ)) + (τ : ℝ) = (t + (τ : ℝ)) + (n : ℤ) * (ω : ℝ)
      push_cast; ring
    rw [harg]
    exact (hv_per.int_mul n (t + (τ : ℝ))).symm
  have hv_shift2 : v t = v (s : ℝ) := by
    have harg : (s : ℝ) = t + (n : ℤ) * (ω : ℝ) := by
      change t + (n : ℝ) * (ω : ℝ) = t + (n : ℤ) * (ω : ℝ)
      push_cast; ring
    rw [harg]
    exact (hv_per.int_mul n t).symm
  change v (t + (τ : ℝ)) = S τ (v t)
  rw [hv_shift1, hv_shift2]
  change periodicExtension u t₀ ω hω ↑(s + τ) = S τ (periodicExtension u t₀ ω hω ↑s)
  rw [periodicExtension_eq_of_le hω (isEventuallyPeriodicOn_iff.1 hper) (hs_ge.trans le_self_add),
    isPositiveTrajectory_iff.1 hu s τ,
    periodicExtension_eq_of_le hω (isEventuallyPeriodicOn_iff.1 hper) hs_ge]

/-- **Existence of periodic complete trajectories (part (iii))**: a dynamical system
`(S t)_{t ≥ 0}` on a complete metric space `X` admits a periodic complete trajectory (with
positive period) if and only if it admits a positive trajectory `u` with compact range on which
`(S t)_{t ≥ 0}` is equicontinuous. -/
theorem corollary_5_4_exists_periodic {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) :
    (∃ (v : ℝ → X) (ω : ℝ), 0 < ω ∧ Function.Periodic v ω ∧ IsCompleteTrajectory S v) ↔
      ∃ u : ℝ≥0 → X, IsPositiveTrajectory S u ∧ IsCompact (Set.range u) ∧
        IsEquicontinuousOn S (Set.range u) := by
  constructor
  · rintro ⟨v, ω, hω, hv_per, hv_traj⟩
    refine ⟨fun t : ℝ≥0 ↦ v (t : ℝ), hv_traj.restrictNonneg_isPositiveTrajectory, ?_⟩
    rw [periodic_range_restrictNonneg hω hv_per]
    exact (corollary_5_4_complete hS hv_traj).1 ⟨ω, hω, hv_per⟩
  · rintro ⟨u, hu_traj, hcomp, heq⟩
    obtain ⟨ω, hω, t₀, hper⟩ := (corollary_5_4_positive hS hu_traj).2 ⟨hcomp, heq⟩
    exact ⟨periodicExtension u t₀ ω hω, (ω : ℝ), NNReal.coe_pos.mpr hω,
      periodicExtension_periodic u t₀ hω,
      periodicExtension_isCompleteTrajectory hu_traj hω hper⟩

/-- A dynamical system `(S t)_{t ≥ 0}` has the **backward uniqueness property** if any two
positive trajectories agreeing at some `t₀ ≥ 0` coincide everywhere on `ℝ≥0`. -/
def HasBackwardUniqueness {X : Type*} (S : ℝ≥0 → X → X) : Prop :=
  ∀ (u₁ u₂ : ℝ≥0 → X), IsPositiveTrajectory S u₁ → IsPositiveTrajectory S u₂ →
    (∃ t₀ : ℝ≥0, u₁ t₀ = u₂ t₀) → u₁ = u₂

/-- Definitional unfolding of `HasBackwardUniqueness`. -/
theorem hasBackwardUniqueness_def {X : Type*} (S : ℝ≥0 → X → X) :
    HasBackwardUniqueness S =
      (∀ (u₁ u₂ : ℝ≥0 → X), IsPositiveTrajectory S u₁ → IsPositiveTrajectory S u₂ →
        (∃ t₀ : ℝ≥0, u₁ t₀ = u₂ t₀) → u₁ = u₂) := by
  rfl

/-- Characterization of `HasBackwardUniqueness`. -/
@[simp, grind =]
theorem hasBackwardUniqueness_iff {X : Type*} {S : ℝ≥0 → X → X} :
    HasBackwardUniqueness S ↔
      ∀ (u₁ u₂ : ℝ≥0 → X), IsPositiveTrajectory S u₁ → IsPositiveTrajectory S u₂ →
        (∃ t₀ : ℝ≥0, u₁ t₀ = u₂ t₀) → u₁ = u₂ := by
  rfl

/-- For a dynamical system `(S t)_{t ≥ 0}`, backward uniqueness holds if and only if `S t` is
injective for every `t : ℝ≥0`. -/
theorem hasBackwardUniqueness_iff_injective {X : Type*} [TopologicalSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) :
    HasBackwardUniqueness S ↔ ∀ t : ℝ≥0, Function.Injective (S t) := by
  rw [hasBackwardUniqueness_iff]
  constructor
  · intro hbu t x₁ x₂ htx
    have heq := hbu (fun s : ℝ≥0 ↦ S s x₁) (fun s : ℝ≥0 ↦ S s x₂)
      (hS.isPositiveTrajectory_orbit x₁) (hS.isPositiveTrajectory_orbit x₂) ⟨t, htx⟩
    simpa [hS.map_zero] using congrFun heq 0
  · intro hinj u₁ u₂ hu₁ hu₂ ⟨t₀, ht₀⟩
    ext t
    apply hinj t₀
    rw [← isPositiveTrajectory_iff.1 hu₁ t t₀, ← isPositiveTrajectory_iff.1 hu₂ t t₀,
      add_comm t t₀, isPositiveTrajectory_iff.1 hu₁ t₀ t,
      isPositiveTrajectory_iff.1 hu₂ t₀ t, ht₀]

/-- A positive trajectory `u : ℝ≥0 → X` is **extendable to a periodic complete trajectory** if
there exists a periodic complete trajectory `v : ℝ → X` (with positive period `ω > 0`) such that
`v (t : ℝ) = u t` for all `t : ℝ≥0`. -/
def IsExtendableToPeriodicCompleteTrajectory {X : Type*} (S : ℝ≥0 → X → X)
    (u : ℝ≥0 → X) : Prop :=
  ∃ (v : ℝ → X) (ω : ℝ), 0 < ω ∧ Function.Periodic v ω ∧ IsCompleteTrajectory S v ∧
    ∀ t : ℝ≥0, v (t : ℝ) = u t

/-- Definitional unfolding of `IsExtendableToPeriodicCompleteTrajectory`. -/
theorem isExtendableToPeriodicCompleteTrajectory_def {X : Type*} (S : ℝ≥0 → X → X)
    (u : ℝ≥0 → X) :
    IsExtendableToPeriodicCompleteTrajectory S u =
      (∃ (v : ℝ → X) (ω : ℝ), 0 < ω ∧ Function.Periodic v ω ∧ IsCompleteTrajectory S v ∧
        ∀ t : ℝ≥0, v (t : ℝ) = u t) := by
  rfl

/-- Characterization of `IsExtendableToPeriodicCompleteTrajectory`. -/
@[simp, grind =]
theorem isExtendableToPeriodicCompleteTrajectory_iff {X : Type*} {S : ℝ≥0 → X → X}
    {u : ℝ≥0 → X} :
    IsExtendableToPeriodicCompleteTrajectory S u ↔
      ∃ (v : ℝ → X) (ω : ℝ), 0 < ω ∧ Function.Periodic v ω ∧ IsCompleteTrajectory S v ∧
        ∀ t : ℝ≥0, v (t : ℝ) = u t := by
  rfl

/-- **Periodicity and extendability of positive trajectories under backward uniqueness
(part (i))**: if `(S t)_{t ≥ 0}` has backward uniqueness and `u : ℝ≥0 → X` is a positive
trajectory, then `u` is `ω`-periodic on `ℝ≥0` if and only if `Set.range u` is compact and
`(S t)_{t ≥ 0}` is equicontinuous on `Set.range u`; moreover, in this case `u` is extendable to a
periodic complete trajectory. -/
theorem corollary_5_7_positive {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) (hbu : HasBackwardUniqueness S)
    {u : ℝ≥0 → X} (hu : IsPositiveTrajectory S u) :
    ((∃ ω : ℝ≥0, 0 < ω ∧ ∀ t : ℝ≥0, u (t + ω) = u t) ↔
      IsCompact (Set.range u) ∧ IsEquicontinuousOn S (Set.range u)) ∧
    ((IsCompact (Set.range u) ∧ IsEquicontinuousOn S (Set.range u)) →
      IsExtendableToPeriodicCompleteTrajectory S u) := by
  have hback : (IsCompact (Set.range u) ∧ IsEquicontinuousOn S (Set.range u)) →
      (∃ ω : ℝ≥0, 0 < ω ∧ ∀ t : ℝ≥0, u (t + ω) = u t) ∧
        IsExtendableToPeriodicCompleteTrajectory S u := by
    rintro ⟨hcomp, heq⟩
    obtain ⟨ω, hω, t₀, hper⟩ := (corollary_5_4_positive hS hu).2 ⟨hcomp, heq⟩
    let v : ℝ → X := periodicExtension u t₀ ω hω
    have hv_traj : IsCompleteTrajectory S v := periodicExtension_isCompleteTrajectory hu hω hper
    have hv_rest_traj : IsPositiveTrajectory S (fun t : ℝ≥0 ↦ v (t : ℝ)) :=
      hv_traj.restrictNonneg_isPositiveTrajectory
    have hv_eq_u : (fun t : ℝ≥0 ↦ v (t : ℝ)) = u :=
      hasBackwardUniqueness_iff.1 hbu _ u hv_rest_traj hu
        ⟨t₀, periodicExtension_eq_of_le hω (isEventuallyPeriodicOn_iff.1 hper) le_rfl⟩
    have hu_per : ∀ t : ℝ≥0, u (t + ω) = u t := by
      intro t
      have h1 : v ((t + ω : ℝ≥0) : ℝ) = u (t + ω) := congrFun hv_eq_u (t + ω)
      have h2 : v (t : ℝ) = u t := congrFun hv_eq_u t
      rw [← h1, ← h2, NNReal.coe_add]
      exact periodicExtension_periodic u t₀ hω (t : ℝ)
    exact ⟨⟨ω, hω, hu_per⟩,
      isExtendableToPeriodicCompleteTrajectory_iff.2
        ⟨v, (ω : ℝ), NNReal.coe_pos.mpr hω, periodicExtension_periodic u t₀ hω,
          hv_traj, fun t ↦ congrFun hv_eq_u t⟩⟩
  refine ⟨⟨?_, fun hce ↦ (hback hce).1⟩, fun hce ↦ (hback hce).2⟩
  rintro ⟨ω, hω, hper⟩
  exact (corollary_5_4_positive hS hu).1 ⟨ω, hω, 0, isEventuallyPeriodicOn_iff.2 fun t _ ↦ hper t⟩

/-- **Periodicity of complete trajectories under backward uniqueness (part (ii))**: if
`(S t)_{t ≥ 0}` has backward uniqueness and `v : ℝ → X` is a complete trajectory, then `v` is
`ω`-periodic for some `ω > 0` if and only if `v (ℝ≥0)` is compact and `(S t)_{t ≥ 0}` is
equicontinuous on `v (ℝ≥0)`. -/
theorem corollary_5_7_complete {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) (hbu : HasBackwardUniqueness S)
    {v : ℝ → X} (hv : IsCompleteTrajectory S v) :
    (∃ ω > 0, Function.Periodic v ω) ↔
      IsCompact (Set.range fun t : ℝ≥0 ↦ v (t : ℝ)) ∧
        IsEquicontinuousOn S (Set.range fun t : ℝ≥0 ↦ v (t : ℝ)) := by
  let u : ℝ≥0 → X := fun t ↦ v (t : ℝ)
  have hu : IsPositiveTrajectory S u := hv.restrictNonneg_isPositiveTrajectory
  constructor
  · rintro ⟨ω, hω, hv_per⟩
    rw [periodic_range_restrictNonneg hω hv_per]
    exact (corollary_5_4_complete hS hv).1 ⟨ω, hω, hv_per⟩
  · rintro ⟨hcomp, heq⟩
    obtain ⟨w, ω, hω, hw_per, hw_traj, hw_eq⟩ :=
      isExtendableToPeriodicCompleteTrajectory_iff.1
        ((corollary_5_7_positive hS hbu hu).2 ⟨hcomp, heq⟩)
    have hv_eq_w : v = w := by
      ext t
      obtain ⟨T, hT_pos, hT_ge⟩ : ∃ T : ℝ, 0 < T ∧ 0 ≤ t + T :=
        ⟨max 1 (-t + 1), by positivity, by linarith [le_max_right (1 : ℝ) (-t + 1)]⟩
      let v_shift : ℝ≥0 → X := fun s ↦ v ((s : ℝ) - T)
      let w_shift : ℝ≥0 → X := fun s ↦ w ((s : ℝ) - T)
      have hv_shift_traj : IsPositiveTrajectory S v_shift := by
        rw [isPositiveTrajectory_iff]
        intro s τ
        have harg : ((s + τ : ℝ≥0) : ℝ) - T = ((s : ℝ) - T) + (τ : ℝ) := by
          simp only [NNReal.coe_add]; ring
        dsimp only [v_shift]
        rw [harg, isCompleteTrajectory_iff.1 hv _ τ]
      have hw_shift_traj : IsPositiveTrajectory S w_shift := by
        rw [isPositiveTrajectory_iff]
        intro s τ
        have harg : ((s + τ : ℝ≥0) : ℝ) - T = ((s : ℝ) - T) + (τ : ℝ) := by
          simp only [NNReal.coe_add]; ring
        dsimp only [w_shift]
        rw [harg, isCompleteTrajectory_iff.1 hw_traj _ τ]
      let T_nn : ℝ≥0 := NNReal.mk T hT_pos.le
      have hagree : v_shift T_nn = w_shift T_nn := by
        change v (T - T) = w (T - T)
        rw [sub_self]
        exact (hw_eq 0).symm
      have hshift_eq : v_shift = w_shift :=
        hasBackwardUniqueness_iff.1 hbu v_shift w_shift hv_shift_traj hw_shift_traj ⟨T_nn, hagree⟩
      let s₀ : ℝ≥0 := NNReal.mk (t + T) hT_ge
      have hs₀_sub : (s₀ : ℝ) - T = t := by change (t + T) - T = t; ring
      simpa [v_shift, w_shift, hs₀_sub] using congrFun hshift_eq s₀
    rw [hv_eq_w]
    exact ⟨ω, hω, hw_per⟩

end PeriodicTrajectories

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Unitary rotation flow `S t z = Complex.exp ((t : ℝ) * Complex.I) * z` on `ℂ`. -/
noncomputable def circleRotationSemigroup (t : ℝ≥0) (z : ℂ) : ℂ :=
  Complex.exp ((t : ℝ) * Complex.I) * z

/-- Pointwise evaluation of `circleRotationSemigroup`. -/
@[simp, grind =]
theorem circleRotationSemigroup_apply (t : ℝ≥0) (z : ℂ) :
    circleRotationSemigroup t z = Complex.exp ((t : ℝ) * Complex.I) * z := by
  rfl

/-- `circleRotationSemigroup` is a bounded dynamical system on `ℂ` with backward uniqueness. -/
theorem circleRotationSemigroup_isDynamicalSystem :
    IsDynamicalSystem circleRotationSemigroup ∧
      IsBoundedDynamicalSystem circleRotationSemigroup ∧
      HasBackwardUniqueness circleRotationSemigroup := by
  have hS : IsDynamicalSystem circleRotationSemigroup := by
    rw [isDynamicalSystem_iff]
    refine ⟨fun t ↦ continuous_const.mul continuous_id,
      fun z ↦ by simp,
      fun s t z ↦ by
        simp only [circleRotationSemigroup_apply, NNReal.coe_add, Complex.ofReal_add, add_mul,
          Complex.exp_add]
        ring,
      fun z ↦ (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp NNReal.continuous_coe).mul continuous_const)).mul
        continuous_const⟩
  have hbdd : IsBoundedDynamicalSystem circleRotationSemigroup := by
    rw [isBoundedDynamicalSystem_iff]
    refine ⟨1, le_rfl, fun t z₁ z₂ ↦ ?_⟩
    rw [one_mul, dist_eq_norm, dist_eq_norm]
    simp only [circleRotationSemigroup_apply, ← mul_sub, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]
  have hbu : HasBackwardUniqueness circleRotationSemigroup :=
    (hasBackwardUniqueness_iff_injective hS).2 fun t ↦
      mul_right_injective₀ (Complex.exp_ne_zero _)
  exact ⟨hS, hbdd, hbu⟩

/-- Nontrivial `2π`-periodic complete trajectory `u t = Complex.exp (t * Complex.I)` of
`circleRotationSemigroup` satisfying all hypotheses and conclusions of `corollary_3_3`,
`corollary_5_4_complete`, and `corollary_5_7_complete`. -/
theorem circleRotationOrbit_isPeriodic :
    let u : ℝ → ℂ := fun t ↦ Complex.exp (t * Complex.I)
    IsCompleteTrajectory circleRotationSemigroup u ∧
      IsCompact (Set.range u) ∧
      IsEquicontinuousOn circleRotationSemigroup (Set.range u) ∧
      IsAlmostPeriodic u ∧
      Function.Periodic u (2 * Real.pi) ∧
      u 0 ≠ u Real.pi := by
  intro u
  have hu_traj : IsCompleteTrajectory circleRotationSemigroup u := by
    rw [isCompleteTrajectory_iff]
    intro t τ
    simp only [u, circleRotationSemigroup_apply, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  have hu_per : Function.Periodic u (2 * Real.pi) := fun t ↦ by
    have harg : ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast; ring
    change Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I)
    rw [harg]
    exact Complex.exp_periodic ((t : ℂ) * Complex.I)
  obtain ⟨hS, _, _⟩ := circleRotationSemigroup_isDynamicalSystem
  obtain ⟨hcomp, heq⟩ :=
    (corollary_5_4_complete hS hu_traj).1 ⟨2 * Real.pi, Real.two_pi_pos, hu_per⟩
  have hap : IsAlmostPeriodic u := by
    have hcl : closure (Set.range u) = Set.range u := hcomp.isClosed.closure_eq
    exact (corollary_3_3 hS hu_traj (by rwa [hcl])).2 (by rwa [hcl])
  have hne : u 0 ≠ u Real.pi := by
    simp only [u, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I]
    norm_num
  exact ⟨hu_traj, hcomp, heq, hap, hu_per, hne⟩

/-- Nontrivial `2π`-periodic positive trajectory `u t = Complex.exp ((t : ℝ) * Complex.I)` of
`circleRotationSemigroup` satisfying all hypotheses and conclusions of `corollary_3_5`,
`corollary_5_4_positive`, and `corollary_5_7_positive`. -/
theorem circleRotationPositiveOrbit_isExtendable :
    let u : ℝ≥0 → ℂ := fun t ↦ Complex.exp ((t : ℝ) * Complex.I)
    IsPositiveTrajectory circleRotationSemigroup u ∧
      IsCompact (Set.range u) ∧
      IsEquicontinuousOn circleRotationSemigroup (Set.range u) ∧
      IsAsymptoticallyAlmostPeriodic u ∧
      (∃ ω : ℝ≥0, 0 < ω ∧ ∀ t : ℝ≥0, u (t + ω) = u t) ∧
      IsExtendableToPeriodicCompleteTrajectory circleRotationSemigroup u ∧
      u 0 ≠ u (NNReal.mk Real.pi Real.pi_pos.le) := by
  intro u
  obtain ⟨hS, _, hbu⟩ := circleRotationSemigroup_isDynamicalSystem
  have hu_traj : IsPositiveTrajectory circleRotationSemigroup u := by
    rw [isPositiveTrajectory_iff]
    intro t τ
    simp only [u, circleRotationSemigroup_apply, NNReal.coe_add, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    ring
  have hu_per : ∃ ω : ℝ≥0, 0 < ω ∧ ∀ t : ℝ≥0, u (t + ω) = u t := by
    refine ⟨NNReal.mk (2 * Real.pi) Real.two_pi_pos.le,
      NNReal.coe_pos.1 Real.two_pi_pos, fun t ↦ ?_⟩
    have harg : (((t + NNReal.mk (2 * Real.pi) Real.two_pi_pos.le : ℝ≥0) : ℝ) : ℂ) * Complex.I =
        (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      simp only [NNReal.coe_add, NNReal.coe_mk]
      push_cast
      ring
    change Complex.exp
      ((((t + NNReal.mk (2 * Real.pi) Real.two_pi_pos.le : ℝ≥0) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I)
    rw [harg]
    exact Complex.exp_periodic ((t : ℂ) * Complex.I)
  obtain ⟨hcomp, heq⟩ := (corollary_5_7_positive hS hbu hu_traj).1.1 hu_per
  have hext : IsExtendableToPeriodicCompleteTrajectory circleRotationSemigroup u :=
    (corollary_5_7_positive hS hbu hu_traj).2 ⟨hcomp, heq⟩
  have haap : IsAsymptoticallyAlmostPeriodic u := by
    have hcl : closure (Set.range u) = Set.range u := hcomp.isClosed.closure_eq
    exact (corollary_3_5 hS hu_traj (by rwa [hcl])).2 (by rwa [hcl])
  have hne : u 0 ≠ u (NNReal.mk Real.pi Real.pi_pos.le) := by
    simp only [u, NNReal.coe_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, NNReal.coe_mk,
      Complex.exp_pi_mul_I]
    norm_num
  exact ⟨hu_traj, hcomp, heq, haap, hu_per, hext, hne⟩

end NonVacuityWitnesses

end Papers.arxiv_2301_00263
