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

public import Papers.arxiv_2301_00263.BochnerCriteria

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Autonomous Dynamical Systems and Almost Periodic Trajectories (`arXiv:2301.00263v1`)

Formalization of Section 3 (Autonomous Dynamical Systems) of Philippe Cieutat, *On Bochner's
almost-periodicity criterion* (`arXiv:2301.00263v1`), characterizing Bohr almost periodic complete
trajectories and asymptotically almost periodic positive trajectories via equicontinuity.

## Main declarations

* **Dynamical systems and trajectories**: `IsDynamicalSystem`, `isDynamicalSystem_def`,
  `isDynamicalSystem_iff`, `IsDynamicalSystem.continuous_apply`, `IsDynamicalSystem.map_zero`,
  `IsDynamicalSystem.map_add`, `IsDynamicalSystem.continuous_orbit`, `IsPositiveTrajectory`,
  `isPositiveTrajectory_def`, `isPositiveTrajectory_iff`, `IsPositiveTrajectory.eq_apply_zero`,
  `IsPositiveTrajectory.continuous`, `IsDynamicalSystem.isPositiveTrajectory_orbit`,
  `IsDynamicalSystem.isPositiveTrajectory_iff_exists_orbit`, `IsCompleteTrajectory`,
  `isCompleteTrajectory_def`, `isCompleteTrajectory_iff`, `IsCompleteTrajectory.continuous`,
  `IsCompleteTrajectory.restrictNonneg_isPositiveTrajectory`.
* **Equicontinuity and boundedness**: `IsEquicontinuousOn`, `isEquicontinuousOn_def`,
  `isEquicontinuousOn_iff`, `IsBoundedDynamicalSystem`, `isBoundedDynamicalSystem_def`,
  `isBoundedDynamicalSystem_iff`.
* **Equicontinuity characterizations**: `corollary_3_3`, `remark_3_4_equicontinuous`,
  `remark_3_4_bounded_almostPeriodic`, `corollary_3_5`.

## Source correspondence

* Source: `main.tex` (`arXiv:2301.00263v1`),
  Section 3:
  - Dynamical system, positive/complete trajectory, equicontinuity on `K`, and boundedness
    definitions (`IsDynamicalSystem`, `IsPositiveTrajectory`, `IsCompleteTrajectory`,
    `IsEquicontinuousOn`, `IsBoundedDynamicalSystem`).
  - Corollary 3.3  (`corollary_3_3`): Bohr almost periodicity of a complete
    trajectory with relatively compact range is equivalent to equicontinuity on its closure.
  - Remark 3.4 (`remark_3_4_equicontinuous`, `remark_3_4_bounded_almostPeriodic`): bounded
    dynamical systems are equicontinuous on every subset, hence their complete trajectories with
    relatively compact range are Bohr almost periodic.
  - Corollary 3.5  (`corollary_3_5`): asymptotic almost periodicity of a positive
    trajectory with relatively compact range is equivalent to equicontinuity on its closure.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00263

open Filter Metric Set Topology

open scoped BoundedContinuousFunction NNReal

/-! ### Section 3: Autonomous Dynamical Systems (Nonlinear Semigroups) -/

section DynamicalSystemDefs

/-- A **dynamical system** (or **nonlinear semigroup**) on a topological space `X` is a
one-parameter family `(S t)_{t ≥ 0}` of continuous self-maps of `X` satisfying `S 0 x = x`,
`S (t + s) x = S t (S s x)`, and continuity of `t ↦ S t x` on `ℝ≥0` for every `x : X`. -/
def IsDynamicalSystem {X : Type*} [TopologicalSpace X] (S : ℝ≥0 → X → X) : Prop :=
  (∀ t : ℝ≥0, Continuous (S t)) ∧
  (∀ x : X, S 0 x = x) ∧
  (∀ s t : ℝ≥0, ∀ x : X, S (t + s) x = S t (S s x)) ∧
  (∀ x : X, Continuous (fun t : ℝ≥0 ↦ S t x))

/-- Definitional unfolding of `IsDynamicalSystem`. -/
theorem isDynamicalSystem_def {X : Type*} [TopologicalSpace X] (S : ℝ≥0 → X → X) :
    IsDynamicalSystem S =
      ((∀ t : ℝ≥0, Continuous (S t)) ∧
       (∀ x : X, S 0 x = x) ∧
       (∀ s t : ℝ≥0, ∀ x : X, S (t + s) x = S t (S s x)) ∧
       (∀ x : X, Continuous (fun t : ℝ≥0 ↦ S t x))) := by
  rfl

/-- Characterization of `IsDynamicalSystem`. -/
@[simp, grind =]
theorem isDynamicalSystem_iff {X : Type*} [TopologicalSpace X] {S : ℝ≥0 → X → X} :
    IsDynamicalSystem S ↔
      (∀ t : ℝ≥0, Continuous (S t)) ∧
      (∀ x : X, S 0 x = x) ∧
      (∀ s t : ℝ≥0, ∀ x : X, S (t + s) x = S t (S s x)) ∧
      (∀ x : X, Continuous (fun t : ℝ≥0 ↦ S t x)) := by
  rfl

/-- Each transition map `S t` of a dynamical system is continuous. -/
theorem IsDynamicalSystem.continuous_apply {X : Type*} [TopologicalSpace X] {S : ℝ≥0 → X → X}
    (hS : IsDynamicalSystem S) (t : ℝ≥0) : Continuous (S t) := by
  exact hS.1 t

/-- Identity law `S 0 x = x` for a dynamical system. -/
theorem IsDynamicalSystem.map_zero {X : Type*} [TopologicalSpace X] {S : ℝ≥0 → X → X}
    (hS : IsDynamicalSystem S) (x : X) : S 0 x = x := by
  exact hS.2.1 x

/-- Semigroup law `S (t + s) x = S t (S s x)` for a dynamical system. -/
theorem IsDynamicalSystem.map_add {X : Type*} [TopologicalSpace X] {S : ℝ≥0 → X → X}
    (hS : IsDynamicalSystem S) (s t : ℝ≥0) (x : X) : S (t + s) x = S t (S s x) := by
  exact hS.2.2.1 s t x

/-- Orbit continuity `t ↦ S t x` for a dynamical system. -/
theorem IsDynamicalSystem.continuous_orbit {X : Type*} [TopologicalSpace X] {S : ℝ≥0 → X → X}
    (hS : IsDynamicalSystem S) (x : X) : Continuous (fun t : ℝ≥0 ↦ S t x) := by
  exact hS.2.2.2 x

/-- A **positive trajectory** of `(S t)_{t ≥ 0}` is a map `u : ℝ≥0 → X` satisfying
`u (t + τ) = S τ (u t)` for all `t, τ : ℝ≥0`. -/
def IsPositiveTrajectory {X : Type*} (S : ℝ≥0 → X → X) (u : ℝ≥0 → X) : Prop :=
  ∀ t τ : ℝ≥0, u (t + τ) = S τ (u t)

/-- Definitional unfolding of `IsPositiveTrajectory`. -/
theorem isPositiveTrajectory_def {X : Type*} (S : ℝ≥0 → X → X) (u : ℝ≥0 → X) :
    IsPositiveTrajectory S u = (∀ t τ : ℝ≥0, u (t + τ) = S τ (u t)) := by
  rfl

/-- Characterization of `IsPositiveTrajectory`. -/
@[simp, grind =]
theorem isPositiveTrajectory_iff {X : Type*} {S : ℝ≥0 → X → X} {u : ℝ≥0 → X} :
    IsPositiveTrajectory S u ↔ ∀ t τ : ℝ≥0, u (t + τ) = S τ (u t) := by
  rfl

/-- Every positive trajectory satisfies `u t = S t (u 0)`. -/
theorem IsPositiveTrajectory.eq_apply_zero {X : Type*} {S : ℝ≥0 → X → X} {u : ℝ≥0 → X}
    (hu : IsPositiveTrajectory S u) (t : ℝ≥0) : u t = S t (u 0) := by
  simpa using hu 0 t

/-- Every positive trajectory of a dynamical system is continuous on `ℝ≥0`. -/
theorem IsPositiveTrajectory.continuous {X : Type*} [TopologicalSpace X] {S : ℝ≥0 → X → X}
    {u : ℝ≥0 → X} (hS : IsDynamicalSystem S) (hu : IsPositiveTrajectory S u) :
    Continuous u := by
  have heq : u = fun t : ℝ≥0 ↦ S t (u 0) := funext hu.eq_apply_zero
  rw [heq]
  exact hS.continuous_orbit (u 0)

/-- The forward orbit `t ↦ S t x` starting from `x : X` is a positive trajectory. -/
theorem IsDynamicalSystem.isPositiveTrajectory_orbit {X : Type*} [TopologicalSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) (x : X) :
    IsPositiveTrajectory S (fun t : ℝ≥0 ↦ S t x) := by
  intro t τ
  rw [add_comm]
  exact hS.map_add t τ x

/-- Under a dynamical system `(S t)_{t ≥ 0}`, `u : ℝ≥0 → X` is a positive trajectory if and only if
`u` is the forward orbit `t ↦ S t x` of some initial state `x : X`. -/
theorem IsDynamicalSystem.isPositiveTrajectory_iff_exists_orbit
    {X : Type*} [TopologicalSpace X] {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S)
    (u : ℝ≥0 → X) :
    IsPositiveTrajectory S u ↔ ∃ x : X, u = fun t : ℝ≥0 ↦ S t x := by
  refine ⟨fun hu ↦ ⟨u 0, funext hu.eq_apply_zero⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact hS.isPositiveTrajectory_orbit x

/-- A **complete trajectory** of `(S t)_{t ≥ 0}` is a map `u : ℝ → X` satisfying
`u (t + τ) = S τ (u t)` for all `t : ℝ` and `τ : ℝ≥0`. -/
def IsCompleteTrajectory {X : Type*} (S : ℝ≥0 → X → X) (u : ℝ → X) : Prop :=
  ∀ (t : ℝ) (τ : ℝ≥0), u (t + (τ : ℝ)) = S τ (u t)

/-- Definitional unfolding of `IsCompleteTrajectory`. -/
theorem isCompleteTrajectory_def {X : Type*} (S : ℝ≥0 → X → X) (u : ℝ → X) :
    IsCompleteTrajectory S u = (∀ (t : ℝ) (τ : ℝ≥0), u (t + (τ : ℝ)) = S τ (u t)) := by
  rfl

/-- Characterization of `IsCompleteTrajectory`. -/
@[simp, grind =]
theorem isCompleteTrajectory_iff {X : Type*} {S : ℝ≥0 → X → X} {u : ℝ → X} :
    IsCompleteTrajectory S u ↔ ∀ (t : ℝ) (τ : ℝ≥0), u (t + (τ : ℝ)) = S τ (u t) := by
  rfl

/-- Every complete trajectory of a dynamical system is continuous on `ℝ`. -/
theorem IsCompleteTrajectory.continuous {X : Type*} [TopologicalSpace X] {S : ℝ≥0 → X → X}
    {u : ℝ → X} (hS : IsDynamicalSystem S) (hu : IsCompleteTrajectory S u) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hcont : ContinuousAt
      (fun t : ℝ ↦ S (Real.toNNReal (t - (t₀ - 1))) (u (t₀ - 1))) t₀ :=
    ((hS.continuous_orbit (u (t₀ - 1))).comp
      (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).continuousAt
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by linarith : t₀ - 1 < t₀)] with t ht
  have hnonneg : 0 ≤ t - (t₀ - 1) := by linarith [Set.mem_Ioi.1 ht]
  have harg : (t₀ - 1) + ((Real.toNNReal (t - (t₀ - 1)) : ℝ≥0) : ℝ) = t := by
    rw [Real.coe_toNNReal _ hnonneg]
    ring
  calc
    u t = u ((t₀ - 1) + ((Real.toNNReal (t - (t₀ - 1)) : ℝ≥0) : ℝ)) := by rw [harg]
    _ = S (Real.toNNReal (t - (t₀ - 1))) (u (t₀ - 1)) := hu (t₀ - 1) _

/-- Restricting a complete trajectory of `S` to `ℝ≥0` yields a positive trajectory of `S`. -/
theorem IsCompleteTrajectory.restrictNonneg_isPositiveTrajectory {X : Type*} {S : ℝ≥0 → X → X}
    {u : ℝ → X} (hu : IsCompleteTrajectory S u) :
    IsPositiveTrajectory S (fun t : ℝ≥0 ↦ u (t : ℝ)) := by
  intro t τ
  simpa [NNReal.coe_add] using hu (t : ℝ) τ

/-- A family `(S t)_{t ≥ 0}` is **equicontinuous on `K ⊆ X`** if for every `ε > 0` there exists
`δ > 0` such that `dist x₁ x₂ ≤ δ` (`x₁, x₂ ∈ K`) implies `dist (S t x₁) (S t x₂) ≤ ε` for all
`t ≥ 0`. -/
def IsEquicontinuousOn {X : Type*} [PseudoMetricSpace X] (S : ℝ≥0 → X → X) (K : Set X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₁ ∈ K, ∀ x₂ ∈ K, dist x₁ x₂ ≤ δ → ∀ t : ℝ≥0, dist (S t x₁) (S t x₂) ≤ ε

/-- Definitional unfolding of `IsEquicontinuousOn`. -/
theorem isEquicontinuousOn_def {X : Type*} [PseudoMetricSpace X] (S : ℝ≥0 → X → X) (K : Set X) :
    IsEquicontinuousOn S K =
      (∀ ε > 0, ∃ δ > 0,
        ∀ x₁ ∈ K, ∀ x₂ ∈ K, dist x₁ x₂ ≤ δ → ∀ t : ℝ≥0, dist (S t x₁) (S t x₂) ≤ ε) := by
  rfl

/-- Characterization of `IsEquicontinuousOn`. -/
@[simp, grind =]
theorem isEquicontinuousOn_iff {X : Type*} [PseudoMetricSpace X] {S : ℝ≥0 → X → X} {K : Set X} :
    IsEquicontinuousOn S K ↔
      ∀ ε > 0, ∃ δ > 0,
        ∀ x₁ ∈ K, ∀ x₂ ∈ K, dist x₁ x₂ ≤ δ → ∀ t : ℝ≥0, dist (S t x₁) (S t x₂) ≤ ε := by
  rfl

/-- A dynamical system `(S t)_{t ≥ 0}` is **bounded** if there exists `M ≥ 1` such that
`dist (S t x₁) (S t x₂) ≤ M * dist x₁ x₂` for all `t : ℝ≥0` and `x₁, x₂ : X`. -/
def IsBoundedDynamicalSystem {X : Type*} [PseudoMetricSpace X] (S : ℝ≥0 → X → X) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ (t : ℝ≥0) (x₁ x₂ : X), dist (S t x₁) (S t x₂) ≤ M * dist x₁ x₂

/-- Definitional unfolding of `IsBoundedDynamicalSystem`. -/
theorem isBoundedDynamicalSystem_def {X : Type*} [PseudoMetricSpace X] (S : ℝ≥0 → X → X) :
    IsBoundedDynamicalSystem S =
      (∃ M : ℝ, 1 ≤ M ∧ ∀ (t : ℝ≥0) (x₁ x₂ : X), dist (S t x₁) (S t x₂) ≤ M * dist x₁ x₂) := by
  rfl

/-- Characterization of `IsBoundedDynamicalSystem`. -/
@[simp, grind =]
theorem isBoundedDynamicalSystem_iff {X : Type*} [PseudoMetricSpace X] {S : ℝ≥0 → X → X} :
    IsBoundedDynamicalSystem S ↔
      ∃ M : ℝ, 1 ≤ M ∧ ∀ (t : ℝ≥0) (x₁ x₂ : X), dist (S t x₁) (S t x₂) ≤ M * dist x₁ x₂ := by
  rfl

end DynamicalSystemDefs

/-! ### Arzelà–Ascoli Bridge and Trajectories of Dynamical Systems -/

section DynamicalSystemCorollaries

private noncomputable def orbitRestriction {X : Type*} [PseudoMetricSpace X]
    {S : ℝ≥0 → X → X} (hcont : ∀ t : ℝ≥0, Continuous (S t)) {K : Set X} (hK : IsCompact K)
    (hinv : ∀ x ∈ K, ∀ t : ℝ≥0, S t x ∈ K) (t : ℝ≥0) : K →ᵇ X where
  toFun x := S t x.1
  continuous_toFun := (hcont t).comp continuous_subtype_val
  map_bounded' := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hK.isBounded
    exact ⟨C, fun x₁ x₂ ↦ hC (hinv x₁.1 x₁.2 t) (hinv x₂.1 x₂.2 t)⟩

private lemma isEquicontinuousOn_iff_isCompact_closure_orbit {X : Type*}
    [MetricSpace X] {S : ℝ≥0 → X → X}
    (hcont : ∀ t : ℝ≥0, Continuous (S t)) {K : Set X} (hK : IsCompact K)
    (hinv : ∀ x ∈ K, ∀ t : ℝ≥0, S t x ∈ K) :
    IsEquicontinuousOn S K ↔
      IsCompact (closure (Set.range (orbitRestriction hcont hK hinv))) := by
  let Φ : ℝ≥0 → K →ᵇ X := orbitRestriction hcont hK hinv
  constructor
  · intro hEq
    refine @BoundedContinuousFunction.arzela_ascoli K X _
      (isCompact_iff_compactSpace.1 hK) _ _ K hK (Set.range Φ) ?_ ?_
    · rintro _ x ⟨t, rfl⟩
      exact hinv x.1 x.2 t
    · refine fun x₀ ↦ Metric.equicontinuousAt_iff.2 fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hbound⟩ := hEq (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun x hx ⟨_, t, rfl⟩ ↦ ?_⟩
      exact (hbound x₀.1 x₀.2 x.1 x.2 (dist_comm x x₀ ▸ hx.le) t).trans_lt (half_lt_self hε)
  · intro hcomp ε hε
    obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.1
      (hcomp.totallyBounded.subset subset_closure) (ε / 5) (by positivity)
    let T' : Set (K →ᵇ X) := {g ∈ T | (Set.range Φ ∩ Metric.ball g (ε / 5)).Nonempty}
    have hT'_fin : T'.Finite := hT_fin.subset fun _ hg ↦ hg.1
    choose f_of hf_of using fun g : T' ↦ g.2.2
    choose t_of ht_of using fun g : T' ↦ (hf_of g).1
    have hT'_fintype : Fintype T' := hT'_fin.fintype
    have hK_comp : CompactSpace K := isCompact_iff_compactSpace.1 hK
    choose δ_of hδ_pos hδ_uc using fun g : T' ↦ Metric.uniformContinuous_iff.1
      (@CompactSpace.uniformContinuous_of_continuous K X _ _ hK_comp (Φ (t_of g))
        (Φ (t_of g)).continuous) (ε / 5) (by positivity)
    let fin_δ : Finset ℝ := insert 1 (Finset.univ.image δ_of)
    let δ : ℝ := fin_δ.min' (Finset.insert_nonempty _ _)
    have hδ_gt : 0 < δ := by
      refine (Finset.lt_min'_iff fin_δ _).2 fun r hr ↦ ?_
      rcases Finset.mem_insert.1 hr with rfl | hr_img
      · exact zero_lt_one
      · obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hr_img
        exact hδ_pos g
    refine ⟨δ / 2, half_pos hδ_gt, fun x₁ hx₁ x₂ hx₂ hx_dist t ↦ ?_⟩
    obtain ⟨g, hgT, hΦg⟩ := Set.mem_iUnion₂.1 (hT_cov (Set.mem_range_self t))
    let g' : T' := ⟨g, hgT, ⟨Φ t, Set.mem_range_self t, hΦg⟩⟩
    have hΦ_close : dist (Φ t) (Φ (t_of g')) < 2 * (ε / 5) := by
      have h1 : dist (Φ t) g < ε / 5 := Metric.mem_ball.1 hΦg
      have h2 : dist g (Φ (t_of g')) < ε / 5 := by
        rw [dist_comm, ht_of g']
        exact Metric.mem_ball.1 (hf_of g').2
      exact (dist_triangle (Φ t) g (Φ (t_of g'))).trans_lt (by linarith)
    let y₁ : K := ⟨x₁, hx₁⟩
    let y₂ : K := ⟨x₂, hx₂⟩
    have hy_lt : dist y₁ y₂ < δ_of g' := by
      have hle : dist y₁ y₂ ≤ δ / 2 := hx_dist
      have hδ_le : δ ≤ δ_of g' := Finset.min'_le fin_δ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ g')))
      linarith
    have d1 : dist (S t x₁) (S (t_of g') x₁) < 2 * (ε / 5) :=
      (BoundedContinuousFunction.dist_coe_le_dist y₁).trans_lt hΦ_close
    have d2 : dist (S (t_of g') x₁) (S (t_of g') x₂) < ε / 5 := hδ_uc g' hy_lt
    have d3 : dist (S (t_of g') x₂) (S t x₂) < 2 * (ε / 5) := by
      rw [dist_comm]
      exact (BoundedContinuousFunction.dist_coe_le_dist y₂).trans_lt hΦ_close
    calc
      dist (S t x₁) (S t x₂)
          ≤ dist (S t x₁) (S (t_of g') x₁) +
              (dist (S (t_of g') x₁) (S (t_of g') x₂) + dist (S (t_of g') x₂) (S t x₂)) :=
            (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ ≤ 2 * (ε / 5) + (ε / 5 + 2 * (ε / 5)) := by linarith
      _ = ε := by ring

private lemma dist_orbit_eq_dist_shift_complete {X : Type*} [MetricSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) {u : ℝ → X}
    (hu : IsCompleteTrajectory S u) (ub : ℝ →ᵇ X) (hub : ∀ t : ℝ, ub t = u t)
    (hK : IsCompact (closure (Set.range u)))
    (hinv : ∀ x ∈ closure (Set.range u), ∀ t : ℝ≥0, S t x ∈ closure (Set.range u))
    (τ₁ τ₂ : ℝ≥0) :
    dist (orbitRestriction hS.continuous_apply hK hinv τ₁)
      (orbitRestriction hS.continuous_apply hK hinv τ₂) =
      dist (BoundedContinuousFunction.shift (τ₁ : ℝ) ub)
        (BoundedContinuousFunction.shift (τ₂ : ℝ) ub) := by
  let Φ : ℝ≥0 → closure (Set.range u) →ᵇ X := orbitRestriction hS.continuous_apply hK hinv
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    rintro ⟨x, hx⟩
    have hcont : Continuous (fun y : X ↦ dist (S τ₁ y) (S τ₂ y)) :=
      (hS.continuous_apply τ₁).dist (hS.continuous_apply τ₂)
    have hle : dist (S τ₁ x) (S τ₂ x) ≤
        dist (BoundedContinuousFunction.shift (τ₁ : ℝ) ub)
          (BoundedContinuousFunction.shift (τ₂ : ℝ) ub) := by
      refine isClosed_le hcont continuous_const |>.closure_subset_iff.2 ?_ hx
      rintro _ ⟨t, rfl⟩
      refine Set.mem_ofPred.2 ?_
      have h1 : S τ₁ (u t) = BoundedContinuousFunction.shift (τ₁ : ℝ) ub t := by
        simp [hub, hu t τ₁]
      have h2 : S τ₂ (u t) = BoundedContinuousFunction.shift (τ₂ : ℝ) ub t := by
        simp [hub, hu t τ₂]
      rw [h1, h2]
      exact BoundedContinuousFunction.dist_coe_le_dist t
    exact hle
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro t
    let x_t : closure (Set.range u) := ⟨u t, subset_closure (Set.mem_range_self t)⟩
    have h1 : BoundedContinuousFunction.shift (τ₁ : ℝ) ub t = Φ τ₁ x_t := by
      simp [Φ, orbitRestriction, x_t, hub, hu t τ₁]
    have h2 : BoundedContinuousFunction.shift (τ₂ : ℝ) ub t = Φ τ₂ x_t := by
      simp [Φ, orbitRestriction, x_t, hub, hu t τ₂]
    rw [h1, h2]
    exact BoundedContinuousFunction.dist_coe_le_dist x_t

private lemma dist_orbit_eq_dist_shiftNonneg {X : Type*} [MetricSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) {u : ℝ≥0 → X}
    (hu : IsPositiveTrajectory S u) (ub : ℝ≥0 →ᵇ X) (hub : ∀ t : ℝ≥0, ub t = u t)
    (hK : IsCompact (closure (Set.range u)))
    (hinv : ∀ x ∈ closure (Set.range u), ∀ t : ℝ≥0, S t x ∈ closure (Set.range u))
    (τ₁ τ₂ : ℝ≥0) :
    dist (orbitRestriction hS.continuous_apply hK hinv τ₁)
      (orbitRestriction hS.continuous_apply hK hinv τ₂) =
      dist (BoundedContinuousFunction.shiftNonneg τ₁ ub)
        (BoundedContinuousFunction.shiftNonneg τ₂ ub) := by
  let Φ : ℝ≥0 → closure (Set.range u) →ᵇ X := orbitRestriction hS.continuous_apply hK hinv
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    rintro ⟨x, hx⟩
    have hcont : Continuous (fun y : X ↦ dist (S τ₁ y) (S τ₂ y)) :=
      (hS.continuous_apply τ₁).dist (hS.continuous_apply τ₂)
    refine isClosed_le hcont continuous_const |>.closure_subset_iff.2 ?_ hx
    rintro _ ⟨t, rfl⟩
    refine Set.mem_ofPred.2 ?_
    have h1 : S τ₁ (u t) = BoundedContinuousFunction.shiftNonneg τ₁ ub t := by
      simp [hub, hu t τ₁]
    have h2 : S τ₂ (u t) = BoundedContinuousFunction.shiftNonneg τ₂ ub t := by
      simp [hub, hu t τ₂]
    rw [h1, h2]
    exact BoundedContinuousFunction.dist_coe_le_dist t
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro t
    let x_t : closure (Set.range u) := ⟨u t, subset_closure (Set.mem_range_self t)⟩
    have h1 : BoundedContinuousFunction.shiftNonneg τ₁ ub t = Φ τ₁ x_t := by
      simp [Φ, orbitRestriction, x_t, hub, hu t τ₁]
    have h2 : BoundedContinuousFunction.shiftNonneg τ₂ ub t = Φ τ₂ x_t := by
      simp [Φ, orbitRestriction, x_t, hub, hu t τ₂]
    rw [h1, h2]
    exact BoundedContinuousFunction.dist_coe_le_dist x_t

/-- **Equicontinuity characterization of almost periodic complete trajectories**: for a dynamical
system `(S t)_{t ≥ 0}` on a complete metric space `X` and a complete trajectory `u : ℝ → X` with
relatively compact range, `u` is Bohr almost periodic if and only if `(S t)_{t ≥ 0}` is
equicontinuous on `closure (Set.range u)`. -/
theorem corollary_3_3 {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) {u : ℝ → X}
    (hu : IsCompleteTrajectory S u) (hrel : IsCompact (closure (Set.range u))) :
    IsAlmostPeriodic u ↔ IsEquicontinuousOn S (closure (Set.range u)) := by
  let K : Set X := closure (Set.range u)
  have hinv : ∀ x ∈ K, ∀ t : ℝ≥0, S t x ∈ K := by
    intro x hx t
    refine (isClosed_closure.preimage (hS.continuous_apply t)).closure_subset_iff.2 ?_ hx
    rintro _ ⟨s, rfl⟩
    exact subset_closure ⟨s + (t : ℝ), hu s t⟩
  let ub : ℝ →ᵇ X :=
    ⟨⟨u, hu.continuous hS⟩, Metric.isBounded_range_iff.1 (hrel.isBounded.subset subset_closure)⟩
  let Φ : ℝ≥0 → K →ᵇ X := orbitRestriction hS.continuous_apply hrel hinv
  have hdist_eq : ∀ τ₁ τ₂ : ℝ≥0,
      dist (Φ τ₁) (Φ τ₂) =
        dist (BoundedContinuousFunction.shift (τ₁ : ℝ) ub)
          (BoundedContinuousFunction.shift (τ₂ : ℝ) ub) :=
    fun τ₁ τ₂ ↦ dist_orbit_eq_dist_shift_complete hS hu ub (fun _ ↦ rfl) hrel hinv τ₁ τ₂
  have himg_eq : (fun τ : ℝ ↦ BoundedContinuousFunction.shift τ ub) '' Set.Ici 0 =
      Set.range (fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shift (τ : ℝ) ub) := by
    ext f
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_range]
    exact ⟨fun ⟨τ, hτ, h⟩ ↦ ⟨⟨τ, hτ⟩, h⟩, fun ⟨τ, h⟩ ↦ ⟨τ, τ.2, h⟩⟩
  rw [show IsAlmostPeriodic u ↔ IsAlmostPeriodic ub from Iff.rfl,
    theorem_3_1_iff_nonneg ub, himg_eq,
    isEquicontinuousOn_iff_isCompact_closure_orbit hS.continuous_apply hrel hinv]
  constructor
  · intro hcomp_nn
    exact lemma_3_2_relCompact (fun τ₁ τ₂ ↦ by rw [one_mul, hdist_eq]) hcomp_nn
  · intro hcomp_Φ
    exact lemma_3_2_relCompact (fun τ₁ τ₂ ↦ by rw [one_mul, ← hdist_eq]) hcomp_Φ

/-- **Bounded dynamical systems are equicontinuous on every subset**: if
`dist (S t x₁) (S t x₂) ≤ M * dist x₁ x₂` with `M ≥ 1`, then `(S t)_{t ≥ 0}` is equicontinuous on
every `K ⊆ X`. -/
theorem remark_3_4_equicontinuous {X : Type*} [PseudoMetricSpace X]
    {S : ℝ≥0 → X → X} (hbdd : IsBoundedDynamicalSystem S) (K : Set X) :
    IsEquicontinuousOn S K := by
  obtain ⟨M, hM1, hM⟩ := hbdd
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  intro ε hε
  refine ⟨ε / M, div_pos hε hM_pos, fun x₁ _ x₂ _ hx t ↦ ?_⟩
  calc
    dist (S t x₁) (S t x₂) ≤ M * dist x₁ x₂ := hM t x₁ x₂
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hx hM_pos.le
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Almost periodicity for bounded dynamical systems**: every complete trajectory `u : ℝ → X`
with relatively compact range of a bounded dynamical system on a complete metric space `X` is
Bohr almost periodic. -/
theorem remark_3_4_bounded_almostPeriodic {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) (hbdd : IsBoundedDynamicalSystem S)
    {u : ℝ → X} (hu : IsCompleteTrajectory S u) (hrel : IsCompact (closure (Set.range u))) :
    IsAlmostPeriodic u :=
  (corollary_3_3 hS hu hrel).2 (remark_3_4_equicontinuous hbdd (closure (Set.range u)))

/-- **Equicontinuity characterization of asymptotically almost periodic positive trajectories**:
for a dynamical system `(S t)_{t ≥ 0}` on a complete metric space `X` and a positive trajectory
`u : ℝ≥0 → X` with relatively compact range, `u` is asymptotically almost periodic if and only if
`(S t)_{t ≥ 0}` is equicontinuous on `closure (Set.range u)`. -/
theorem corollary_3_5 {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : ℝ≥0 → X → X} (hS : IsDynamicalSystem S) {u : ℝ≥0 → X}
    (hu : IsPositiveTrajectory S u) (hrel : IsCompact (closure (Set.range u))) :
    IsAsymptoticallyAlmostPeriodic u ↔ IsEquicontinuousOn S (closure (Set.range u)) := by
  let K : Set X := closure (Set.range u)
  have hinv : ∀ x ∈ K, ∀ t : ℝ≥0, S t x ∈ K := by
    intro x hx t
    refine (isClosed_closure.preimage (hS.continuous_apply t)).closure_subset_iff.2 ?_ hx
    rintro _ ⟨s, rfl⟩
    exact subset_closure ⟨s + t, hu s t⟩
  let ub : ℝ≥0 →ᵇ X :=
    ⟨⟨u, hu.continuous hS⟩, Metric.isBounded_range_iff.1 (hrel.isBounded.subset subset_closure)⟩
  let Φ : ℝ≥0 → K →ᵇ X := orbitRestriction hS.continuous_apply hrel hinv
  have hdist_eq : ∀ τ₁ τ₂ : ℝ≥0,
      dist (Φ τ₁) (Φ τ₂) =
        dist (BoundedContinuousFunction.shiftNonneg τ₁ ub)
          (BoundedContinuousFunction.shiftNonneg τ₂ ub) :=
    fun τ₁ τ₂ ↦ dist_orbit_eq_dist_shiftNonneg hS hu ub (fun _ ↦ rfl) hrel hinv τ₁ τ₂
  rw [show IsAsymptoticallyAlmostPeriodic u ↔ IsAsymptoticallyAlmostPeriodic ub from Iff.rfl,
    theorem_2_4 ub,
    isEquicontinuousOn_iff_isCompact_closure_orbit hS.continuous_apply hrel hinv]
  constructor
  · intro hcomp_nn
    exact lemma_3_2_relCompact (fun τ₁ τ₂ ↦ by rw [one_mul, hdist_eq]) hcomp_nn
  · intro hcomp_Φ
    exact lemma_3_2_relCompact (fun τ₁ τ₂ ↦ by rw [one_mul, ← hdist_eq]) hcomp_Φ

end DynamicalSystemCorollaries

end Papers.arxiv_2301_00263
