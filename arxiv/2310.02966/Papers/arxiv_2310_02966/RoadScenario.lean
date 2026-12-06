/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Teresa Chiri, Kenneth D Czuprynski,
   Ludmil T Zikatanov, "Weakly coupled systems of eikonal equations in path-planning problems"
   (arXiv metadata title: "Weakly coupled systems of eikonal equations for autonomous vehicles"),
   arXiv:2310.02966v2, https://arxiv.org/abs/2310.02966v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2310_02966.Model
public import Papers.arxiv_2310_02966.Comparison

/-!
# Autonomous-Vehicle Road Scenario for Weakly Coupled Eikonal Systems

This module formalizes the two-dimensional autonomous-vehicle road-network path-planning example
from Section V of `arXiv:2310.02966v2`, proving that its interior Aubry set is empty
(`roadScenario_aubrySet_eq_empty`) and establishing uniqueness of continuous viscosity solutions
(`roadScenario_uniqueness`).

## Main declarations

* `Papers.arxiv_2310_02966.roadScenarioDomain`,
  `Papers.arxiv_2310_02966.roadScenarioGoalDepot`,
  `Papers.arxiv_2310_02966.roadScenarioPhi1`,
  `Papers.arxiv_2310_02966.roadScenarioPhi2`,
  `Papers.arxiv_2310_02966.roadScenarioLam`,
  `Papers.arxiv_2310_02966.roadScenarioRepairCost`,
  `Papers.arxiv_2310_02966.roadScenarioRunningCost1`,
  `Papers.arxiv_2310_02966.roadScenarioRunningCost2`,
  `Papers.arxiv_2310_02966.roadScenarioSpeed1`,
  `Papers.arxiv_2310_02966.roadScenarioSpeed2`,
  `Papers.arxiv_2310_02966.roadScenario_aubrySet_eq_empty`,
  `Papers.arxiv_2310_02966.roadScenario_uniqueness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02966

open Metric Set

section RoadScenario

/-- Rectangular road domain `(0, 2) × (0, 1)` from Section V. -/
@[expose, nolint defsWithUnderscore]
def roadScenarioDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x.ofLp 0 ∧ x.ofLp 0 < 2 ∧ 0 < x.ofLp 1 ∧ x.ofLp 1 < 1}

/-- Coinciding goal location and repair depot `G = D = {(1.9, 0.5)}` (Section V). -/
@[expose, nolint defsWithUnderscore]
def roadScenarioGoalDepot : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![19 / 10, 1 / 2]

/-- Spatially dependent breakdown likelihood `φ_1(x, y) = 7 exp(-5 (x - 1)^2 - 5 y^2)`
(Section V). -/
@[expose, nolint defsWithUnderscore]
def roadScenarioPhi1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  7 * Real.exp (-5 * (x.ofLp 0 - 1) ^ 2 - 5 * (x.ofLp 1) ^ 2)

/-- Constant recovery rate `φ_2(x) = 3` (Section V). -/
@[expose, nolint defsWithUnderscore]
def roadScenarioPhi2 (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 3

/-- Constant breakdown penalty weight `λ(x) = 1` (Section V). -/
@[expose, nolint defsWithUnderscore]
def roadScenarioLam (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 1

/-- Constant repair cost `R(x) = 1` (Section V). -/
@[expose, nolint defsWithUnderscore]
def roadScenarioRepairCost (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 1

/-- Normal-mode running cost `K_1(x) = 1` (Section V). -/
@[expose, nolint defsWithUnderscore]
def roadScenarioRunningCost1 (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 1

/-- Degraded-mode running cost `K_2(x) = 1` (Section V). -/
@[expose, nolint defsWithUnderscore]
def roadScenarioRunningCost2 (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 1

/-- Normal-mode speed `f_1(x) = 1` (Section V). -/
@[expose, nolint defsWithUnderscore]
def roadScenarioSpeed1 (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 1

/-- Degraded-mode speed `f_2(x) = 0.2` (Section V). -/
@[expose, nolint defsWithUnderscore]
def roadScenarioSpeed2 (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 / 5

/-- In the Section V road scenario, the Aubry set $\mathcal{A}$ is empty because
$K_1 + \lambda R \equiv 2 > 0$ and $K_2 + \phi_2 R \equiv 4 > 0$. -/
theorem roadScenario_aubrySet_eq_empty :
    aubrySet roadScenarioDomain roadScenarioRunningCost1 roadScenarioRunningCost2
      roadScenarioLam roadScenarioRepairCost roadScenarioPhi2 = ∅ :=
  aubrySet_eq_empty_of_ne_zero fun _ _ ↦ Or.inl (by
    dsimp only [roadScenarioRunningCost1, roadScenarioLam, roadScenarioRepairCost]; norm_num)

/-- By `eq_of_isViscositySolution`, any two continuous viscosity solutions of the Section V
road scenario on `roadScenarioDomain \ {roadScenarioGoalDepot}` satisfying `SatisfiesEikonalBC`
at `(1.9, 0.5)` and agreeing on `frontier roadScenarioDomain` coincide throughout
`closure roadScenarioDomain`. -/
theorem roadScenario_uniqueness {u v : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ}
    (hu_cont : ContinuousOn u (closure roadScenarioDomain))
    (hv_cont : ContinuousOn v (closure roadScenarioDomain))
    (hu_visc : IsViscositySolution (roadScenarioDomain \ {roadScenarioGoalDepot})
      roadScenarioPhi1 roadScenarioPhi2 roadScenarioLam roadScenarioRepairCost
      roadScenarioRunningCost1 roadScenarioRunningCost2 roadScenarioSpeed1 roadScenarioSpeed2 u)
    (hv_visc : IsViscositySolution (roadScenarioDomain \ {roadScenarioGoalDepot})
      roadScenarioPhi1 roadScenarioPhi2 roadScenarioLam roadScenarioRepairCost
      roadScenarioRunningCost1 roadScenarioRunningCost2 roadScenarioSpeed1 roadScenarioSpeed2 v)
    (hu_bc : SatisfiesEikonalBC {roadScenarioGoalDepot} {roadScenarioGoalDepot}
      roadScenarioRepairCost u)
    (hv_bc : SatisfiesEikonalBC {roadScenarioGoalDepot} {roadScenarioGoalDepot}
      roadScenarioRepairCost v)
    (hbdry : ∀ x ∈ frontier roadScenarioDomain, u x = v x) :
    ∀ x ∈ closure roadScenarioDomain, u x = v x := by
  let Ω' : Set (EuclideanSpace ℝ (Fin 2)) := roadScenarioDomain \ {roadScenarioGoalDepot}
  have hopen_dom : IsOpen roadScenarioDomain :=
    IsOpen.and (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous)
      (IsOpen.and (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const)
        (IsOpen.and (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
          (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)))
  have hopen : IsOpen Ω' := hopen_dom.sdiff isClosed_singleton
  have hbdd : Bornology.IsBounded Ω' := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨3, fun x hx ↦ ?_⟩
    have hx' : x ∈ roadScenarioDomain := hx.1
    have h0 : |x.ofLp 0| ≤ 2 := abs_le.mpr ⟨by linarith [hx'.1], by linarith [hx'.2.1]⟩
    have h1 : |x.ofLp 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx'.2.2.1], by linarith [hx'.2.2.2]⟩
    have hsq : ‖x‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      nlinarith [sq_abs (x.ofLp 0), sq_abs (x.ofLp 1),
        abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]
    nlinarith [norm_nonneg x]
  have hcl_sub : closure Ω' ⊆ closure roadScenarioDomain := closure_mono Set.sdiff_subset
  have hphi1_cont : ContinuousOn roadScenarioPhi1 (closure Ω') :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul (((EuclideanSpace.proj 0).continuous.sub continuous_const).pow 2)).sub
        (continuous_const.mul ((EuclideanSpace.proj 1).continuous.pow 2)))))).continuousOn).mono
      hcl_sub
  have hu_depot : u roadScenarioGoalDepot = v roadScenarioGoalDepot := by
    obtain ⟨hu1, hu2⟩ := hu_bc
    obtain ⟨hv1, hv2⟩ := hv_bc
    have hu1' := hu1 roadScenarioGoalDepot rfl
    have hu2' := hu2 roadScenarioGoalDepot rfl
    have hv1' := hv1 roadScenarioGoalDepot rfl
    have hv2' := hv2 roadScenarioGoalDepot rfl
    ext <;> linarith
  have haub_empty : aubrySet Ω' roadScenarioRunningCost1 roadScenarioRunningCost2
      roadScenarioLam roadScenarioRepairCost roadScenarioPhi2 = ∅ :=
    aubrySet_eq_empty_of_ne_zero fun _ _ ↦ Or.inl (by
      dsimp only [roadScenarioRunningCost1, roadScenarioLam, roadScenarioRepairCost]; norm_num)
  have heq_cl' : ∀ x ∈ closure Ω', u x = v x := by
    refine eq_of_isViscositySolution hopen hbdd hphi1_cont continuousOn_const continuousOn_const
      continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const
      (fun x _ ↦ mul_pos (by norm_num) (Real.exp_pos _))
      (fun _ _ ↦ show (0 : ℝ) < 3 by norm_num)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ show (0 : ℝ) ≤ 1 / 5 by norm_num)
      ⟨1, (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by simp).lipschitzOnWith⟩
      ⟨1, (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by simp).lipschitzOnWith⟩
      (hu_cont.mono hcl_sub) (hv_cont.mono hcl_sub) hu_visc hv_visc ?_
    intro x hx
    change x ∈ aubrySet Ω' roadScenarioRunningCost1 roadScenarioRunningCost2
      roadScenarioLam roadScenarioRepairCost roadScenarioPhi2 ∪ frontier Ω' at hx
    rw [haub_empty, empty_union] at hx
    by_cases hxp : x = roadScenarioGoalDepot
    · rw [hxp]; exact hu_depot
    · refine hbdry x ⟨hcl_sub hx.1, fun hx_int ↦ hx.2 ?_⟩
      rw [hopen.interior_eq]
      exact ⟨hopen_dom.interior_eq ▸ hx_int, hxp⟩
  intro x hx
  by_cases hxp : x = roadScenarioGoalDepot
  · rw [hxp]; exact hu_depot
  · refine heq_cl' x ?_
    rw [_root_.mem_closure_iff] at hx ⊢
    intro U hU hxU
    obtain ⟨y, hyU, hyd⟩ := hx (U \ {roadScenarioGoalDepot})
      (hU.sdiff isClosed_singleton) ⟨hxU, hxp⟩
    exact ⟨y, hyU.1, hyd, hyU.2⟩

end RoadScenario

end Papers.arxiv_2310_02966
