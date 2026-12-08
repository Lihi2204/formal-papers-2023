/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babooshka Shavazipour, Theodor J. Stewart,
   "A novel multi-stage multi-scenario multi-objective optimisation framework for adaptive
   robust decision-making under deep uncertainty", arXiv:2312.11745,
   https://arxiv.org/abs/2312.11745, DOI: https://doi.org/10.1016/j.omega.2025.103405. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Linear.Scalarization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Maximization Reference Point Goal Programming and Scenario Attainment

This module develops Pareto trade-offs, maximization Geoffrion proper efficiency, negation
duality (`J ↔ -J`), maximization signed achievement and augmented reference point goal programming
(`maxRgpObj`), exact linear epigraph reformulation with its sign-reversal counterexample, and
scenario-based multiobjective efficiency and attainment regions over a decision space `U`,
feasible set `S : Set U`, criterion index type `ι`, and scenario index type `Ω`, building on
`StronglyMaxDominates`, `IsWeaklyMaxEfficient`, and `IsMaxEfficient` from
`PaperLib.Optimization.Multiobjective.Linear.Scalarization`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Maximization Pareto hierarchy**: `IsMaxTradeOff`, single-coordinate maximization sufficiency,
  distinct-value trade-offs, and `IsMaxGeoffrionProperlyEfficient`.
- **Maximization RGP and epigraph LP**: `maxAchievementObj`, `maxRgpObj`,
  `IsMaxRgpEpigraphFeasible`, `maxRgpEpigraphSet`, `maxRgpEpigraphObj`, negation duality,
  monotonicity, unconditional Geoffrion proper efficiency of RGP minimizers, exact epigraph
  minimizer equivalence, and the sign-reversal pitfall counterexample.
- **Scenario efficiency and attainment regions**: `uncurryScenarioObj`, `IsScenarioEfficient`,
  `IsScenarioMaxEfficient`, `scenarioAttainmentSet`, `bestAttainmentRegion`,
  `worstAttainmentRegion`, `scenarioAttainmentCount`, monotonicity/antitonicity calculus, and
  concrete separation witnesses.

## Main definitions

* `Multiobjective.IsMaxTradeOff`: coordinatewise incomparability predicate `¬ y ≤ z ∧ ¬ z ≤ y`.
* `Multiobjective.IsMaxGeoffrionProperlyEfficient`: maximization Pareto efficiency together with
  a uniform trade-off bound `M > 0`.
* `Multiobjective.maxAchievementObj`, `Multiobjective.maxRgpObj`: maximization signed achievement
  `max_{i ∈ ι} w i * (g i - J u i)` and augmented RGP scalarization.
* `Multiobjective.IsMaxRgpEpigraphFeasible`, `Multiobjective.maxRgpEpigraphSet`,
  `Multiobjective.maxRgpEpigraphObj`: linear-programming epigraph feasibility predicate, feasible
  set, and objective for maximization RGP.
* `Multiobjective.uncurryScenarioObj`, `Multiobjective.IsScenarioEfficient`,
  `Multiobjective.IsScenarioMaxEfficient`: uncurried scenario objectives and cross-scenario
  minimization/maximization Pareto efficiency.
* `Multiobjective.scenarioAttainmentSet`, `Multiobjective.bestAttainmentRegion`,
  `Multiobjective.worstAttainmentRegion`, `Multiobjective.scenarioAttainmentCount`: scenario-based
  attainment sets, counts, and best/worst attainment regions.

## Main results

* `Multiobjective.stronglyMaxDominates_neg_iff`,
  `Multiobjective.isMaxGeoffrionProperlyEfficient_iff_neg`: negation duality identifying
  maximization efficiency of `J` with minimization efficiency of `-J`.
* `Multiobjective.isWeaklyMaxEfficient_of_isMinOn_maxRgpObj`,
  `Multiobjective.isMaxGeoffrionProperlyEfficient_of_isMinOn_maxRgpObj`,
  `Multiobjective.isMaxEfficient_of_isMinOn_maxRgpObj`: weak, strict, and Geoffrion proper
  efficiency of feasible `maxRgpObj` minimizers without convexity.
* `Multiobjective.isMinOn_maxRgpEpigraph_iff`,
  `Multiobjective.mem_and_isMinOn_maxRgpObj_iff_epigraph`,
  `Multiobjective.isMaxGeoffrionProperlyEfficient_of_isMinOn_maxRgpEpigraph`: exact maximization
  RGP epigraph minimizer equivalence and efficiency transfer.
* `Multiobjective.maxRgp_signReversal_wrongSign_uniqueMin`,
  `Multiobjective.maxRgp_signReversal_rightSign_uniqueMin`: sign-reversal counterexample showing
  that using `J u i - δ i = g i` for maximization selects a strongly dominated decision, whereas
  `J u i + δ i = g i` recovers the unique Geoffrion properly efficient maximizer.
* `Multiobjective.isScenarioMaxEfficient_of_isMinOn_maxRgpObj`,
  `Multiobjective.worstAttainmentRegion_subset_bestAttainmentRegion`,
  `Multiobjective.mem_worstAttainmentRegion_singleton_iff_le_inf'`: scenario RGP efficiency and
  attainment region calculus.

## References

* A. M. Geoffrion, *Proper efficiency and the theory of vector maximization*, J. Math. Anal. Appl.
  (1968).
* A. P. Wierzbicki, *The use of reference objectives in multiobjective optimization*, in
  *Multiple Criteria Decision Making Theory and Application*, Springer, Berlin, 1980.
* W. Ogryczak, *A goal programming model of the reference point method*, Ann. Oper. Res. **51**
  (1994), 33–44.
* K. Miettinen, *Nonlinear Multiobjective Optimization*, Kluwer Academic Publishers, 1998.
* A. Ben-Tal, L. El Ghaoui, and A. Nemirovski, *Robust Optimization*, Princeton University Press,
  2009.
* R. S. Burachik, C. Y. Kaya, and M. M. Rizvi, *A New Scalarization Technique to Approximate Pareto
  Fronts of Problems with Disconnected Feasible Sets*, J. Optim. Theory Appl. (2013).
* M. Ehrgott, J. Ide, and A. Schöbel, *Minmax robustness for multi-objective optimization
  problems*, European J. Oper. Res. (2014).

## Tags

multiobjective optimization, vector maximization, reference point method, goal programming,
Geoffrion proper efficiency, scenario optimization, attainment region
-/

public section

namespace Multiobjective

open PaperLib.Multiobjective

/-! ### Maximization trade-offs, single-coordinate efficiency, and Geoffrion proper efficiency -/

section MaxParetoDominance

section LT

variable {ι α : Type*} [LT α]

/-- Characterization of `StronglyMaxDominates` on `Fin 2 → α`. -/
theorem stronglyMaxDominates_fin_two {y z : Fin 2 → α} :
    StronglyMaxDominates y z ↔ z 0 < y 0 ∧ z 1 < y 1 := by
  simp only [stronglyMaxDominates_iff, Fin.forall_fin_two]

end LT

section LE

variable {ι α : Type*} [LE α]

/-- Two objective vectors `y, z : ι → α` exhibit a Pareto trade-off when `¬ y ≤ z ∧ ¬ z ≤ y`. -/
@[expose] def IsMaxTradeOff (y z : ι → α) : Prop := ¬ y ≤ z ∧ ¬ z ≤ y

theorem isMaxTradeOff_def (y z : ι → α) : IsMaxTradeOff y z = (¬ y ≤ z ∧ ¬ z ≤ y) := rfl

@[simp, grind =] theorem isMaxTradeOff_iff {y z : ι → α} :
    IsMaxTradeOff y z ↔ ¬ y ≤ z ∧ ¬ z ≤ y := Iff.rfl

/-- Symmetry of `IsMaxTradeOff`. -/
theorem IsMaxTradeOff.symm {y z : ι → α} (h : IsMaxTradeOff y z) : IsMaxTradeOff z y := ⟨h.2, h.1⟩

/-- Commutativity equivalence for `IsMaxTradeOff`. -/
theorem isMaxTradeOff_comm {y z : ι → α} : IsMaxTradeOff y z ↔ IsMaxTradeOff z y :=
  ⟨IsMaxTradeOff.symm, IsMaxTradeOff.symm⟩

end LE

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- Maximization strong dominance implies pointwise non-strict dominance `z ≤ y`. -/
theorem StronglyMaxDominates.le {y z : ι → α} (h : StronglyMaxDominates y z) : z ≤ y :=
  fun i ↦ (h i).le

/-- Maximizing a single coordinate `J · i₀` on `S` at `uStar ∈ S` implies weak efficiency. -/
theorem isWeaklyMaxEfficient_of_isMaxOn_coord {S : Set U} {J : U → ι → α} {uStar : U} (i₀ : ι)
    (huStar : uStar ∈ S) (hmax : IsMaxOn (fun u ↦ J u i₀) S uStar) :
    IsWeaklyMaxEfficient S J uStar :=
  ⟨huStar, fun _ hu hdom ↦ not_lt_of_ge (hmax hu) (hdom i₀)⟩

end Preorder

section PartialOrder

variable {U ι α : Type*} [PartialOrder α]

/-- Distinct objective vectors of two maximization Pareto-efficient solutions exhibit a Pareto
trade-off `IsMaxTradeOff (J u) (J v)`. -/
theorem isMaxTradeOff_of_isMaxEfficient_ne {S : Set U} {J : U → ι → α} {u v : U}
    (hu : IsMaxEfficient S J u) (hv : IsMaxEfficient S J v) (hne : J u ≠ J v) :
    IsMaxTradeOff (J u) (J v) :=
  ⟨fun hle ↦ hne ((isMaxEfficient_iff_eq_of_le.mp hu).2 v hv.mem hle).symm,
   fun hle ↦ hne ((isMaxEfficient_iff_eq_of_le.mp hv).2 u hu.mem hle)⟩

end PartialOrder

section MaxGeoffrionProperEfficiency

variable {U ι : Type*}

/-- `uStar` is maximization Geoffrion properly efficient on `S` for `J : U → ι → ℝ` if it is
maximization Pareto efficient and admits a uniform trade-off bound `M > 0`. -/
@[expose] def IsMaxGeoffrionProperlyEfficient (S : Set U) (J : U → ι → ℝ) (uStar : U) : Prop :=
  IsMaxEfficient S J uStar ∧
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ S, ∀ i, J uStar i < J u i →
      ∃ j, J u j < J uStar j ∧ J u i - J uStar i ≤ M * (J uStar j - J u j)

theorem isMaxGeoffrionProperlyEfficient_def (S : Set U) (J : U → ι → ℝ) (uStar : U) :
    IsMaxGeoffrionProperlyEfficient S J uStar =
      (IsMaxEfficient S J uStar ∧
        ∃ M : ℝ, 0 < M ∧ ∀ u ∈ S, ∀ i, J uStar i < J u i →
          ∃ j, J u j < J uStar j ∧ J u i - J uStar i ≤ M * (J uStar j - J u j)) := rfl

@[simp, grind =] theorem isMaxGeoffrionProperlyEfficient_iff {S : Set U} {J : U → ι → ℝ}
    {uStar : U} :
    IsMaxGeoffrionProperlyEfficient S J uStar ↔
      IsMaxEfficient S J uStar ∧
        ∃ M : ℝ, 0 < M ∧ ∀ u ∈ S, ∀ i, J uStar i < J u i →
          ∃ j, J u j < J uStar j ∧ J u i - J uStar i ≤ M * (J uStar j - J u j) := Iff.rfl

/-- Every maximization Geoffrion properly efficient decision is maximization Pareto efficient. -/
theorem IsMaxGeoffrionProperlyEfficient.isMaxEfficient {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (h : IsMaxGeoffrionProperlyEfficient S J uStar) : IsMaxEfficient S J uStar := h.1

/-- Feasibility projection for `IsMaxGeoffrionProperlyEfficient`. -/
theorem IsMaxGeoffrionProperlyEfficient.mem {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (h : IsMaxGeoffrionProperlyEfficient S J uStar) : uStar ∈ S := h.1.mem

/-- On `[Nonempty ι]`, maximization Geoffrion proper efficiency implies weak efficiency. -/
theorem IsMaxGeoffrionProperlyEfficient.isWeaklyMaxEfficient [Nonempty ι] {S : Set U}
    {J : U → ι → ℝ} {uStar : U} (h : IsMaxGeoffrionProperlyEfficient S J uStar) :
    IsWeaklyMaxEfficient S J uStar := h.isMaxEfficient.isWeaklyMaxEfficient

end MaxGeoffrionProperEfficiency

end MaxParetoDominance

/-! ### Maximization achievement, RGP scalarization, and epigraph formulation -/

section MaxRgpDefs

section EpigraphSetDefs

variable {U ι : Type*}

/-- Feasibility predicate for the maximization RGP epigraph reformulation: `u ∈ S`,
`J u i + δ i = g i` (shortfall below aspiration `g`), and `w i * δ i - φ ≤ 0` for all `i`. -/
@[expose] def IsMaxRgpEpigraphFeasible (S : Set U) (w g : ι → ℝ) (J : U → ι → ℝ)
    (u : U) (δ : ι → ℝ) (φ : ℝ) : Prop :=
  u ∈ S ∧ (∀ i, J u i + δ i = g i) ∧ ∀ i, w i * δ i - φ ≤ 0

theorem isMaxRgpEpigraphFeasible_def (S : Set U) (w g : ι → ℝ) (J : U → ι → ℝ)
    (u : U) (δ : ι → ℝ) (φ : ℝ) :
    IsMaxRgpEpigraphFeasible S w g J u δ φ =
      (u ∈ S ∧ (∀ i, J u i + δ i = g i) ∧ ∀ i, w i * δ i - φ ≤ 0) := rfl

@[simp, grind =] theorem isMaxRgpEpigraphFeasible_iff {S : Set U} {w g : ι → ℝ} {J : U → ι → ℝ}
    {u : U} {δ : ι → ℝ} {φ : ℝ} :
    IsMaxRgpEpigraphFeasible S w g J u δ φ ↔
      u ∈ S ∧ (∀ i, J u i + δ i = g i) ∧ ∀ i, w i * δ i - φ ≤ 0 := Iff.rfl

/-- Epigraph feasible set `{p | IsMaxRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}`. -/
@[expose] def maxRgpEpigraphSet (S : Set U) (w g : ι → ℝ) (J : U → ι → ℝ) :
    Set (U × (ι → ℝ) × ℝ) :=
  {p | IsMaxRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2}

theorem maxRgpEpigraphSet_def (S : Set U) (w g : ι → ℝ) (J : U → ι → ℝ) :
    maxRgpEpigraphSet S w g J = {p | IsMaxRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2} := rfl

@[simp, grind =] theorem mem_maxRgpEpigraphSet_iff {S : Set U} {w g : ι → ℝ} {J : U → ι → ℝ}
    {p : U × (ι → ℝ) × ℝ} :
    p ∈ maxRgpEpigraphSet S w g J ↔ IsMaxRgpEpigraphFeasible S w g J p.1 p.2.1 p.2.2 := Iff.rfl

end EpigraphSetDefs

section EpigraphObjDefs

variable {U ι : Type*} [Fintype ι]

/-- Linear objective `φ + ε * ∑ i, w i * δ i` of the maximization RGP epigraph reformulation. -/
@[expose] def maxRgpEpigraphObj (w : ι → ℝ) (ε : ℝ) (p : U × (ι → ℝ) × ℝ) : ℝ :=
  p.2.2 + ε * ∑ i, w i * p.2.1 i

theorem maxRgpEpigraphObj_def (w : ι → ℝ) (ε : ℝ) (p : U × (ι → ℝ) × ℝ) :
    maxRgpEpigraphObj w ε p = p.2.2 + ε * ∑ i, w i * p.2.1 i := rfl

@[simp, grind =] theorem maxRgpEpigraphObj_apply (w : ι → ℝ) (ε : ℝ) (p : U × (ι → ℝ) × ℝ) :
    maxRgpEpigraphObj w ε p = p.2.2 + ε * ∑ i, w i * p.2.1 i := rfl

end EpigraphObjDefs

section ObjDefs

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximization worst weighted goal shortfall `max_{i ∈ ι} w i * (g i - J u i)`. -/
@[expose] noncomputable def maxAchievementObj (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (g i - J u i)

theorem maxAchievementObj_def (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    maxAchievementObj w g J u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (g i - J u i) := rfl

@[simp, grind =] theorem maxAchievementObj_apply (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    maxAchievementObj w g J u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (g i - J u i) := rfl

/-- Every weighted shortfall `w i * (g i - J u i)` is bounded above by `maxAchievementObj`. -/
theorem le_maxAchievementObj (w g : ι → ℝ) (J : U → ι → ℝ) (u : U) (i : ι) :
    w i * (g i - J u i) ≤ maxAchievementObj w g J u :=
  Finset.le_sup' (fun j ↦ w j * (g j - J u j)) (Finset.mem_univ i)

/-- Upper-bound characterization of `maxAchievementObj w g J u ≤ c`. -/
theorem maxAchievementObj_le_iff {w g : ι → ℝ} {J : U → ι → ℝ} {u : U} {c : ℝ} :
    maxAchievementObj w g J u ≤ c ↔ ∀ i, w i * (g i - J u i) ≤ c := by
  simp only [maxAchievementObj_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Strict upper-bound characterization of `maxAchievementObj w g J u < c`. -/
theorem maxAchievementObj_lt_iff {w g : ι → ℝ} {J : U → ι → ℝ} {u : U} {c : ℝ} :
    maxAchievementObj w g J u < c ↔ ∀ i, w i * (g i - J u i) < c := by
  simp only [maxAchievementObj_apply, Finset.sup'_lt_iff, Finset.mem_univ, forall_const]

/-- Augmented maximization reference point goal programming (RGP) scalarization
`max_{i} w i * (g i - J u i) + ε * ∑ i, w i * (g i - J u i)`. -/
@[expose] noncomputable def maxRgpObj (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (u : U) : ℝ :=
  maxAchievementObj w g J u + ε * ∑ i, w i * (g i - J u i)

theorem maxRgpObj_def (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (u : U) :
    maxRgpObj w g ε J u = maxAchievementObj w g J u + ε * ∑ i, w i * (g i - J u i) := rfl

@[simp, grind =] theorem maxRgpObj_apply (w g : ι → ℝ) (ε : ℝ) (J : U → ι → ℝ) (u : U) :
    maxRgpObj w g ε J u = maxAchievementObj w g J u + ε * ∑ i, w i * (g i - J u i) := rfl

end ObjDefs

end MaxRgpDefs

/-! ### Negation duality, RGP efficiency, epigraph equivalence, and sign-reversal counterexample -/

section MaxRgpDualityAndEfficiency

section NegationDuality

variable {U ι : Type*}

/-- Maximization strong dominance `StronglyMaxDominates y z` equals
`StronglyDominates (-y) (-z)`. -/
theorem stronglyMaxDominates_neg_iff {y z : ι → ℝ} :
    StronglyMaxDominates y z ↔ StronglyDominates (-y) (-z) := by
  simp only [stronglyMaxDominates_iff, stronglyDominates_iff, Pi.neg_apply, neg_lt_neg_iff]

/-- Maximization Geoffrion proper efficiency for `J` equals minimization Geoffrion proper
efficiency for `-J`. -/
theorem isMaxGeoffrionProperlyEfficient_iff_neg {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsMaxGeoffrionProperlyEfficient S J uStar ↔ IsGeoffrionProperlyEfficient S (-J) uStar := by
  rw [isMaxGeoffrionProperlyEfficient_iff, isGeoffrionProperlyEfficient_iff,
    isMaxEfficient_iff_isEfficient_neg]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ ?_
  simp only [Pi.neg_apply, neg_lt_neg_iff, neg_sub_neg]

end NegationDuality

section MonotonicityAndEfficiency

private lemma weightedShortfallSum_anti {U ι : Type*} [Fintype ι] {w g : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {J : U → ι → ℝ} {u v : U} (huv : J u ≤ J v) :
    ∑ i, w i * (g i - J v i) ≤ ∑ i, w i * (g i - J u i) :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (huv i) _) (hw i)

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- Antitonicity of `maxAchievementObj` under `J u ≤ J v` when `∀ i, 0 ≤ w i`. -/
theorem maxAchievementObj_anti {w g : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {J : U → ι → ℝ} {u v : U}
    (huv : J u ≤ J v) : maxAchievementObj w g J v ≤ maxAchievementObj w g J u :=
  maxAchievementObj_le_iff.mpr fun i ↦
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (huv i) _) (hw i)).trans
      (le_maxAchievementObj w g J u i)

/-- Strict antitonicity of `maxAchievementObj` under `StronglyMaxDominates (J v) (J u)` when
`∀ i, 0 < w i`. -/
theorem maxAchievementObj_lt_of_stronglyMaxDominates {w g : ι → ℝ} (hw : ∀ i, 0 < w i)
    {J : U → ι → ℝ} {u v : U} (huv : StronglyMaxDominates (J v) (J u)) :
    maxAchievementObj w g J v < maxAchievementObj w g J u :=
  maxAchievementObj_lt_iff.mpr fun i ↦
    (mul_lt_mul_of_pos_left (sub_lt_sub_left (huv i) _) (hw i)).trans_le
      (le_maxAchievementObj w g J u i)

/-- Antitonicity of `maxRgpObj` under `J u ≤ J v` when `∀ i, 0 ≤ w i` and `0 ≤ ε`. -/
theorem maxRgpObj_anti {w g : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i) (hε : 0 ≤ ε)
    {J : U → ι → ℝ} {u v : U} (huv : J u ≤ J v) :
    maxRgpObj w g ε J v ≤ maxRgpObj w g ε J u :=
  add_le_add (maxAchievementObj_anti hw huv)
    (mul_le_mul_of_nonneg_left (weightedShortfallSum_anti hw huv) hε)

/-- Strict antitonicity of `maxRgpObj` under `J u < J v` when `∀ i, 0 < w i` and `0 < ε`. -/
theorem maxRgpObj_strictAnti_of_pos {w g : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    {J : U → ι → ℝ} {u v : U} (huv : J u < J v) :
    maxRgpObj w g ε J v < maxRgpObj w g ε J u := by
  obtain ⟨hle, i₀, hlt⟩ := Pi.lt_def.mp huv
  have hsum : ∑ i, w i * (g i - J v i) < ∑ i, w i * (g i - J u i) :=
    Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (hle i) _) (hw i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (sub_lt_sub_left hlt _) (hw i₀)⟩
  exact add_lt_add_of_le_of_lt (maxAchievementObj_anti (fun i ↦ (hw i).le) hle)
    (mul_lt_mul_of_pos_left hsum hε)

/-- Strict antitonicity of `maxRgpObj` under `StronglyMaxDominates (J u) (J v)` when
`∀ i, 0 < w i` and `0 ≤ ε`. -/
theorem maxRgpObj_lt_of_stronglyMaxDominates {w g : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 < w i)
    (hε : 0 ≤ ε) {J : U → ι → ℝ} {u v : U} (huv : StronglyMaxDominates (J u) (J v)) :
    maxRgpObj w g ε J u < maxRgpObj w g ε J v :=
  add_lt_add_of_lt_of_le (maxAchievementObj_lt_of_stronglyMaxDominates hw huv)
    (mul_le_mul_of_nonneg_left
      (weightedShortfallSum_anti (fun i ↦ (hw i).le) (StronglyMaxDominates.le huv)) hε)

/-- Strict antitonicity of `maxRgpObj` under `StronglyMaxDominates (J u) (J v)` when
`∀ i, 0 ≤ w i`, `∃ i₀, 0 < w i₀`, and `0 < ε`. -/
theorem maxRgpObj_lt_of_stronglyMaxDominates_of_eps_pos {w g : ι → ℝ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) (hε : 0 < ε) {J : U → ι → ℝ} {u v : U}
    (huv : StronglyMaxDominates (J u) (J v)) :
    maxRgpObj w g ε J u < maxRgpObj w g ε J v := by
  obtain ⟨i₀, hi₀⟩ := hw_pos
  have hsum : ∑ i, w i * (g i - J u i) < ∑ i, w i * (g i - J v i) :=
    Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left (huv i).le _) (hw i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (sub_lt_sub_left (huv i₀) _) hi₀⟩
  exact add_lt_add_of_le_of_lt (maxAchievementObj_anti hw (StronglyMaxDominates.le huv))
    (mul_lt_mul_of_pos_left hsum hε)

/-- Feasible minimizers of `maxRgpObj w g ε J` with strictly positive weights and `0 ≤ ε` are
weakly maximization Pareto efficient. -/
theorem isWeaklyMaxEfficient_of_isMinOn_maxRgpObj {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hε : 0 ≤ ε)
    (hmin : IsMinOn (maxRgpObj w g ε J) S uStar) : IsWeaklyMaxEfficient S J uStar :=
  ⟨huStar, fun _ hu hdom ↦
    not_lt_of_ge (isMinOn_iff.mp hmin _ hu) (maxRgpObj_lt_of_stronglyMaxDominates hw hε hdom)⟩

/-- Feasible minimizers of `maxRgpObj w g ε J` with `∀ i, 0 ≤ w i`, `∃ i₀, 0 < w i₀`, and `0 < ε`
are weakly maximization Pareto efficient. -/
theorem isWeaklyMaxEfficient_of_isMinOn_maxRgpObj_of_eps_pos {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) (hε : 0 < ε) (hmin : IsMinOn (maxRgpObj w g ε J) S uStar) :
    IsWeaklyMaxEfficient S J uStar :=
  ⟨huStar, fun _ hu hdom ↦ not_lt_of_ge (isMinOn_iff.mp hmin _ hu)
    (maxRgpObj_lt_of_stronglyMaxDominates_of_eps_pos hw hw_pos hε hdom)⟩

/-- Feasible minimizers of `maxRgpObj w g ε J` with strictly positive weights and `0 < ε` are
maximization Geoffrion properly efficient (with no convexity assumption). -/
theorem isMaxGeoffrionProperlyEfficient_of_isMinOn_maxRgpObj {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    (hmin : IsMinOn (maxRgpObj w g ε J) S uStar) : IsMaxGeoffrionProperlyEfficient S J uStar := by
  classical
  -- Step 1: Pareto maximization efficiency and positive trade-off constant `M`.
  refine ⟨⟨huStar, fun _ hu hlt ↦
    not_lt_of_ge (isMinOn_iff.mp hmin _ hu) (maxRgpObj_strictAnti_of_pos hw hε hlt)⟩, ?_⟩
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  have hwMin_le : ∀ i, wMin ≤ w i := fun i ↦ Finset.inf'_le w (Finset.mem_univ i)
  have hW_pos : 0 < ∑ r, w r := Finset.sum_pos (fun r _ ↦ hw r) Finset.univ_nonempty
  refine ⟨((1 + ε) * ∑ r, w r) / (ε * wMin), by positivity, fun u hu i hi ↦ ?_⟩
  -- Step 2: Bound the achievement shortfall difference by the compensating index set `P`.
  let P : Finset ι := Finset.univ.filter fun r ↦ J u r < J uStar r
  have hP_nn : ∀ r ∈ P, 0 ≤ w r * (J uStar r - J u r) := fun r hr ↦
    mul_nonneg (hw r).le (sub_pos.mpr (Finset.mem_filter.mp hr).2).le
  obtain ⟨r₁, -, hr₁⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun r ↦ w r * (g r - J u r))
  have hba : maxAchievementObj w g J u - maxAchievementObj w g J uStar ≤
      ∑ r ∈ P, w r * (J uStar r - J u r) := by
    have hdiff : maxAchievementObj w g J u - maxAchievementObj w g J uStar ≤
        w r₁ * (J uStar r₁ - J u r₁) := by
      have hle := le_maxAchievementObj w g J uStar r₁; rw [maxAchievementObj_apply, hr₁]; linarith
    refine hdiff.trans ?_
    by_cases hr₁P : r₁ ∈ P
    · exact Finset.single_le_sum hP_nn hr₁P
    · have hr₁_le : J uStar r₁ ≤ J u r₁ :=
        not_lt.mp fun hlt ↦ hr₁P (Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hlt⟩)
      exact (mul_nonpos_of_nonneg_of_nonpos (hw r₁).le (sub_nonpos.mpr hr₁_le)).trans
        (Finset.sum_nonneg hP_nn)
  -- Step 3: Compare `maxRgpObj uStar ≤ maxRgpObj u` and isolate `P` vs `Pᶜ`.
  have hsum_le : ε * ∑ r, w r * (J u r - J uStar r) ≤
      maxAchievementObj w g J u - maxAchievementObj w g J uStar := by
    have hmin_u := isMinOn_iff.mp hmin u hu; simp only [maxRgpObj_apply] at hmin_u
    have hsub : ∑ r, w r * (g r - J uStar r) - ∑ r, w r * (g r - J u r) =
        ∑ r, w r * (J u r - J uStar r) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    nlinarith
  have hi_le_Pc : w i * (J u i - J uStar i) ≤ ∑ r ∈ Pᶜ, w r * (J u r - J uStar r) := by
    refine Finset.single_le_sum (f := fun r ↦ w r * (J u r - J uStar r)) (fun r hr ↦ ?_)
      (Finset.mem_compl.mpr fun hmem ↦ hi.not_gt (Finset.mem_filter.mp hmem).2)
    have hle : J uStar r ≤ J u r :=
      not_lt.mp fun hlt ↦ Finset.mem_compl.mp hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)
    exact mul_nonneg (hw r).le (sub_nonneg.mpr hle)
  have hsplit := Finset.sum_add_sum_compl P (fun r ↦ w r * (J u r - J uStar r))
  have hP_neg : ∑ r ∈ P, w r * (J u r - J uStar r) = -∑ r ∈ P, w r * (J uStar r - J u r) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hkey : ε * (w i * (J u i - J uStar i)) ≤ (1 + ε) * ∑ r ∈ P, w r * (J uStar r - J u r) := by
    nlinarith
  -- Step 4: Pick `j ∈ P` maximizing `J uStar r - J u r` and deduce the trade-off bound.
  have hP_pos : 0 < ∑ r ∈ P, w r * (J uStar r - J u r) := by
    have hpos_lhs : 0 < ε * (w i * (J u i - J uStar i)) :=
      mul_pos hε (mul_pos (hw i) (sub_pos.mpr hi))
    nlinarith
  have hP_ne : P.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hP_pos; exact lt_irrefl 0 hP_pos
  obtain ⟨j, hjP, hjmax⟩ := Finset.exists_max_image P (fun r ↦ J uStar r - J u r) hP_ne
  have hj_lt : J u j < J uStar j := (Finset.mem_filter.mp hjP).2
  refine ⟨j, hj_lt, ?_⟩
  have hP_le : ∑ r ∈ P, w r * (J uStar r - J u r) ≤ (∑ r, w r) * (J uStar j - J u j) :=
    (Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hjmax r hr) (hw r).le).trans
      ((Finset.sum_mul ..).symm.le.trans (mul_le_mul_of_nonneg_right
        (Finset.sum_le_univ_sum_of_nonneg fun r ↦ (hw r).le) (sub_pos.mpr hj_lt).le))
  have hmin_bound :
      (ε * wMin) * (J u i - J uStar i) ≤ ((1 + ε) * ∑ r, w r) * (J uStar j - J u j) := by
    calc (ε * wMin) * (J u i - J uStar i)
        ≤ ε * (w i * (J u i - J uStar i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hwMin_le i) (sub_pos.mpr hi).le)
            hε.le |>.trans_eq' (mul_assoc _ _ _).symm
      _ ≤ (1 + ε) * ∑ r ∈ P, w r * (J uStar r - J u r) := hkey
      _ ≤ (1 + ε) * ((∑ r, w r) * (J uStar j - J u j)) :=
          mul_le_mul_of_nonneg_left hP_le (by positivity)
      _ = ((1 + ε) * ∑ r, w r) * (J uStar j - J u j) := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hε hwMin_pos)]; linarith

/-- Feasible minimizers of `maxRgpObj w g ε J` with strictly positive weights and `0 < ε` are
maximization Pareto efficient. -/
theorem isMaxEfficient_of_isMinOn_maxRgpObj {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    (hmin : IsMinOn (maxRgpObj w g ε J) S uStar) : IsMaxEfficient S J uStar :=
  (isMaxGeoffrionProperlyEfficient_of_isMinOn_maxRgpObj huStar hw hε hmin).isMaxEfficient

end MonotonicityAndEfficiency

section EpigraphEquivalence

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

private lemma maxRgpObj_le_maxRgpEpigraphObj {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {p : U × (ι → ℝ) × ℝ} (hp : p ∈ maxRgpEpigraphSet S w g J) :
    maxRgpObj w g ε J p.1 ≤ maxRgpEpigraphObj w ε p := by
  obtain ⟨-, hδ, hφ⟩ := mem_maxRgpEpigraphSet_iff.mp hp
  have hδeq : ∀ i, p.2.1 i = g i - J p.1 i := fun i ↦ eq_sub_of_add_eq' (hδ i)
  have hach : maxAchievementObj w g J p.1 ≤ p.2.2 :=
    maxAchievementObj_le_iff.mpr fun i ↦ by rw [← hδeq i]; exact sub_nonpos.mp (hφ i)
  simp only [maxRgpObj_apply, maxRgpEpigraphObj_apply]
  refine add_le_add hach (le_of_eq ?_)
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hδeq i]

/-- **Exact maximization RGP epigraph characterization**: `(uStar, δStar, φStar)` belongs to
`maxRgpEpigraphSet S w g J` and minimizes `maxRgpEpigraphObj w ε` over it iff `uStar ∈ S`,
`δStar i = g i - J uStar i`, `φStar = maxAchievementObj w g J uStar`, and `uStar` minimizes
`maxRgpObj w g ε J` on `S`. -/
theorem isMinOn_maxRgpEpigraph_iff {S : Set U} {w g : ι → ℝ} {ε : ℝ} {J : U → ι → ℝ}
    {uStar : U} {δStar : ι → ℝ} {φStar : ℝ} :
    ((uStar, δStar, φStar) ∈ maxRgpEpigraphSet S w g J ∧
      IsMinOn (maxRgpEpigraphObj w ε) (maxRgpEpigraphSet S w g J) (uStar, δStar, φStar)) ↔
      uStar ∈ S ∧ (δStar = fun i ↦ g i - J uStar i) ∧
        φStar = maxAchievementObj w g J uStar ∧ IsMinOn (maxRgpObj w g ε J) S uStar := by
  -- Step 1: Define the canonical epigraph lift of each `u ∈ S`.
  have hcan : ∀ u ∈ S,
      (u, (fun i ↦ g i - J u i), maxAchievementObj w g J u) ∈ maxRgpEpigraphSet S w g J :=
    fun u hu ↦ ⟨hu, fun i ↦ by ring, fun i ↦ sub_nonpos.mpr (le_maxAchievementObj w g J u i)⟩
  constructor
  · -- Step 2: Forward direction: epigraph feasibility locks `δStar`, lift comparison locks `φStar`.
    rintro ⟨hmem, hmin⟩
    obtain ⟨huStar, hδ, hφ⟩ := mem_maxRgpEpigraphSet_iff.mp hmem
    have hδeq : δStar = fun i ↦ g i - J uStar i := funext fun i ↦ eq_sub_of_add_eq' (hδ i)
    have hle_can := isMinOn_iff.mp hmin _ (hcan uStar huStar)
    simp only [maxRgpEpigraphObj_apply, hδeq] at hle_can
    have hφeq : φStar = maxAchievementObj w g J uStar := le_antisymm (by linarith)
      (maxAchievementObj_le_iff.mpr fun i ↦ by
        have hφi := hφ i; dsimp only at hφi; rw [hδeq] at hφi; exact sub_nonpos.mp hφi)
    refine ⟨huStar, hδeq, hφeq, fun u hu ↦ ?_⟩
    have hcmp := isMinOn_iff.mp hmin _ (hcan u hu)
    simp only [maxRgpEpigraphObj_apply, hδeq, hφeq] at hcmp
    exact hcmp
  · -- Step 3: Backward direction: bound any feasible triple via `maxRgpObj_le_maxRgpEpigraphObj`.
    rintro ⟨huStar, hδeq, hφeq, hmin⟩
    refine ⟨by rw [hδeq, hφeq]; exact hcan uStar huStar, fun p hp ↦ ?_⟩
    calc maxRgpEpigraphObj w ε (uStar, δStar, φStar)
        = maxRgpObj w g ε J uStar := by rw [hδeq, hφeq]; rfl
      _ ≤ maxRgpObj w g ε J p.1 := isMinOn_iff.mp hmin _ (mem_maxRgpEpigraphSet_iff.mp hp).1
      _ ≤ maxRgpEpigraphObj w ε p := maxRgpObj_le_maxRgpEpigraphObj hp

/-- Existential epigraph equivalence for feasible minimizers of `maxRgpObj`. -/
theorem mem_and_isMinOn_maxRgpObj_iff_epigraph {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} :
    (uStar ∈ S ∧ IsMinOn (maxRgpObj w g ε J) S uStar) ↔
      ∃ (δStar : ι → ℝ) (φStar : ℝ),
        (uStar, δStar, φStar) ∈ maxRgpEpigraphSet S w g J ∧
          IsMinOn (maxRgpEpigraphObj w ε) (maxRgpEpigraphSet S w g J) (uStar, δStar, φStar) :=
  ⟨fun ⟨hu, hmin⟩ ↦ ⟨fun i ↦ g i - J uStar i, maxAchievementObj w g J uStar,
      isMinOn_maxRgpEpigraph_iff.mpr ⟨hu, rfl, rfl, hmin⟩⟩,
    fun ⟨_, _, h⟩ ↦ by obtain ⟨hu, -, -, hmin⟩ := isMinOn_maxRgpEpigraph_iff.mp h; exact ⟨hu, hmin⟩⟩

/-- Minimizers of `maxRgpEpigraphObj w ε` on `maxRgpEpigraphSet S w g J` with `∀ i, 0 < w i` and
`0 < ε` are maximization Geoffrion properly efficient. -/
theorem isMaxGeoffrionProperlyEfficient_of_isMinOn_maxRgpEpigraph {S : Set U} {w g : ι → ℝ}
    {ε : ℝ} {J : U → ι → ℝ} {uStar : U} {δStar : ι → ℝ} {φStar : ℝ} (hw : ∀ i, 0 < w i)
    (hε : 0 < ε) (hmem : (uStar, δStar, φStar) ∈ maxRgpEpigraphSet S w g J)
    (hmin : IsMinOn (maxRgpEpigraphObj w ε) (maxRgpEpigraphSet S w g J) (uStar, δStar, φStar)) :
    IsMaxGeoffrionProperlyEfficient S J uStar :=
  let ⟨huStar, _, _, hminObj⟩ := isMinOn_maxRgpEpigraph_iff.mp ⟨hmem, hmin⟩
  isMaxGeoffrionProperlyEfficient_of_isMinOn_maxRgpObj huStar hw hε hminObj

/-- Minimizers of `maxRgpEpigraphObj w ε` on `maxRgpEpigraphSet S w g J` with `∀ i, 0 < w i` and
`0 < ε` are maximization Pareto efficient. -/
theorem isMaxEfficient_of_isMinOn_maxRgpEpigraph {S : Set U} {w g : ι → ℝ} {ε : ℝ}
    {J : U → ι → ℝ} {uStar : U} {δStar : ι → ℝ} {φStar : ℝ} (hw : ∀ i, 0 < w i) (hε : 0 < ε)
    (hmem : (uStar, δStar, φStar) ∈ maxRgpEpigraphSet S w g J)
    (hmin : IsMinOn (maxRgpEpigraphObj w ε) (maxRgpEpigraphSet S w g J) (uStar, δStar, φStar)) :
    IsMaxEfficient S J uStar :=
  (isMaxGeoffrionProperlyEfficient_of_isMinOn_maxRgpEpigraph hw hε hmem hmin).isMaxEfficient

end EpigraphEquivalence

section SignReversalCounterexample

private lemma wrongSign_eval {u : ℝ} {δ : Fin 2 → ℝ} {φ : ℝ} {ε : ℝ}
    (hδ : ∀ i : Fin 2, (![u, 2 * u] : Fin 2 → ℝ) i - δ i = (![1, 2] : Fin 2 → ℝ) i)
    (hφ : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * δ i - φ ≤ 0) :
    δ 0 = u - 1 ∧ δ 1 = 2 * u - 2 ∧ δ 0 ≤ φ ∧
      maxRgpEpigraphObj (![1, 1] : Fin 2 → ℝ) ε (u, δ, φ) = φ + ε * (3 * u - 3) := by
  have hδ0 : δ 0 = u - 1 := by
    have h := hδ 0
    simp only [Matrix.cons_val_zero] at h
    linarith
  have hδ1 : δ 1 = 2 * u - 2 := by
    have h := hδ 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linarith
  have hφ0 : δ 0 ≤ φ := by
    have h := hφ 0
    simp only [Matrix.cons_val_zero, one_mul] at h
    linarith
  refine ⟨hδ0, hδ1, hφ0, ?_⟩
  simp only [maxRgpEpigraphObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, hδ0, hδ1]
  ring

private lemma rightSign_eval {u : ℝ} {δ : Fin 2 → ℝ} {φ : ℝ} {ε : ℝ}
    (hδ : ∀ i : Fin 2, (![u, 2 * u] : Fin 2 → ℝ) i + δ i = (![1, 2] : Fin 2 → ℝ) i)
    (hφ : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * δ i - φ ≤ 0) :
    δ 0 = 1 - u ∧ δ 1 = 2 - 2 * u ∧ δ 1 ≤ φ ∧
      maxRgpEpigraphObj (![1, 1] : Fin 2 → ℝ) ε (u, δ, φ) = φ + ε * (3 - 3 * u) := by
  have hδ0 : δ 0 = 1 - u := by
    have h := hδ 0
    simp only [Matrix.cons_val_zero] at h
    linarith
  have hδ1 : δ 1 = 2 - 2 * u := by
    have h := hδ 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linarith
  have hφ1 : δ 1 ≤ φ := by
    have h := hφ 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul] at h
    linarith
  refine ⟨hδ0, hδ1, hφ1, ?_⟩
  simp only [maxRgpEpigraphObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, hδ0, hδ1]
  ring

/-- Sign-reversal counterexample (wrong sign `J u i - δ i = g i`): on `Set.Icc (0 : ℝ) 1` with
`J t = ![t, 2 * t]`, `w = ![1, 1]`, `g = ![1, 2]`, and `ε > 0`, minimizing `φ + ε * ∑ i, w i * δ i`
subject to `J u i - δ i = g i` and `w i * δ i - φ ≤ 0` uniquely selects `(0, ![-1, -2], -1)`,
while `J 1` strongly dominates `J 0` so `0` fails weak maximization efficiency. -/
theorem maxRgp_signReversal_wrongSign_uniqueMin {ε : ℝ} (hε : 0 < ε) :
    let S : Set ℝ := Set.Icc (0 : ℝ) 1
    let J : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 2 * t]
    let E : Set (ℝ × (Fin 2 → ℝ) × ℝ) :=
      {p | p.1 ∈ S ∧ (∀ i : Fin 2, J p.1 i - p.2.1 i = (![1, 2] : Fin 2 → ℝ) i) ∧
        ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * p.2.1 i - p.2.2 ≤ 0}
    ((0 : ℝ), ![-1, -2], -1) ∈ E ∧
      IsMinOn (maxRgpEpigraphObj ![1, 1] ε) E ((0 : ℝ), ![-1, -2], -1) ∧
      (∀ p ∈ E, IsMinOn (maxRgpEpigraphObj ![1, 1] ε) E p → p = ((0 : ℝ), ![-1, -2], -1)) ∧
      StronglyMaxDominates (J 1) (J 0) ∧ ¬ IsWeaklyMaxEfficient S J 0 := by
  intro S J E
  -- Step 1: Verify feasibility of `(0, ![-1, -2], -1)`, evaluate objective, and check `J 1 > J 0`.
  have hmem0 : ((0 : ℝ), ![-1, -2], -1) ∈ E :=
    ⟨⟨le_rfl, zero_le_one⟩, fun i ↦ by fin_cases i <;> simp [J], fun i ↦ by fin_cases i <;> simp⟩
  have hval0 :
      maxRgpEpigraphObj (![1, 1] : Fin 2 → ℝ) ε ((0 : ℝ), ![-1, -2], -1) = -(1 + 3 * ε) := by
    simp only [maxRgpEpigraphObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hdom : StronglyMaxDominates (J 1) (J 0) := by
    rw [stronglyMaxDominates_fin_two]; simp [J]
  -- Step 2: Establish optimality and uniqueness via `wrongSign_eval`.
  refine ⟨hmem0, isMinOn_iff.mpr fun ⟨u, δ, φ⟩ ⟨hu, hδ, hφ⟩ ↦ ?_, fun ⟨u, δ, φ⟩ hp hmin ↦ ?_,
    hdom, fun hW ↦ hW.not_stronglyMaxDominates (u := 1) ⟨zero_le_one, le_rfl⟩ hdom⟩
  · obtain ⟨_, _, hφ0, heval⟩ := wrongSign_eval (ε := ε) hδ hφ
    rw [hval0, heval]; have hu0 : 0 ≤ u := hu.1; nlinarith
  · have hle := isMinOn_iff.mp hmin _ hmem0
    obtain ⟨hu, hδ, hφ⟩ := hp; obtain ⟨hδ0, hδ1, hφ0, heval⟩ := wrongSign_eval (ε := ε) hδ hφ
    rw [hval0, heval] at hle; dsimp only at hδ0 hδ1 hφ0 hle
    have hu0 : 0 ≤ u := hu.1; have hu_zero : u = 0 := by nlinarith
    have hφ_neg1 : φ = -1 := by nlinarith
    subst hu_zero hφ_neg1
    have hδ_eq : δ = ![-1, -2] := by ext i; fin_cases i <;> simp [hδ0, hδ1]
    subst hδ_eq; rfl

/-- Sign-reversal counterexample (correct sign `J u i + δ i = g i`): on `Set.Icc (0 : ℝ) 1` with
`J t = ![t, 2 * t]`, `w = ![1, 1]`, `g = ![1, 2]`, and `ε > 0`, minimizing `maxRgpEpigraphObj w ε`
on `maxRgpEpigraphSet S w g J` uniquely selects `(1, ![0, 0], 0)` and certifies
`IsMaxGeoffrionProperlyEfficient S J 1`. -/
theorem maxRgp_signReversal_rightSign_uniqueMin {ε : ℝ} (hε : 0 < ε) :
    let S : Set ℝ := Set.Icc (0 : ℝ) 1
    let J : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 2 * t]
    let E := maxRgpEpigraphSet S ![1, 1] ![1, 2] J
    ((1 : ℝ), ![0, 0], 0) ∈ E ∧ IsMinOn (maxRgpEpigraphObj ![1, 1] ε) E ((1 : ℝ), ![0, 0], 0) ∧
      (∀ p ∈ E, IsMinOn (maxRgpEpigraphObj ![1, 1] ε) E p → p = ((1 : ℝ), ![0, 0], 0)) ∧
      IsMaxGeoffrionProperlyEfficient S J 1 := by
  intro S J E
  -- Step 1: Verify feasibility and optimality of `(1, ![0, 0], 0)` via `rightSign_eval`.
  have hmem1 : ((1 : ℝ), ![0, 0], 0) ∈ E :=
    ⟨⟨zero_le_one, le_rfl⟩, fun i ↦ by fin_cases i <;> simp [J], fun i ↦ by fin_cases i <;> simp⟩
  have hval1 : maxRgpEpigraphObj (![1, 1] : Fin 2 → ℝ) ε ((1 : ℝ), ![0, 0], 0) = 0 := by
    simp [maxRgpEpigraphObj_apply]
  have hmin1 : IsMinOn (maxRgpEpigraphObj ![1, 1] ε) E ((1 : ℝ), ![0, 0], 0) :=
    isMinOn_iff.mpr fun ⟨u, δ, φ⟩ ⟨hu, hδ, hφ⟩ ↦ by
      obtain ⟨_, hδ1, hφ1, heval⟩ := rightSign_eval (ε := ε) hδ hφ
      rw [hval1, heval]; have hu1 : u ≤ 1 := hu.2; nlinarith
  -- Step 2: Deduce uniqueness and transfer maximization Geoffrion proper efficiency.
  refine ⟨hmem1, hmin1, fun ⟨u, δ, φ⟩ hp hmin ↦ ?_,
    isMaxGeoffrionProperlyEfficient_of_isMinOn_maxRgpEpigraph
      (fun i ↦ by fin_cases i <;> norm_num) hε hmem1 hmin1⟩
  have hle := isMinOn_iff.mp hmin _ hmem1
  obtain ⟨hu, hδ, hφ⟩ := mem_maxRgpEpigraphSet_iff.mp hp
  obtain ⟨hδ0, hδ1, hφ1, heval⟩ := rightSign_eval (ε := ε) hδ hφ
  rw [hval1, heval] at hle; dsimp only at hδ0 hδ1 hφ1 hle
  have hu1 : u ≤ 1 := hu.2; have hu_one : u = 1 := by nlinarith
  have hφ_zero : φ = 0 := by nlinarith
  subst hu_one hφ_zero
  have hδ_eq : δ = ![0, 0] := by ext i; fin_cases i <;> simp [hδ0, hδ1]
  subst hδ_eq; rfl

end SignReversalCounterexample

end MaxRgpDualityAndEfficiency

/-! ### Scenario multiobjective efficiency and scenario-based attainment regions -/

section ScenarioEfficiency

variable {U Ω ι α : Type*}

/-- Uncurries a scenario-indexed objective map `F : U → Ω → ι → α` into `U → Ω × ι → α`. -/
@[expose] def uncurryScenarioObj (F : U → Ω → ι → α) (u : U) : Ω × ι → α :=
  Function.uncurry (F u)

theorem uncurryScenarioObj_def (F : U → Ω → ι → α) (u : U) :
    uncurryScenarioObj F u = Function.uncurry (F u) := rfl

@[simp, grind =] theorem uncurryScenarioObj_apply (F : U → Ω → ι → α) (u : U) (q : Ω × ι) :
    uncurryScenarioObj F u q = F u q.1 q.2 := rfl

section Preorder

variable [Preorder α]

/-- `uStar` is scenario Pareto efficient (for minimization) on `S` for `F : U → Ω → ι → α`. -/
@[expose] def IsScenarioEfficient (S : Set U) (F : U → Ω → ι → α) (uStar : U) : Prop :=
  IsEfficient S (uncurryScenarioObj F) uStar

theorem isScenarioEfficient_def (S : Set U) (F : U → Ω → ι → α) (uStar : U) :
    IsScenarioEfficient S F uStar = IsEfficient S (uncurryScenarioObj F) uStar := rfl

@[simp, grind =] theorem isScenarioEfficient_iff {S : Set U} {F : U → Ω → ι → α} {uStar : U} :
    IsScenarioEfficient S F uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, ¬ uncurryScenarioObj F u < uncurryScenarioObj F uStar := by
  rw [isScenarioEfficient_def, isEfficient_iff]

/-- Componentwise scenario-criterion characterization of `IsScenarioEfficient`. -/
theorem isScenarioEfficient_iff_forall {S : Set U} {F : U → Ω → ι → α} {uStar : U} :
    IsScenarioEfficient S F uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S,
        (∀ ω i, F u ω i ≤ F uStar ω i) → ∀ ω i, ¬ F u ω i < F uStar ω i := by
  rw [isScenarioEfficient_def, isEfficient_iff_forall_lt]
  simp only [Prod.forall, uncurryScenarioObj_apply]

/-- `uStar` is scenario maximization Pareto efficient on `S` for `F : U → Ω → ι → α`. -/
@[expose] def IsScenarioMaxEfficient (S : Set U) (F : U → Ω → ι → α) (uStar : U) : Prop :=
  IsMaxEfficient S (uncurryScenarioObj F) uStar

theorem isScenarioMaxEfficient_def (S : Set U) (F : U → Ω → ι → α) (uStar : U) :
    IsScenarioMaxEfficient S F uStar = IsMaxEfficient S (uncurryScenarioObj F) uStar := rfl

@[simp, grind =] theorem isScenarioMaxEfficient_iff {S : Set U} {F : U → Ω → ι → α} {uStar : U} :
    IsScenarioMaxEfficient S F uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, ¬ uncurryScenarioObj F uStar < uncurryScenarioObj F u := by
  rw [isScenarioMaxEfficient_def, isMaxEfficient_iff]

/-- Componentwise scenario-criterion characterization of `IsScenarioMaxEfficient`. -/
theorem isScenarioMaxEfficient_iff_forall {S : Set U} {F : U → Ω → ι → α} {uStar : U} :
    IsScenarioMaxEfficient S F uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S,
        (∀ ω i, F uStar ω i ≤ F u ω i) → ∀ ω i, ¬ F uStar ω i < F u ω i := by
  simp only [isScenarioMaxEfficient_iff, Pi.lt_def, Pi.le_def, Prod.forall, Prod.exists,
    not_and, not_exists, uncurryScenarioObj_apply]

end Preorder

/-- Feasible minimizers of `maxRgpObj w g ε (uncurryScenarioObj F)` with `∀ q, 0 < w q` and
`0 < ε` are scenario maximization Pareto efficient on `S` for `F`. -/
theorem isScenarioMaxEfficient_of_isMinOn_maxRgpObj [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [Nonempty ι] {S : Set U} {w g : Ω × ι → ℝ} {ε : ℝ}
    {F : U → Ω → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ q, 0 < w q) (hε : 0 < ε)
    (hmin : IsMinOn (maxRgpObj w g ε (uncurryScenarioObj F)) S uStar) :
    IsScenarioMaxEfficient S F uStar :=
  isMaxEfficient_of_isMinOn_maxRgpObj huStar hw hε hmin

end ScenarioEfficiency

section ScenarioAttainment

variable {Ω ι α : Type*}

section LE

variable [LE α]

/-- Scenarios `ω : Ω` in which target `z : ι → α` is attained (`z ≤ y ω`) by some `y ∈ C`. -/
@[expose] def scenarioAttainmentSet (C : Set (Ω → ι → α)) (z : ι → α) : Set Ω :=
  {ω | ∃ y ∈ C, z ≤ y ω}

theorem scenarioAttainmentSet_def (C : Set (Ω → ι → α)) (z : ι → α) :
    scenarioAttainmentSet C z = {ω | ∃ y ∈ C, z ≤ y ω} := rfl

@[simp, grind =] theorem mem_scenarioAttainmentSet_iff {C : Set (Ω → ι → α)} {z : ι → α}
    {ω : Ω} : ω ∈ scenarioAttainmentSet C z ↔ ∃ y ∈ C, z ≤ y ω := Iff.rfl

/-- Monotonicity of `scenarioAttainmentSet` in the candidate set `C`. -/
theorem scenarioAttainmentSet_mono {C₁ C₂ : Set (Ω → ι → α)} (hC : C₁ ⊆ C₂) (z : ι → α) :
    scenarioAttainmentSet C₁ z ⊆ scenarioAttainmentSet C₂ z :=
  fun _ ⟨y, hy, hzy⟩ ↦ ⟨y, hC hy, hzy⟩

/-- Best-case attainment region: targets attained in at least one scenario `ω : Ω`. -/
@[expose] def bestAttainmentRegion (C : Set (Ω → ι → α)) : Set (ι → α) :=
  {z | ∃ ω : Ω, ω ∈ scenarioAttainmentSet C z}

theorem bestAttainmentRegion_def (C : Set (Ω → ι → α)) :
    bestAttainmentRegion C = {z | ∃ ω : Ω, ω ∈ scenarioAttainmentSet C z} := rfl

@[simp, grind =] theorem mem_bestAttainmentRegion_iff {C : Set (Ω → ι → α)} {z : ι → α} :
    z ∈ bestAttainmentRegion C ↔ ∃ ω : Ω, ω ∈ scenarioAttainmentSet C z := Iff.rfl

/-- Monotonicity of `bestAttainmentRegion` in the candidate set `C`. -/
theorem bestAttainmentRegion_mono {C₁ C₂ : Set (Ω → ι → α)} (hC : C₁ ⊆ C₂) :
    bestAttainmentRegion C₁ ⊆ bestAttainmentRegion C₂ :=
  fun z ⟨ω, hω⟩ ↦ ⟨ω, scenarioAttainmentSet_mono hC z hω⟩

/-- Worst-case attainment region: targets attained in every scenario `ω : Ω`. -/
@[expose] def worstAttainmentRegion (C : Set (Ω → ι → α)) : Set (ι → α) :=
  {z | ∀ ω : Ω, ω ∈ scenarioAttainmentSet C z}

theorem worstAttainmentRegion_def (C : Set (Ω → ι → α)) :
    worstAttainmentRegion C = {z | ∀ ω : Ω, ω ∈ scenarioAttainmentSet C z} := rfl

@[simp, grind =] theorem mem_worstAttainmentRegion_iff {C : Set (Ω → ι → α)} {z : ι → α} :
    z ∈ worstAttainmentRegion C ↔ ∀ ω : Ω, ω ∈ scenarioAttainmentSet C z := Iff.rfl

/-- Monotonicity of `worstAttainmentRegion` in the candidate set `C`. -/
theorem worstAttainmentRegion_mono {C₁ C₂ : Set (Ω → ι → α)} (hC : C₁ ⊆ C₂) :
    worstAttainmentRegion C₁ ⊆ worstAttainmentRegion C₂ :=
  fun z hz ω ↦ scenarioAttainmentSet_mono hC z (hz ω)

/-- On `[Nonempty Ω]`, `worstAttainmentRegion C ⊆ bestAttainmentRegion C`. -/
theorem worstAttainmentRegion_subset_bestAttainmentRegion [Nonempty Ω] (C : Set (Ω → ι → α)) :
    worstAttainmentRegion C ⊆ bestAttainmentRegion C :=
  fun _ hz ↦ ⟨Classical.arbitrary Ω, hz (Classical.arbitrary Ω)⟩

/-- Single-candidate floor characterization: `z ∈ worstAttainmentRegion {y}` iff `∀ ω, z ≤ y ω`. -/
theorem mem_worstAttainmentRegion_singleton_iff {y : Ω → ι → α} {z : ι → α} :
    z ∈ worstAttainmentRegion ({y} : Set (Ω → ι → α)) ↔ ∀ ω, z ≤ y ω := by
  simp only [mem_worstAttainmentRegion_iff, mem_scenarioAttainmentSet_iff, Set.mem_singleton_iff,
    exists_eq_left]

section Count

variable [Fintype Ω]

/-- Number of scenarios `ω : Ω` in which target vector `z : ι → α` is attained by `C`. -/
@[expose] noncomputable def scenarioAttainmentCount (C : Set (Ω → ι → α)) (z : ι → α) : ℕ := by
  classical exact (Finset.univ.filter fun ω : Ω ↦ ω ∈ scenarioAttainmentSet C z).card

theorem scenarioAttainmentCount_def (C : Set (Ω → ι → α)) (z : ι → α) :
    scenarioAttainmentCount C z =
      @Finset.card Ω (@Finset.filter Ω (fun ω ↦ ω ∈ scenarioAttainmentSet C z)
        (Classical.decPred _) Finset.univ) := rfl

/-- Cardinality upper bound: `scenarioAttainmentCount C z ≤ Fintype.card Ω`. -/
theorem scenarioAttainmentCount_le_card (C : Set (Ω → ι → α)) (z : ι → α) :
    scenarioAttainmentCount C z ≤ Fintype.card Ω := by classical exact Finset.card_le_univ _

/-- Monotonicity of `scenarioAttainmentCount` in the candidate set `C`. -/
theorem scenarioAttainmentCount_mono {C₁ C₂ : Set (Ω → ι → α)} (hC : C₁ ⊆ C₂) (z : ι → α) :
    scenarioAttainmentCount C₁ z ≤ scenarioAttainmentCount C₂ z := by
  classical
  refine Finset.card_le_card fun ω hω ↦ ?_
  rw [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, scenarioAttainmentSet_mono hC z hω.2⟩

/-- `z ∈ bestAttainmentRegion C` iff `1 ≤ scenarioAttainmentCount C z`. -/
theorem mem_bestAttainmentRegion_iff_one_le_count {C : Set (Ω → ι → α)} {z : ι → α} :
    z ∈ bestAttainmentRegion C ↔ 1 ≤ scenarioAttainmentCount C z := by
  classical
  rw [mem_bestAttainmentRegion_iff, scenarioAttainmentCount_def, Nat.one_le_iff_ne_zero, ne_eq,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_forall, not_not]

/-- `z ∈ worstAttainmentRegion C` iff `scenarioAttainmentCount C z = Fintype.card Ω`. -/
theorem mem_worstAttainmentRegion_iff_count_eq_card {C : Set (Ω → ι → α)} {z : ι → α} :
    z ∈ worstAttainmentRegion C ↔ scenarioAttainmentCount C z = Fintype.card Ω := by
  classical
  rw [mem_worstAttainmentRegion_iff, scenarioAttainmentCount_def, ← Finset.card_univ (α := Ω),
    Finset.card_filter_eq_iff]
  simp only [Finset.mem_univ, true_implies]

end Count

end LE

section Preorder

variable [Preorder α]

/-- Antitonicity of `scenarioAttainmentSet` in the target vector `z`. -/
theorem scenarioAttainmentSet_anti (C : Set (Ω → ι → α)) {z₁ z₂ : ι → α} (hz : z₁ ≤ z₂) :
    scenarioAttainmentSet C z₂ ⊆ scenarioAttainmentSet C z₁ :=
  fun _ ⟨y, hy, hzy⟩ ↦ ⟨y, hy, hz.trans hzy⟩

/-- Antitonicity (downward closure) of `bestAttainmentRegion` in the target vector `z`. -/
theorem mem_bestAttainmentRegion_of_le {C : Set (Ω → ι → α)} {z₁ z₂ : ι → α} (hz : z₁ ≤ z₂)
    (h : z₂ ∈ bestAttainmentRegion C) : z₁ ∈ bestAttainmentRegion C :=
  let ⟨ω, hω⟩ := h; ⟨ω, scenarioAttainmentSet_anti C hz hω⟩

/-- Antitonicity (downward closure) of `worstAttainmentRegion` in the target vector `z`. -/
theorem mem_worstAttainmentRegion_of_le {C : Set (Ω → ι → α)} {z₁ z₂ : ι → α} (hz : z₁ ≤ z₂)
    (h : z₂ ∈ worstAttainmentRegion C) : z₁ ∈ worstAttainmentRegion C :=
  fun ω ↦ scenarioAttainmentSet_anti C hz (h ω)

/-- Antitonicity of `scenarioAttainmentCount` in the target vector `z`. -/
theorem scenarioAttainmentCount_anti [Fintype Ω] (C : Set (Ω → ι → α)) {z₁ z₂ : ι → α}
    (hz : z₁ ≤ z₂) : scenarioAttainmentCount C z₂ ≤ scenarioAttainmentCount C z₁ := by
  classical
  refine Finset.card_le_card fun ω hω ↦ ?_
  rw [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, scenarioAttainmentSet_anti C hz hω.2⟩

end Preorder

section SemilatticeInf

variable [Fintype Ω] [Nonempty Ω] [SemilatticeInf α]

/-- Single-candidate worst-case attainment floor via coordinatewise scenario infima. -/
theorem mem_worstAttainmentRegion_singleton_iff_le_inf' {y : Ω → ι → α} {z : ι → α} :
    z ∈ worstAttainmentRegion ({y} : Set (Ω → ι → α)) ↔
      ∀ i, z i ≤ Finset.univ.inf' Finset.univ_nonempty (fun ω ↦ y ω i) := by
  rw [mem_worstAttainmentRegion_singleton_iff]
  simp only [Pi.le_def, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
  exact forall_comm

end SemilatticeInf

end ScenarioAttainment

/-! ### Concrete scenario attainment and efficiency separation witnesses -/

section ScenarioWitnesses

/-- Concrete two-scenario bi-objective candidate set `{![![4, 1], ![1, 4]], ![![2, 2], ![2, 2]]}`
on `Fin 2 → Fin 2 → ℝ`. -/
@[expose] def twoScenarioSampleCandidates : Set (Fin 2 → Fin 2 → ℝ) :=
  {![ ![4, 1], ![1, 4] ], ![ ![2, 2], ![2, 2] ]}

@[simp, grind =] theorem mem_twoScenarioSampleCandidates_iff {y : Fin 2 → Fin 2 → ℝ} :
    y ∈ twoScenarioSampleCandidates ↔
      y = ![ ![4, 1], ![1, 4] ] ∨ y = ![ ![2, 2], ![2, 2] ] := by
  simp only [twoScenarioSampleCandidates, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- On `twoScenarioSampleCandidates`, `![2, 2]` lies in `worstAttainmentRegion` (`count = 2`),
`![4, 1]` lies in `bestAttainmentRegion` yet outside `worstAttainmentRegion` (`count = 1`), and
`![5, 1]` fails `bestAttainmentRegion` (`count = 0`). -/
theorem attainment_regime_witnesses_twoScenarioSample :
    (![(2 : ℝ), 2] ∈ worstAttainmentRegion twoScenarioSampleCandidates ∧
      scenarioAttainmentCount twoScenarioSampleCandidates ![(2 : ℝ), 2] = 2) ∧
    (![(4 : ℝ), 1] ∈ bestAttainmentRegion twoScenarioSampleCandidates ∧
      ![(4 : ℝ), 1] ∉ worstAttainmentRegion twoScenarioSampleCandidates ∧
      scenarioAttainmentCount twoScenarioSampleCandidates ![(4 : ℝ), 1] = 1) ∧
    (![(5 : ℝ), 1] ∉ bestAttainmentRegion twoScenarioSampleCandidates ∧
      scenarioAttainmentCount twoScenarioSampleCandidates ![(5 : ℝ), 1] = 0) := by
  have hw2 : ![(2 : ℝ), 2] ∈ worstAttainmentRegion twoScenarioSampleCandidates := fun ω ↦
    ⟨![ ![2, 2], ![2, 2] ], by simp, fun i ↦ by fin_cases ω <;> fin_cases i <;> norm_num⟩
  have h0 : (0 : Fin 2) ∈ scenarioAttainmentSet twoScenarioSampleCandidates ![(4 : ℝ), 1] :=
    ⟨![ ![4, 1], ![1, 4] ], by simp, fun i ↦ by fin_cases i <;> norm_num⟩
  have h1 : (1 : Fin 2) ∉ scenarioAttainmentSet twoScenarioSampleCandidates ![(4 : ℝ), 1] := by
    rintro ⟨y, hy, hle⟩
    rcases mem_twoScenarioSampleCandidates_iff.mp hy with rfl | rfl <;>
    · have h10 := hle 0; norm_num at h10
  have hset : scenarioAttainmentSet twoScenarioSampleCandidates ![(4 : ℝ), 1] = {0} := by
    ext ω; fin_cases ω <;> simp [h0, h1]
  have hcount : scenarioAttainmentCount twoScenarioSampleCandidates ![(4 : ℝ), 1] = 1 := by
    classical
    change (Finset.univ.filter fun ω : Fin 2 ↦
      ω ∈ scenarioAttainmentSet twoScenarioSampleCandidates ![(4 : ℝ), 1]).card = 1
    simp only [hset, Set.mem_singleton_iff]; rw [Finset.filter_eq' Finset.univ 0]; simp
  have hnot : ![(5 : ℝ), 1] ∉ bestAttainmentRegion twoScenarioSampleCandidates := by
    rintro ⟨ω, y, hy, hle⟩
    rcases mem_twoScenarioSampleCandidates_iff.mp hy with rfl | rfl <;>
    · fin_cases ω <;> have h0' := hle 0 <;> norm_num at h0'
  exact ⟨⟨hw2, (mem_worstAttainmentRegion_iff_count_eq_card.mp hw2).trans (Fintype.card_fin 2)⟩,
    ⟨⟨0, h0⟩, fun hw ↦ h1 (hw 1), hcount⟩,
    ⟨hnot, Nat.eq_zero_of_not_pos fun hp ↦ hnot (mem_bestAttainmentRegion_iff_one_le_count.mpr hp)⟩⟩

/-- Single-candidate floor benchmark: for `y := ![![4, 1], ![1, 4]]`, `![1, 1]` lies in
`worstAttainmentRegion {y}` while `![2, 1]` does not. -/
theorem singleton_worstAttainmentRegion_floor_witness :
    let y : Fin 2 → Fin 2 → ℝ := ![ ![4, 1], ![1, 4] ]
    ![(1 : ℝ), 1] ∈ worstAttainmentRegion {y} ∧ ![(2 : ℝ), 1] ∉ worstAttainmentRegion {y} := by
  intro y
  refine ⟨mem_worstAttainmentRegion_singleton_iff_le_inf'.mpr fun i ↦ ?_, fun h ↦ ?_⟩
  · rw [Finset.le_inf'_iff]; intro ω _; fin_cases ω <;> fin_cases i <;> norm_num [y]
  · have h1 := mem_worstAttainmentRegion_singleton_iff.mp h 1 0; norm_num [y] at h1

/-- Witness for `IsScenarioMaxEfficient` via `isScenarioMaxEfficient_of_isMinOn_maxRgpObj`:
on `Set.Icc (0 : ℝ) 1` with `F t = ![![t, 1], ![1, 1 - t]]`, `w = 1`, `g = 1`, `ε = 1`, `t = 1 / 2`
minimizes `maxRgpObj` and is scenario maximization Pareto efficient. -/
theorem isScenarioMaxEfficient_rgp_witness :
    let S : Set ℝ := Set.Icc (0 : ℝ) 1
    let F : ℝ → Fin 2 → Fin 2 → ℝ := fun t ↦ ![ ![t, 1], ![1, 1 - t] ]
    let w : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let g : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    IsMinOn (maxRgpObj w g 1 (uncurryScenarioObj F)) S (1 / 2) ∧
      IsScenarioMaxEfficient S F (1 / 2) := by
  intro S F w g
  have hmin : IsMinOn (maxRgpObj w g 1 (uncurryScenarioObj F)) S (1 / 2) := by
    refine isMinOn_iff.mpr fun t _ ↦ ?_
    have hach0 : maxAchievementObj w g (uncurryScenarioObj F) (1 / 2) = 1 / 2 :=
      le_antisymm (maxAchievementObj_le_iff.mpr fun ⟨ω, i⟩ ↦ by
          fin_cases ω <;> fin_cases i <;> norm_num [w, g, F])
        ((by norm_num [w, g, F] : (1 / 2 : ℝ) = _).trans_le
          (le_maxAchievementObj w g (uncurryScenarioObj F) (1 / 2) (0, 0)))
    have hsum : ∀ s, ∑ q : Fin 2 × Fin 2, w q * (g q - uncurryScenarioObj F s q) = 1 := fun s ↦ by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, uncurryScenarioObj_apply, w, g, F,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hach_ge : 1 / 2 ≤ maxAchievementObj w g (uncurryScenarioObj F) t := by
      rcases le_total t (1 / 2) with ht_le | ht_ge
      · exact ((by linarith : (1 / 2 : ℝ) ≤ 1 - t).trans_eq (by
          simp only [uncurryScenarioObj_apply, w, g, F, Matrix.cons_val_zero]; ring)).trans
            (le_maxAchievementObj _ _ _ _ (0, 0))
      · exact (ht_ge.trans_eq (by
          simp only [uncurryScenarioObj_apply, w, g, F, Matrix.cons_val_zero,
            Matrix.cons_val_one]; ring)).trans (le_maxAchievementObj _ _ _ _ (1, 1))
    rw [maxRgpObj_apply, maxRgpObj_apply, hach0, hsum, hsum]; linarith
  exact ⟨hmin, isScenarioMaxEfficient_of_isMinOn_maxRgpObj ⟨by norm_num, by norm_num⟩
    (fun _ ↦ zero_lt_one) zero_lt_one hmin⟩

/-- Strict separation witness on `{v : Fin 2 → ℝ | v 0 ≤ 1 ∧ v 1 ≤ 1}`: `(1, 0)` is weakly
maximization efficient yet not maximization Pareto efficient. -/
theorem exists_isWeaklyMaxEfficient_not_isMaxEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      IsWeaklyMaxEfficient S J uStar ∧ ¬ IsMaxEfficient S J uStar :=
  ⟨{v : Fin 2 → ℝ | v 0 ≤ 1 ∧ v 1 ≤ 1}, id, ![1, 0],
    isWeaklyMaxEfficient_of_isMaxOn_coord (i₀ := (0 : Fin 2)) ⟨by norm_num, by norm_num⟩
      fun _ hv ↦ hv.1,
    fun hmax ↦ hmax.2 ![1, 1] ⟨by norm_num, by norm_num⟩
      (Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, 1, by norm_num⟩)⟩

/-- Strict separation witness on `{v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}`: `(1, 0)` is
maximization Pareto efficient yet fails maximization Geoffrion proper efficiency. -/
theorem exists_isMaxEfficient_not_isMaxGeoffrionProperlyEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      IsMaxEfficient S J uStar ∧ ¬ IsMaxGeoffrionProperlyEfficient S J uStar := by
  let D : Set (Fin 2 → ℝ) := {v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}
  refine ⟨D, id, ![1, 0], isMaxEfficient_iff_eq_of_le.mpr ⟨by norm_num [D], fun v hv hle ↦ by
    have h0 : 1 ≤ v 0 := hle 0; have hsq : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := hv
    have hv0 : v 0 = 1 := by nlinarith
    have hv1 : v 1 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [hv0, hv1]⟩, fun hG ↦ ?_⟩
  rw [isMaxGeoffrionProperlyEfficient_iff_neg] at hG
  obtain ⟨_, M, hM, hbound⟩ := isGeoffrionProperlyEfficient_iff.mp hG
  refine not_isGeoffrionProperlyEfficient_unitDisk_negOne_zero
    (isGeoffrionProperlyEfficient_iff.mpr ⟨isEfficient_unitDisk_negOne_zero, M, hM, ?_⟩)
  intro v hv i hi
  have hnegv : -v ∈ D := by
    change (-v 0) ^ 2 + (-v 1) ^ 2 ≤ 1
    have hv' : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := hv
    linarith [show (-v 0) ^ 2 + (-v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 by ring]
  have hid : ∀ x : Fin 2 → ℝ, (-id : (Fin 2 → ℝ) → Fin 2 → ℝ) x = -x := fun _ ↦ rfl
  have hneg10 : -(![1, 0] : Fin 2 → ℝ) = ![-1, 0] := by ext k; fin_cases k <;> simp
  obtain ⟨j, hj, hratio⟩ := hbound (-v) hnegv i (by rw [hid, hid, neg_neg, hneg10]; exact hi)
  rw [hid, hid, neg_neg, hneg10] at hj hratio; exact ⟨j, hj, hratio⟩

end ScenarioWitnesses

end Multiobjective
