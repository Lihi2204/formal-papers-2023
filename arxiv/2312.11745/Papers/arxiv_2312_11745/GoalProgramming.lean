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

public import PaperLib.Optimization.Multiobjective.ReferencePoint.Basic
public import Papers.arxiv_2312_11745.Prerequisites.Optimization.Multiobjective.ReferencePoint.MaxScenario
public import Papers.arxiv_2312_11745.MultiStageFramework

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Reference-Point Goal Programming for Multi-Stage Multi-Scenario Optimization

Formalization of Sections 2.2 and 3.2.2 of Babooshka Shavazipour and Theodor J. Stewart,
*A novel multi-stage multi-scenario multi-objective optimisation framework for adaptive robust
decision-making under deep uncertainty* (`arXiv:2312.11745`,
`main.tex`), verified in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_11745.singleScenarioRgpObj`, `Papers.arxiv_2312_11745.multiScenarioRgpObj`,
  `Papers.arxiv_2312_11745.sum_prod_multiScenario_dev`,
  `Papers.arxiv_2312_11745.isEfficient_and_properlyEfficient_of_singleScenarioRgpObj`,
  `Papers.arxiv_2312_11745.isMultiScenarioParetoOptimal_of_multiScenarioRgpObj`,
  `Papers.arxiv_2312_11745.isMultiScenarioParetoOptimal_and_properlyEfficient_of_isMinOn`.
- `Papers.arxiv_2312_11745.IsGoalDeviation`, `Papers.arxiv_2312_11745.delta_eq_sub`,
  `Papers.arxiv_2312_11745.IsMultiStageRgpFeasible`,
  `Papers.arxiv_2312_11745.multiStageRgpMinMaxObj`,
  `Papers.arxiv_2312_11745.sum_metaObjective_eq_sum_scenarioPath`,
  `Papers.arxiv_2312_11745.sum_scenarioPath_succ_last`,
  `Papers.arxiv_2312_11745.sum_metaObjective_threeStage`,
  `Papers.arxiv_2312_11745.IsMultiStageRgpFeasible.multiStageRgpMinMaxObj_eq`,
  `Papers.arxiv_2312_11745.isMultiStageRgpFeasible_and_isMinOn_iff`.
- `Papers.arxiv_2312_11745.IsMultiStageLinearRgpFeasible`,
  `Papers.arxiv_2312_11745.multiStageLinearRgpObj`,
  `Papers.arxiv_2312_11745.convex_multiStageLinearRgpFeasibleSet`,
  `Papers.arxiv_2312_11745.isMultiStageLinearRgpFeasible_and_isMinOn_iff`,
  `Papers.arxiv_2312_11745.isMultiStageLinearRgpFeasible_and_isMinOn_iff_minMax`.
- `Papers.arxiv_2312_11745.isLinearParetoOptimal_of_isMinOn_multiStageLinearRgp`,
  `Papers.arxiv_2312_11745.isGeoffrionProperlyEfficient_of_multiStageLinearRgp`,
  `Papers.arxiv_2312_11745.isBensonProperlyEfficient_of_multiStageLinearRgp`,
  `Papers.arxiv_2312_11745.isWeaklyEfficient_of_isMinOn_multiStageLinearRgp`,
  `Papers.arxiv_2312_11745.isWeaklyEfficient_of_multiStageLinearRgp_pos_weights`,
  `Papers.arxiv_2312_11745.LinearMultiStageProgram.negCost`,
  `Papers.arxiv_2312_11745.isGoalDeviation_negCost_neg_iff`,
  `Papers.arxiv_2312_11745.isMaxEfficient_of_multiStageLinearRgp_negCost`,
  `Papers.arxiv_2312_11745.isMaxGeoffrionProperlyEfficient_of_linearRgp_negCost`.
- `Papers.arxiv_2312_11745.threeStageBranchTwo`,
  `Papers.arxiv_2312_11745.threeStageConflictProgram`,
  `Papers.arxiv_2312_11745.threeStageAspirationGoal`,
  `Papers.arxiv_2312_11745.threeStageOptPolicy`,
  `Papers.arxiv_2312_11745.threeStageConflictProgram_objectives_conflict`,
  `Papers.arxiv_2312_11745.threeStageOptPolicy_isMinOn_multiStageLinearRgpObj`,
  `Papers.arxiv_2312_11745.exists_threeStage_linearRgp_paretoOptimal_witness`,
  `Papers.arxiv_2312_11745.exists_multiStageLinearRgp_zero_weight_not_isLinearParetoOptimal`.

## Source correspondence

- Section 2.2: `singleScenarioRgpObj`,
  `singleScenarioRgpObj_apply`, `isEfficient_of_isMinOn_singleScenarioRgpObj`,
  `isGeoffrionProperlyEfficient_of_singleScenarioRgpObj`,
  `isEfficient_and_properlyEfficient_of_singleScenarioRgpObj`, `multiScenarioRgpObj`,
  `sum_prod_multiScenario_dev`, `multiScenarioRgpObj_apply`,
  `isMultiScenarioParetoOptimal_of_multiScenarioRgpObj`,
  `isGeoffrionProperlyEfficient_of_multiScenarioRgpObj`,
  `isMultiScenarioParetoOptimal_and_properlyEfficient_of_isMinOn`.
- Section 3.2.1 (`main.tex` line 321, maximization-to-minimization duality):
  `LinearMultiStageProgram.negCost`, `isGoalDeviation_negCost_neg_iff`,
  `isGoalDeviation_negCost_neg_iff_sub`, `isMultiStageLinearRgpFeasible_negCost_neg_iff`,
  `isMaxEfficient_of_multiStageLinearRgp_negCost`,
  `isMaxGeoffrionProperlyEfficient_of_linearRgp_negCost`.
- Section 3.2.2 (`\label{solve_mop}`, `main.tex` lines 379–473):
  `IsGoalDeviation`, `delta_eq_sub`, `IsMultiStageRgpFeasible`, `multiStageRgpMinMaxObj`,
  `IsMultiStageRgpFeasible.multiStageRgpMinMaxObj_eq`, `isMultiStageRgpFeasible_and_isMinOn_iff`,
  `IsMultiStageLinearRgpFeasible`, `multiStageLinearRgpObj`,
  `convex_multiStageLinearRgpFeasibleSet`, `isMultiStageLinearRgpFeasible_and_isMinOn_iff`,
  `isMultiStageLinearRgpFeasible_and_isMinOn_iff_minMax`,
  `isLinearParetoOptimal_of_isMinOn_multiStageLinearRgp`,
  `isGeoffrionProperlyEfficient_of_multiStageLinearRgp`,
  `isWeaklyEfficient_of_isMinOn_multiStageLinearRgp`,
  `exists_multiStageLinearRgp_zero_weight_not_isLinearParetoOptimal`.

## Formalization Notes

- Section 3.2.2 (`main.tex` lines 416, 422, 431, 455, 460, 468): row bounds `r = 1 + ... + R_t`
  are formalized over `r : Fin (R t)`, and `\delta_{ik(1)..k(t)}` is indexed over full scenario
  paths `MetaObjective m p` matching the objective and goal equations (`main.tex` lines 387–450).
- Section 3.2.2 (`main.tex` line 436): the prose permits `\omega \geq 0`, whereas Section 2.2
  (`main.tex` lines 194, 208) requires `\omega > 0` for strict Pareto efficiency; both regimes are
  formalized (`\omega \geq 0` with a positive coordinate yields weak efficiency, and
  `exists_multiStageLinearRgp_zero_weight_not_isLinearParetoOptimal` witnesses failure of strict
  Pareto efficiency when one coordinate vanishes, while `\omega > 0` and `\varepsilon > 0` yield
  strict Pareto, Geoffrion, and Benson proper efficiency).
-/

@[expose] public section

namespace Papers.arxiv_2312_11745

open Multiobjective
open PaperLib.Multiobjective (IsMaxEfficient isMaxEfficient_iff_isEfficient_neg)

/-! ### Single-scenario and multi-scenario reference-point goal programming -/

section SingleScenarioRgp
variable {m n : ℕ} [NeZero m] {X : Set (Fin n → ℝ)} {f : Fin m → (Fin n → ℝ) → ℝ}
  {ω g : Fin m → ℝ} {ε : ℝ} {xStar : Fin n → ℝ}

/-- Single-scenario RGP objective `max_i { ω_i (f_i(x) - g_i) } + ε ∑_i ω_i (f_i(x) - g_i)`. -/
noncomputable def singleScenarioRgpObj (f : Fin m → (Fin n → ℝ) → ℝ)
    (ω g : Fin m → ℝ) (ε : ℝ) (x : Fin n → ℝ) : ℝ := rgpObj ω g ε (fun y i ↦ f i y) x
theorem singleScenarioRgpObj_def (f : Fin m → (Fin n → ℝ) → ℝ)
    (ω g : Fin m → ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    singleScenarioRgpObj f ω g ε x = rgpObj ω g ε (fun y i ↦ f i y) x := rfl
/-- Expanded formula for `singleScenarioRgpObj` in terms of `Finset.sup'` and `∑`. -/
@[simp, grind =] theorem singleScenarioRgpObj_apply (f : Fin m → (Fin n → ℝ) → ℝ)
    (ω g : Fin m → ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    singleScenarioRgpObj f ω g ε x =
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ω i * (f i x - g i)) +
        ε * ∑ i : Fin m, ω i * (f i x - g i) := by
  rw [singleScenarioRgpObj_def, rgpObj_apply, achievementObj_apply]

/-- Minimizers of `singleScenarioRgpObj` with `∀ i, 0 < ω i` and `0 < ε` are Pareto efficient. -/
theorem isEfficient_of_isMinOn_singleScenarioRgpObj (hxStar : xStar ∈ X) (hω : ∀ i, 0 < ω i)
    (hε : 0 < ε) (hmin : IsMinOn (singleScenarioRgpObj f ω g ε) X xStar) :
    IsEfficient X (fun x i ↦ f i x) xStar := isEfficient_of_isMinOn_rgpObj hxStar hω hε hmin

/-- **Ogryczak (1994) proper efficiency guarantee**: minimizers of `singleScenarioRgpObj` with
`∀ i, 0 < ω i` and `0 < ε` are Geoffrion properly efficient on `X` for arbitrary goals `g`. -/
theorem isGeoffrionProperlyEfficient_of_singleScenarioRgpObj (hxStar : xStar ∈ X)
    (hω : ∀ i, 0 < ω i) (hε : 0 < ε) (hmin : IsMinOn (singleScenarioRgpObj f ω g ε) X xStar) :
    IsGeoffrionProperlyEfficient X (fun x i ↦ f i x) xStar :=
  isGeoffrionProperlyEfficient_of_isMinOn_rgpObj hxStar hω hε hmin

/-- Minimizers of `singleScenarioRgpObj` with `∀ i, 0 < ω i` and `0 < ε` are Benson properly
efficient on `X`. -/
theorem isBensonProperlyEfficient_of_singleScenarioRgpObj (hxStar : xStar ∈ X)
    (hω : ∀ i, 0 < ω i) (hε : 0 < ε) (hmin : IsMinOn (singleScenarioRgpObj f ω g ε) X xStar) :
    IsBensonProperlyEfficient X (fun x i ↦ f i x) xStar :=
  isBensonProperlyEfficient_of_isMinOn_rgpObj hxStar hω hε hmin

/-- Bundled Ogryczak (1994) Pareto-efficiency and Geoffrion proper-efficiency guarantee for
`singleScenarioRgpObj` under `∀ i, 0 < ω i` and `0 < ε`. -/
theorem isEfficient_and_properlyEfficient_of_singleScenarioRgpObj (hxStar : xStar ∈ X)
    (hω : ∀ i, 0 < ω i) (hε : 0 < ε) (hmin : IsMinOn (singleScenarioRgpObj f ω g ε) X xStar) :
    IsEfficient X (fun x i ↦ f i x) xStar ∧
      IsGeoffrionProperlyEfficient X (fun x i ↦ f i x) xStar :=
  ⟨isEfficient_of_isMinOn_singleScenarioRgpObj hxStar hω hε hmin,
    isGeoffrionProperlyEfficient_of_singleScenarioRgpObj hxStar hω hε hmin⟩
end SingleScenarioRgp

section MultiScenarioRgp
section SumAndEquiv
variable {m s n : ℕ}

/-- Double-sum factorization of weighted goal deviations over `Fin m × Fin s`. -/
theorem sum_prod_multiScenario_dev (f : Fin m → Fin s → (Fin n → ℝ) → ℝ)
    (ω g : Fin m → Fin s → ℝ) (x : Fin n → ℝ) :
    (∑ q : Fin m × Fin s, ω q.1 q.2 * (f q.1 q.2 x - g q.1 q.2)) =
      ∑ i : Fin m, ∑ p : Fin s, ω i p * (f i p x - g i p) :=
  Fintype.sum_prod_type' fun i p ↦ ω i p * (f i p x - g i p)

/-- Equivalence between `IsMultiScenarioParetoOptimal X f xStar` and `IsEfficient X
(multiScenarioObj f) xStar`. -/
theorem isMultiScenarioParetoOptimal_iff_isEfficient_multiScenarioObj {X : Set (Fin n → ℝ)}
    {f : Fin m → Fin s → (Fin n → ℝ) → ℝ} {xStar : Fin n → ℝ} :
    IsMultiScenarioParetoOptimal X f xStar ↔ IsEfficient X (multiScenarioObj f) xStar := by
  rw [isMultiScenarioParetoOptimal_iff, isEfficient_iff]
  exact and_congr_right fun _ ↦ by
    simp only [Pi.lt_def, Pi.le_def, Prod.forall, Prod.exists, not_exists, not_and,
      multiScenarioObj_apply]
end SumAndEquiv

section NonemptyMultiScenario
variable {m s n : ℕ} [NeZero m] [NeZero s] {X : Set (Fin n → ℝ)}
  {f : Fin m → Fin s → (Fin n → ℝ) → ℝ} {ω g : Fin m → Fin s → ℝ} {ε : ℝ} {xStar : Fin n → ℝ}

/-- Multi-scenario RGP scalarization objective
`max_{i, p} { ω_{ip} (f_{ip}(x) - g_{ip}) } + ε ∑_{i=1}^m ∑_{p=1}^s ω_{ip} (f_{ip}(x) - g_{ip})`. -/
noncomputable def multiScenarioRgpObj (f : Fin m → Fin s → (Fin n → ℝ) → ℝ)
    (ω g : Fin m → Fin s → ℝ) (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  rgpObj (Function.uncurry ω) (Function.uncurry g) ε (multiScenarioObj f) x
theorem multiScenarioRgpObj_def (f : Fin m → Fin s → (Fin n → ℝ) → ℝ)
    (ω g : Fin m → Fin s → ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    multiScenarioRgpObj f ω g ε x =
      rgpObj (Function.uncurry ω) (Function.uncurry g) ε (multiScenarioObj f) x := rfl
/-- Expanded formula for `multiScenarioRgpObj` in terms of `Finset.sup'` and `∑ i, ∑ p`. -/
@[simp, grind =] theorem multiScenarioRgpObj_apply (f : Fin m → Fin s → (Fin n → ℝ) → ℝ)
    (ω g : Fin m → Fin s → ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    multiScenarioRgpObj f ω g ε x =
      (Finset.univ.sup' Finset.univ_nonempty fun q : Fin m × Fin s ↦
        ω q.1 q.2 * (f q.1 q.2 x - g q.1 q.2)) +
      ε * ∑ i : Fin m, ∑ p : Fin s, ω i p * (f i p x - g i p) := by
  rw [multiScenarioRgpObj_def, rgpObj_apply, achievementObj_apply]
  simp only [multiScenarioObj_apply]; dsimp only [Function.uncurry]; rw [sum_prod_multiScenario_dev]

/-- Minimizers of `multiScenarioRgpObj` on `X` with `∀ i p, 0 < ω i p` and `0 < ε` satisfy
`IsMultiScenarioParetoOptimal X f xStar` for arbitrary scenario aspiration goals `g`. -/
theorem isMultiScenarioParetoOptimal_of_multiScenarioRgpObj (hxStar : xStar ∈ X)
    (hω : ∀ i p, 0 < ω i p) (hε : 0 < ε) (hmin : IsMinOn (multiScenarioRgpObj f ω g ε) X xStar) :
    IsMultiScenarioParetoOptimal X f xStar :=
  isMultiScenarioParetoOptimal_iff_isEfficient_multiScenarioObj.mpr
    (isEfficient_of_isMinOn_rgpObj hxStar (fun q ↦ hω q.1 q.2) hε hmin)

/-- Minimizers of `multiScenarioRgpObj` on `X` with `∀ i p, 0 < ω i p` and `0 < ε` are Geoffrion
properly efficient on `X` for `multiScenarioObj f`. -/
theorem isGeoffrionProperlyEfficient_of_multiScenarioRgpObj (hxStar : xStar ∈ X)
    (hω : ∀ i p, 0 < ω i p) (hε : 0 < ε) (hmin : IsMinOn (multiScenarioRgpObj f ω g ε) X xStar) :
    IsGeoffrionProperlyEfficient X (multiScenarioObj f) xStar :=
  isGeoffrionProperlyEfficient_of_isMinOn_rgpObj hxStar (fun q ↦ hω q.1 q.2) hε hmin

/-- Minimizers of `multiScenarioRgpObj` on `X` with `∀ i p, 0 < ω i p` and `0 < ε` are Benson
properly efficient on `X` for `multiScenarioObj f`. -/
theorem isBensonProperlyEfficient_of_multiScenarioRgpObj (hxStar : xStar ∈ X)
    (hω : ∀ i p, 0 < ω i p) (hε : 0 < ε) (hmin : IsMinOn (multiScenarioRgpObj f ω g ε) X xStar) :
    IsBensonProperlyEfficient X (multiScenarioObj f) xStar :=
  isBensonProperlyEfficient_of_isMinOn_rgpObj hxStar (fun q ↦ hω q.1 q.2) hε hmin

/-- Bundled multi-scenario Pareto-optimality and Geoffrion proper-efficiency guarantee for
`multiScenarioRgpObj` under `∀ i p, 0 < ω i p` and `0 < ε`. -/
theorem isMultiScenarioParetoOptimal_and_properlyEfficient_of_isMinOn (hxStar : xStar ∈ X)
    (hω : ∀ i p, 0 < ω i p) (hε : 0 < ε) (hmin : IsMinOn (multiScenarioRgpObj f ω g ε) X xStar) :
    IsMultiScenarioParetoOptimal X f xStar ∧
      IsGeoffrionProperlyEfficient X (multiScenarioObj f) xStar :=
  ⟨isMultiScenarioParetoOptimal_of_multiScenarioRgpObj hxStar hω hε hmin,
    isGeoffrionProperlyEfficient_of_multiScenarioRgpObj hxStar hω hε hmin⟩
end NonemptyMultiScenario
end MultiScenarioRgp

/-! ### Multi-stage goal deviations and min-max RGP formulation -/

section MultiStageMinMaxRgp
section GoalDeviationDefs
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} {R : Fin T → ℕ}
  {L : LinearMultiStageProgram T p n m R} {g : MetaObjective m p → ℝ}
  {X : MultiStagePolicy T p n} {δ : MetaObjective m p → ℝ}

/-- Goal-deviation equality constraints `L.linearMetaObj X q - δ q = g q` across all
`q : MetaObjective m p`. -/
def IsGoalDeviation (L : LinearMultiStageProgram T p n m R) (g : MetaObjective m p → ℝ)
    (X : MultiStagePolicy T p n) (δ : MetaObjective m p → ℝ) : Prop :=
  ∀ q : MetaObjective m p, L.linearMetaObj X q - δ q = g q
theorem isGoalDeviation_def (L : LinearMultiStageProgram T p n m R) (g : MetaObjective m p → ℝ)
    (X : MultiStagePolicy T p n) (δ : MetaObjective m p → ℝ) :
    IsGoalDeviation L g X δ = (∀ q : MetaObjective m p, L.linearMetaObj X q - δ q = g q) := rfl
@[simp, grind =] theorem isGoalDeviation_iff :
    IsGoalDeviation L g X δ ↔ ∀ q : MetaObjective m p, L.linearMetaObj X q - δ q = g q := Iff.rfl

/-- Algebraic rearrangement `L.linearMetaObj X q - δ q = g q ↔ δ q = L.linearMetaObj X q - g q`. -/
theorem delta_eq_sub (L : LinearMultiStageProgram T p n m R) (g : MetaObjective m p → ℝ)
    (X : MultiStagePolicy T p n) (δ : MetaObjective m p → ℝ) (q : MetaObjective m p) :
    L.linearMetaObj X q - δ q = g q ↔ δ q = L.linearMetaObj X q - g q :=
  ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Explicit shortfall formula `δ q = L.linearMetaObj X q - g q` from `IsGoalDeviation`. -/
theorem IsGoalDeviation.delta_eq (h : IsGoalDeviation L g X δ) (q : MetaObjective m p) :
    δ q = L.linearMetaObj X q - g q := (delta_eq_sub L g X δ q).mp (h q)

/-- Function-level characterization `IsGoalDeviation L g X δ ↔ δ = fun q ↦ L.linearMetaObj X q -
g q`. -/
theorem isGoalDeviation_iff_delta_eq :
    IsGoalDeviation L g X δ ↔ δ = fun q ↦ L.linearMetaObj X q - g q :=
  ⟨fun h ↦ funext h.delta_eq, fun h q ↦ (delta_eq_sub L g X δ q).mpr (congrFun h q)⟩
/-- Every policy `X` satisfies `IsGoalDeviation` with canonical deviation `L.linearMetaObj X q -
g q`. -/
theorem isGoalDeviation_canonical (L : LinearMultiStageProgram T p n m R)
    (g : MetaObjective m p → ℝ) (X : MultiStagePolicy T p n) :
    IsGoalDeviation L g X (fun q ↦ L.linearMetaObj X q - g q) :=
  isGoalDeviation_iff_delta_eq.mpr rfl

/-- Joint feasibility predicate `L.IsLinearFeasible X ∧ IsGoalDeviation L g X δ` (`δ` sign-free)
for the min-max multi-stage RGP model. -/
def IsMultiStageRgpFeasible (L : LinearMultiStageProgram T p n m R) (g : MetaObjective m p → ℝ)
    (X : MultiStagePolicy T p n) (δ : MetaObjective m p → ℝ) : Prop :=
  L.IsLinearFeasible X ∧ IsGoalDeviation L g X δ
theorem isMultiStageRgpFeasible_def (L : LinearMultiStageProgram T p n m R)
    (g : MetaObjective m p → ℝ) (X : MultiStagePolicy T p n) (δ : MetaObjective m p → ℝ) :
    IsMultiStageRgpFeasible L g X δ = (L.IsLinearFeasible X ∧ IsGoalDeviation L g X δ) := rfl
@[simp, grind =] theorem isMultiStageRgpFeasible_iff :
    IsMultiStageRgpFeasible L g X δ ↔ L.IsLinearFeasible X ∧ IsGoalDeviation L g X δ := Iff.rfl
/-- Linear feasibility projection from `IsMultiStageRgpFeasible`. -/
theorem IsMultiStageRgpFeasible.isLinearFeasible (h : IsMultiStageRgpFeasible L g X δ) :
    L.IsLinearFeasible X := h.1
/-- Goal-deviation projection from `IsMultiStageRgpFeasible`. -/
theorem IsMultiStageRgpFeasible.isGoalDeviation (h : IsMultiStageRgpFeasible L g X δ) :
    IsGoalDeviation L g X δ := h.2
/-- Explicit coordinate deviation identity from `IsMultiStageRgpFeasible`. -/
theorem IsMultiStageRgpFeasible.delta_eq (h : IsMultiStageRgpFeasible L g X δ)
    (q : MetaObjective m p) : δ q = L.linearMetaObj X q - g q := h.2.delta_eq q
/-- Canonical lift of any linear-feasible policy `X` into `IsMultiStageRgpFeasible`. -/
theorem isMultiStageRgpFeasible_canonical (g : MetaObjective m p → ℝ) (hX : L.IsLinearFeasible X) :
    IsMultiStageRgpFeasible L g X (fun q ↦ L.linearMetaObj X q - g q) :=
  ⟨hX, isGoalDeviation_canonical L g X⟩

/-- Splits a sum over `MetaObjective m p` into an outer sum over `ScenarioPath p` and an inner sum
over `i : Fin m`. -/
theorem sum_metaObjective_eq_sum_scenarioPath {k : ℕ} {qScen : Fin k → ℕ}
    (h : MetaObjective m qScen → ℝ) :
    (∑ q : MetaObjective m qScen, h q) = ∑ π : ScenarioPath qScen, ∑ i : Fin m, h (i, π) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Recursive stage-peeling identity splitting a sum over `(k + 1)`-step scenario paths into an
outer sum over `k(T - 1) : Fin (p (Fin.last k))` and an inner sum over the prefix path. -/
theorem sum_scenarioPath_succ_last {k : ℕ} (qScen : Fin (k + 1) → ℕ)
    (F : ScenarioPath qScen → ℝ) :
    (∑ π : ScenarioPath qScen, F π) =
      ∑ kLast : Fin (qScen (Fin.last k)),
        ∑ πInit : ScenarioPath (fun s : Fin k ↦ qScen s.castSucc), F (Fin.snoc πInit kLast) := by
  rw [← Fintype.sum_prod_type' (fun kLast πInit ↦ F (Fin.snoc πInit kLast))]
  exact Fintype.sum_equiv (Fin.snocEquiv fun t : Fin (k + 1) ↦ Fin (qScen t)).symm F
    (fun r ↦ F (Fin.snoc r.2 r.1)) fun π ↦ by
      simp only [Fin.snocEquiv, Equiv.coe_fn_symm_mk, Fin.snoc_init_self]

/-- Explicit three-stage (`T = 3`) iterated sum factorization
`∑_{k(2)=1}^{p(2)} ∑_{k(1)=1}^{p(1)} ∑_{i=1}^m h(i, (k(1), k(2)))` over `MetaObjective m p`. -/
theorem sum_metaObjective_threeStage {qScen : Fin (3 - 1) → ℕ} (h : MetaObjective m qScen → ℝ) :
    (∑ q : MetaObjective m qScen, h q) =
      ∑ k2 : Fin (qScen 1), ∑ k1 : Fin (qScen 0), ∑ i : Fin m,
        h (i, Fin.snoc (Fin.snoc (fun s : Fin 0 ↦ s.elim0) k1) k2) := by
  rw [sum_metaObjective_eq_sum_scenarioPath, sum_scenarioPath_succ_last]
  refine Finset.sum_congr rfl fun k2 _ ↦ ?_
  rw [sum_scenarioPath_succ_last]; refine Finset.sum_congr rfl fun k1 _ ↦ ?_
  rw [Fintype.sum_unique, show (default : ScenarioPath (fun s : Fin 0 ↦
    qScen s.castSucc.castSucc)) = (fun s : Fin 0 ↦ s.elim0) from Subsingleton.elim _ _]
end GoalDeviationDefs

section MinMaxEquiv
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} [NeZero m] [∀ t, NeZero (p t)] {R : Fin T → ℕ}
  {L : LinearMultiStageProgram T p n m R} {ω g : MetaObjective m p → ℝ} {ε : ℝ}
  {X XStar : MultiStagePolicy T p n} {δ δStar : MetaObjective m p → ℝ}

/-- Min-max multi-stage RGP objective `max_q (ω_q δ_q) + ε ∑_q ω_q δ_q` over `MetaObjective m p`. -/
noncomputable def multiStageRgpMinMaxObj (ω : MetaObjective m p → ℝ) (ε : ℝ)
    (δ : MetaObjective m p → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun q : MetaObjective m p ↦ ω q * δ q) +
    ε * ∑ q : MetaObjective m p, ω q * δ q
theorem multiStageRgpMinMaxObj_def (ω : MetaObjective m p → ℝ) (ε : ℝ)
    (δ : MetaObjective m p → ℝ) : multiStageRgpMinMaxObj ω ε δ =
      (Finset.univ.sup' Finset.univ_nonempty fun q : MetaObjective m p ↦ ω q * δ q) +
        ε * ∑ q : MetaObjective m p, ω q * δ q := rfl
@[simp, grind =] theorem multiStageRgpMinMaxObj_apply (ω : MetaObjective m p → ℝ) (ε : ℝ)
    (δ : MetaObjective m p → ℝ) : multiStageRgpMinMaxObj ω ε δ =
      (Finset.univ.sup' Finset.univ_nonempty fun q : MetaObjective m p ↦ ω q * δ q) +
        ε * ∑ q : MetaObjective m p, ω q * δ q := rfl

/-- Under `IsGoalDeviation L g X δ`, `multiStageRgpMinMaxObj ω ε δ` equals `rgpObj ω g ε
L.linearMetaObj X`. -/
theorem IsGoalDeviation.multiStageRgpMinMaxObj_eq (hδ : IsGoalDeviation L g X δ)
    (ω : MetaObjective m p → ℝ) (ε : ℝ) :
    multiStageRgpMinMaxObj ω ε δ = rgpObj ω g ε L.linearMetaObj X := by
  rw [funext hδ.delta_eq, multiStageRgpMinMaxObj_apply, rgpObj_apply, achievementObj_apply]

/-- For any `(X, δ)` satisfying `IsMultiStageRgpFeasible L g X δ`, `multiStageRgpMinMaxObj ω ε δ`
equals `rgpObj ω g ε L.linearMetaObj X`. -/
theorem IsMultiStageRgpFeasible.multiStageRgpMinMaxObj_eq (h : IsMultiStageRgpFeasible L g X δ)
    (ω : MetaObjective m p → ℝ) (ε : ℝ) :
    multiStageRgpMinMaxObj ω ε δ = rgpObj ω g ε L.linearMetaObj X :=
  h.2.multiStageRgpMinMaxObj_eq ω ε

/-- **Exact equivalence for the min-max multi-stage RGP model**: `(XStar, δStar)` solves the
min-max RGP program iff `XStar ∈ L.linearFeasibleSet`, `XStar` minimizes
`rgpObj ω g ε L.linearMetaObj` on `L.linearFeasibleSet`, and `∀ q, δStar q = L.linearMetaObj
XStar q - g q` (for all weights `ω` and all `ε : ℝ`). -/
theorem isMultiStageRgpFeasible_and_isMinOn_iff :
    (IsMultiStageRgpFeasible L g XStar δStar ∧
      IsMinOn (fun v ↦ multiStageRgpMinMaxObj ω ε v.2)
        {v | IsMultiStageRgpFeasible L g v.1 v.2} (XStar, δStar)) ↔
      XStar ∈ L.linearFeasibleSet ∧
        IsMinOn (rgpObj ω g ε L.linearMetaObj) L.linearFeasibleSet XStar ∧
        ∀ q, δStar q = L.linearMetaObj XStar q - g q := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨L.mem_linearFeasibleSet_iff.mpr hfeas.isLinearFeasible, isMinOn_iff.mpr fun X hX ↦ ?_,
      hfeas.delta_eq⟩
    have hcan := isMultiStageRgpFeasible_canonical g (L.mem_linearFeasibleSet_iff.mp hX)
    have hle := isMinOn_iff.mp hmin (X, fun q ↦ L.linearMetaObj X q - g q) hcan
    dsimp only at hle
    rwa [hfeas.multiStageRgpMinMaxObj_eq ω ε, hcan.multiStageRgpMinMaxObj_eq ω ε] at hle
  · rintro ⟨hXStar, hmin, hδ⟩
    have hfeas : IsMultiStageRgpFeasible L g XStar δStar :=
      ⟨L.mem_linearFeasibleSet_iff.mp hXStar, isGoalDeviation_iff_delta_eq.mpr (funext hδ)⟩
    refine ⟨hfeas, isMinOn_iff.mpr fun ⟨X, δ⟩ hXδ ↦ ?_⟩
    dsimp only; rw [hfeas.multiStageRgpMinMaxObj_eq ω ε, hXδ.multiStageRgpMinMaxObj_eq ω ε]
    exact isMinOn_iff.mp hmin X (L.mem_linearFeasibleSet_iff.mpr hXδ.isLinearFeasible)
end MinMaxEquiv
end MultiStageMinMaxRgp

/-! ### Linearized epigraph multi-stage RGP reformulation and three-way equivalence -/

section MultiStageLinearEpigraphRgp
section LinearEpigraphDefs
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} {R : Fin T → ℕ}
  {L : LinearMultiStageProgram T p n m R} {ω g : MetaObjective m p → ℝ}
  {X : MultiStagePolicy T p n} {δ : MetaObjective m p → ℝ} {φ : ℝ}

/-- Linearized epigraph LP feasibility predicate for multi-stage RGP (`φ` and `δ q` free of sign
in `ℝ`): `(∀ q, ω q * δ q - φ ≤ 0) ∧ (∀ q, L.linearMetaObj X q - δ q = g q) ∧ L.IsLinearFeasible
X`. -/
def IsMultiStageLinearRgpFeasible (L : LinearMultiStageProgram T p n m R)
    (ω g : MetaObjective m p → ℝ) (X : MultiStagePolicy T p n) (δ : MetaObjective m p → ℝ)
    (φ : ℝ) : Prop :=
  (∀ q, ω q * δ q - φ ≤ 0) ∧ (∀ q, L.linearMetaObj X q - δ q = g q) ∧ L.IsLinearFeasible X
theorem isMultiStageLinearRgpFeasible_def (L : LinearMultiStageProgram T p n m R)
    (ω g : MetaObjective m p → ℝ) (X : MultiStagePolicy T p n) (δ : MetaObjective m p → ℝ)
    (φ : ℝ) : IsMultiStageLinearRgpFeasible L ω g X δ φ =
      ((∀ q, ω q * δ q - φ ≤ 0) ∧ (∀ q, L.linearMetaObj X q - δ q = g q) ∧
        L.IsLinearFeasible X) := rfl
@[simp, grind =] theorem isMultiStageLinearRgpFeasible_iff :
    IsMultiStageLinearRgpFeasible L ω g X δ φ ↔
      (∀ q, ω q * δ q - φ ≤ 0) ∧ (∀ q, L.linearMetaObj X q - δ q = g q) ∧
        L.IsLinearFeasible X := Iff.rfl
/-- Weighted deviation bound `ω q * δ q ≤ φ` from `IsMultiStageLinearRgpFeasible`. -/
theorem IsMultiStageLinearRgpFeasible.weighted_delta_le
    (h : IsMultiStageLinearRgpFeasible L ω g X δ φ) (q : MetaObjective m p) :
    ω q * δ q ≤ φ := sub_nonpos.mp (h.1 q)
/-- Goal-deviation projection from `IsMultiStageLinearRgpFeasible`. -/
theorem IsMultiStageLinearRgpFeasible.isGoalDeviation
    (h : IsMultiStageLinearRgpFeasible L ω g X δ φ) : IsGoalDeviation L g X δ := h.2.1
/-- Explicit coordinate deviation identity from `IsMultiStageLinearRgpFeasible`. -/
theorem IsMultiStageLinearRgpFeasible.delta_eq
    (h : IsMultiStageLinearRgpFeasible L ω g X δ φ) (q : MetaObjective m p) :
    δ q = L.linearMetaObj X q - g q := h.isGoalDeviation.delta_eq q
/-- Linear feasibility projection from `IsMultiStageLinearRgpFeasible`. -/
theorem IsMultiStageLinearRgpFeasible.isLinearFeasible
    (h : IsMultiStageLinearRgpFeasible L ω g X δ φ) : L.IsLinearFeasible X := h.2.2

/-- Equivalence between `IsMultiStageLinearRgpFeasible` and `IsRgpEpigraphFeasible` on
`L.linearFeasibleSet`. -/
theorem isMultiStageLinearRgpFeasible_iff_isRgpEpigraphFeasible :
    IsMultiStageLinearRgpFeasible L ω g X δ φ ↔
      IsRgpEpigraphFeasible L.linearFeasibleSet ω g L.linearMetaObj X δ φ := by
  rw [isMultiStageLinearRgpFeasible_iff, isRgpEpigraphFeasible_iff, L.mem_linearFeasibleSet_iff]
  tauto

/-- The polyhedral epigraph feasible set `{v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2}`
is convex over `ℝ`. -/
theorem convex_multiStageLinearRgpFeasibleSet (L : LinearMultiStageProgram T p n m R)
    (ω g : MetaObjective m p → ℝ) :
    Convex ℝ {v : MultiStagePolicy T p n × (MetaObjective m p → ℝ) × ℝ |
      IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} := by
  rintro ⟨X₁, δ₁, φ₁⟩ ⟨hφ₁, hδ₁, hX₁⟩ ⟨X₂, δ₂, φ₂⟩ ⟨hφ₂, hδ₂, hX₂⟩ a b ha hb hab
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, L.convex_linearFeasibleSet hX₁ hX₂ ha hb hab⟩
  · have hq₁ : ω q * δ₁ q - φ₁ ≤ 0 := hφ₁ q; have hq₂ : ω q * δ₂ q - φ₂ ≤ 0 := hφ₂ q
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hlin : ω q * (a * δ₁ q + b * δ₂ q) - (a * φ₁ + b * φ₂) =
        a * (ω q * δ₁ q - φ₁) + b * (ω q * δ₂ q - φ₂) := by ring
    rw [hlin]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hq₁) (mul_nonpos_of_nonneg_of_nonpos hb hq₂)
  · have h1 : L.linearMetaObj X₁ q - δ₁ q = g q := hδ₁ q
    have h2 : L.linearMetaObj X₂ q - δ₂ q = g q := hδ₂ q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      LinearMultiStageProgram.linearMetaObj_add, LinearMultiStageProgram.linearMetaObj_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * L.linearMetaObj X₁ q + b * L.linearMetaObj X₂ q - (a * δ₁ q + b * δ₂ q)
        = a * (L.linearMetaObj X₁ q - δ₁ q) + b * (L.linearMetaObj X₂ q - δ₂ q) := by ring
      _ = a * g q + b * g q := by rw [h1, h2]
      _ = g q := by rw [← add_mul, hab, one_mul]

/-- Linear objective `ψ(δ, φ) = φ + ε ∑_q ω_q δ_q` of the linearized multi-stage RGP LP. -/
def multiStageLinearRgpObj (ω : MetaObjective m p → ℝ) (ε : ℝ) (δ : MetaObjective m p → ℝ)
    (φ : ℝ) : ℝ := φ + ε * ∑ q : MetaObjective m p, ω q * δ q
theorem multiStageLinearRgpObj_def (ω : MetaObjective m p → ℝ) (ε : ℝ)
    (δ : MetaObjective m p → ℝ) (φ : ℝ) :
    multiStageLinearRgpObj ω ε δ φ = φ + ε * ∑ q : MetaObjective m p, ω q * δ q := rfl
@[simp, grind =] theorem multiStageLinearRgpObj_apply (ω : MetaObjective m p → ℝ) (ε : ℝ)
    (δ : MetaObjective m p → ℝ) (φ : ℝ) :
    multiStageLinearRgpObj ω ε δ φ = φ + ε * ∑ q : MetaObjective m p, ω q * δ q := rfl
/-- Identification of `multiStageLinearRgpObj` with the general `rgpEpigraphObj`. -/
theorem multiStageLinearRgpObj_eq_rgpEpigraphObj (ω : MetaObjective m p → ℝ) (ε : ℝ)
    (δ : MetaObjective m p → ℝ) (φ : ℝ) :
    multiStageLinearRgpObj ω ε δ φ = rgpEpigraphObj ω ε δ φ := by
  rw [multiStageLinearRgpObj_def, rgpEpigraphObj_def]

/-- Scenario-path outer-sum expansion of `multiStageLinearRgpObj`. -/
theorem multiStageLinearRgpObj_eq_sum_scenarioPath (ω : MetaObjective m p → ℝ) (ε : ℝ)
    (δ : MetaObjective m p → ℝ) (φ : ℝ) :
    multiStageLinearRgpObj ω ε δ φ =
      φ + ε * ∑ π : ScenarioPath p, ∑ i : Fin m, ω (i, π) * δ (i, π) := by
  rw [multiStageLinearRgpObj_def, sum_metaObjective_eq_sum_scenarioPath]

/-- Explicit three-stage (`T = 3`) iterated stage-sum expansion of `multiStageLinearRgpObj`. -/
theorem multiStageLinearRgpObj_threeStage {qScen : Fin (3 - 1) → ℕ}
    (ω : MetaObjective m qScen → ℝ) (ε : ℝ) (δ : MetaObjective m qScen → ℝ) (φ : ℝ) :
    multiStageLinearRgpObj ω ε δ φ =
      φ + ε * ∑ k2 : Fin (qScen 1), ∑ k1 : Fin (qScen 0), ∑ i : Fin m,
        ω (i, Fin.snoc (Fin.snoc (fun s : Fin 0 ↦ s.elim0) k1) k2) *
          δ (i, Fin.snoc (Fin.snoc (fun s : Fin 0 ↦ s.elim0) k1) k2) := by
  rw [multiStageLinearRgpObj_def, sum_metaObjective_threeStage]
end LinearEpigraphDefs

section LinearEpigraphEquiv
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} [NeZero m] [∀ t, NeZero (p t)] {R : Fin T → ℕ}
  {L : LinearMultiStageProgram T p n m R} {ω g : MetaObjective m p → ℝ} {ε : ℝ}
  {X XStar : MultiStagePolicy T p n} {δ δStar : MetaObjective m p → ℝ} {φ φStar : ℝ}

/-- Canonical lift of a feasible policy `X` to `IsMultiStageLinearRgpFeasible`. -/
theorem isMultiStageLinearRgpFeasible_canonical (ω g : MetaObjective m p → ℝ)
    (hX : L.IsLinearFeasible X) :
    IsMultiStageLinearRgpFeasible L ω g X (fun q ↦ L.linearMetaObj X q - g q)
      (achievementObj ω g L.linearMetaObj X) :=
  isMultiStageLinearRgpFeasible_iff_isRgpEpigraphFeasible.mpr
    (isRgpEpigraphFeasible_canonical ω g L.linearMetaObj (L.mem_linearFeasibleSet_iff.mpr hX))

/-- Unconditional lower bound `rgpObj ω g ε L.linearMetaObj X ≤ multiStageLinearRgpObj ω ε δ φ`
on any feasible `(X, δ, φ)` (for all `ω` and `ε : ℝ`). -/
theorem rgpObj_le_multiStageLinearRgpObj (ε : ℝ)
    (hfeas : IsMultiStageLinearRgpFeasible L ω g X δ φ) :
    rgpObj ω g ε L.linearMetaObj X ≤ multiStageLinearRgpObj ω ε δ φ := by
  rw [multiStageLinearRgpObj_eq_rgpEpigraphObj]
  exact rgpObj_le_rgpEpigraphObj ε
    (isMultiStageLinearRgpFeasible_iff_isRgpEpigraphFeasible.mp hfeas)

/-- **Exact equivalence between the linearized multi-stage RGP LP and `rgpObj` minimization**:
`(XStar, δStar, φStar)` solves the linearized epigraph LP iff `XStar ∈ L.linearFeasibleSet`,
`XStar` minimizes `rgpObj ω g ε L.linearMetaObj` on `L.linearFeasibleSet`,
`∀ q, δStar q = L.linearMetaObj XStar q - g q`, and
`φStar = achievementObj ω g L.linearMetaObj XStar` (for all weights `ω` and all `ε : ℝ`). -/
theorem isMultiStageLinearRgpFeasible_and_isMinOn_iff :
    (IsMultiStageLinearRgpFeasible L ω g XStar δStar φStar ∧
      IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
        {v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} (XStar, δStar, φStar)) ↔
      XStar ∈ L.linearFeasibleSet ∧
        IsMinOn (rgpObj ω g ε L.linearMetaObj) L.linearFeasibleSet XStar ∧
        (∀ q, δStar q = L.linearMetaObj XStar q - g q) ∧
        φStar = achievementObj ω g L.linearMetaObj XStar := by
  have hset : {v : MultiStagePolicy T p n × (MetaObjective m p → ℝ) × ℝ |
      IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} =
    {v | IsRgpEpigraphFeasible L.linearFeasibleSet ω g L.linearMetaObj v.1 v.2.1 v.2.2} :=
    Set.ext fun _ ↦ isMultiStageLinearRgpFeasible_iff_isRgpEpigraphFeasible
  have hfun : (fun v : MultiStagePolicy T p n × (MetaObjective m p → ℝ) × ℝ ↦
      multiStageLinearRgpObj ω ε v.2.1 v.2.2) = (fun v ↦ rgpEpigraphObj ω ε v.2.1 v.2.2) :=
    funext fun v ↦ multiStageLinearRgpObj_eq_rgpEpigraphObj ω ε v.2.1 v.2.2
  rw [isMultiStageLinearRgpFeasible_iff_isRgpEpigraphFeasible, hset, hfun,
    isRgpEpigraphFeasible_and_isMinOn_rgpEpigraphObj_iff, funext_iff]

/-- **Exact equivalence between the linearized multi-stage RGP LP and the min-max RGP program**:
`(XStar, δStar, φStar)` solves the linearized epigraph LP iff `(XStar, δStar)` solves the min-max
RGP program and `φStar = max_q (ω q * δStar q)`, for all weights `ω` and all `ε : ℝ`. -/
theorem isMultiStageLinearRgpFeasible_and_isMinOn_iff_minMax :
    (IsMultiStageLinearRgpFeasible L ω g XStar δStar φStar ∧
      IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
        {v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} (XStar, δStar, φStar)) ↔
      IsMultiStageRgpFeasible L g XStar δStar ∧
        IsMinOn (fun v ↦ multiStageRgpMinMaxObj ω ε v.2)
          {v | IsMultiStageRgpFeasible L g v.1 v.2} (XStar, δStar) ∧
        φStar = Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ω q * δStar q) := by
  rw [isMultiStageLinearRgpFeasible_and_isMinOn_iff]
  refine ⟨fun ⟨hX, hm, hδ, hφ⟩ ↦ ?_, fun ⟨hf, hmm, hφ⟩ ↦ ?_⟩
  · obtain ⟨hf, hmm⟩ := isMultiStageRgpFeasible_and_isMinOn_iff.mpr ⟨hX, hm, hδ⟩
    exact ⟨hf, hmm, by
      rw [hφ, achievementObj_apply]; exact Finset.sup'_congr _ rfl fun q _ ↦ by rw [hδ q]⟩
  · obtain ⟨hX, hm, hδ⟩ := isMultiStageRgpFeasible_and_isMinOn_iff.mp ⟨hf, hmm⟩
    exact ⟨hX, hm, hδ, by
      rw [hφ, achievementObj_apply]; exact Finset.sup'_congr _ rfl fun q _ ↦ by rw [hδ q]⟩
end LinearEpigraphEquiv
end MultiStageLinearEpigraphRgp

/-! ### Pareto-optimality, proper-efficiency, and maximization duality for multi-stage RGP -/

section MultiStageEfficiency
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} [NeZero m] [∀ t, NeZero (p t)] {R : Fin T → ℕ}
  {L : LinearMultiStageProgram T p n m R} {ω g : MetaObjective m p → ℝ} {ε : ℝ}
  {XStar : MultiStagePolicy T p n} {δStar : MetaObjective m p → ℝ} {φStar : ℝ}

/-- **Strict Pareto optimality of multi-stage RGP LP solutions**: under `∀ q, 0 < ω q` and `0 < ε`,
every optimal solution `(XStar, δStar, φStar)` of the linearized multi-stage RGP LP satisfies
`L.IsLinearParetoOptimal XStar`, for arbitrary aspiration goals `g`. -/
theorem isLinearParetoOptimal_of_isMinOn_multiStageLinearRgp
    (hfeas : IsMultiStageLinearRgpFeasible L ω g XStar δStar φStar)
    (hω : ∀ q, 0 < ω q) (hε : 0 < ε)
    (hmin : IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
      {v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} (XStar, δStar, φStar)) :
    L.IsLinearParetoOptimal XStar := by
  obtain ⟨hXStar, hmin_rgp, _⟩ := isMultiStageLinearRgpFeasible_and_isMinOn_iff.mp ⟨hfeas, hmin⟩
  exact L.isLinearParetoOptimal_iff.mpr (isEfficient_of_isMinOn_rgpObj hXStar hω hε hmin_rgp)

/-- **Geoffrion proper efficiency of multi-stage RGP LP solutions**: under `∀ q, 0 < ω q` and
`0 < ε`, every optimal solution `(XStar, δStar, φStar)` of the linearized multi-stage RGP LP is
Geoffrion properly efficient on `L.linearFeasibleSet` for `L.linearMetaObj`, for arbitrary `g`. -/
theorem isGeoffrionProperlyEfficient_of_multiStageLinearRgp
    (hfeas : IsMultiStageLinearRgpFeasible L ω g XStar δStar φStar)
    (hω : ∀ q, 0 < ω q) (hε : 0 < ε)
    (hmin : IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
      {v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} (XStar, δStar, φStar)) :
    IsGeoffrionProperlyEfficient L.linearFeasibleSet L.linearMetaObj XStar := by
  obtain ⟨hXStar, hmin_rgp, _⟩ := isMultiStageLinearRgpFeasible_and_isMinOn_iff.mp ⟨hfeas, hmin⟩
  exact isGeoffrionProperlyEfficient_of_isMinOn_rgpObj hXStar hω hε hmin_rgp

/-- **Benson proper efficiency of multi-stage RGP LP solutions**: under `∀ q, 0 < ω q` and `0 < ε`,
every optimal solution `(XStar, δStar, φStar)` of the linearized multi-stage RGP LP is Benson
properly efficient on `L.linearFeasibleSet` for `L.linearMetaObj`, for arbitrary `g`. -/
theorem isBensonProperlyEfficient_of_multiStageLinearRgp
    (hfeas : IsMultiStageLinearRgpFeasible L ω g XStar δStar φStar)
    (hω : ∀ q, 0 < ω q) (hε : 0 < ε)
    (hmin : IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
      {v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} (XStar, δStar, φStar)) :
    IsBensonProperlyEfficient L.linearFeasibleSet L.linearMetaObj XStar := by
  obtain ⟨hXStar, hmin_rgp, _⟩ := isMultiStageLinearRgpFeasible_and_isMinOn_iff.mp ⟨hfeas, hmin⟩
  exact isBensonProperlyEfficient_of_isMinOn_rgpObj hXStar hω hε hmin_rgp

/-- Strict Pareto optimality and Geoffrion proper efficiency for optimal solutions of the min-max
multi-stage RGP model (`∀ q, 0 < ω q`, `0 < ε`). -/
theorem isLinearParetoOptimal_and_properlyEfficient_of_minMaxRgp
    (hfeas : IsMultiStageRgpFeasible L g XStar δStar) (hω : ∀ q, 0 < ω q) (hε : 0 < ε)
    (hmin : IsMinOn (fun v ↦ multiStageRgpMinMaxObj ω ε v.2)
      {v | IsMultiStageRgpFeasible L g v.1 v.2} (XStar, δStar)) :
    L.IsLinearParetoOptimal XStar ∧
      IsGeoffrionProperlyEfficient L.linearFeasibleSet L.linearMetaObj XStar := by
  obtain ⟨hXStar, hmin_rgp, _⟩ := isMultiStageRgpFeasible_and_isMinOn_iff.mp ⟨hfeas, hmin⟩
  exact ⟨L.isLinearParetoOptimal_iff.mpr (isEfficient_of_isMinOn_rgpObj hXStar hω hε hmin_rgp),
    isGeoffrionProperlyEfficient_of_isMinOn_rgpObj hXStar hω hε hmin_rgp⟩

/-- **Weak Pareto efficiency under nonnegative weights** (`∀ q, 0 ≤ ω q`, `∃ q₀, 0 < ω q₀`,
`0 < ε`) for optimal solutions of the linearized multi-stage RGP LP. -/
theorem isWeaklyEfficient_of_isMinOn_multiStageLinearRgp
    (hfeas : IsMultiStageLinearRgpFeasible L ω g XStar δStar φStar)
    (hω : ∀ q, 0 ≤ ω q) (hω_pos : ∃ q₀, 0 < ω q₀) (hε : 0 < ε)
    (hmin : IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
      {v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} (XStar, δStar, φStar)) :
    IsWeaklyEfficient L.linearFeasibleSet L.linearMetaObj XStar := by
  obtain ⟨hXStar, hmin_rgp, _⟩ := isMultiStageLinearRgpFeasible_and_isMinOn_iff.mp ⟨hfeas, hmin⟩
  exact isWeaklyEfficient_of_isMinOn_rgpObj hXStar hω hω_pos hε hmin_rgp

/-- **Weak Pareto efficiency under nonnegative augmentation** (`∀ q, 0 < ω q`, `0 ≤ ε`) for
optimal solutions of the linearized multi-stage RGP LP. -/
theorem isWeaklyEfficient_of_multiStageLinearRgp_pos_weights
    (hfeas : IsMultiStageLinearRgpFeasible L ω g XStar δStar φStar)
    (hω : ∀ q, 0 < ω q) (hε : 0 ≤ ε)
    (hmin : IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
      {v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} (XStar, δStar, φStar)) :
    IsWeaklyEfficient L.linearFeasibleSet L.linearMetaObj XStar := by
  obtain ⟨hXStar, hmin_rgp, _⟩ := isMultiStageLinearRgpFeasible_and_isMinOn_iff.mp ⟨hfeas, hmin⟩
  exact isWeaklyEfficient_of_isMinOn_rgpObj_of_pos_weights hXStar hω hε hmin_rgp

/-- **Completeness of linearized multi-stage RGP LP**: for any fixed strictly positive weights `ω`,
a policy `XStar` is Geoffrion properly efficient for `L` iff `(XStar, δStar, φStar)` solves the
linearized multi-stage RGP LP with aspiration goal `g = L.linearMetaObj XStar` for some `ε > 0`. -/
theorem isGeoffrionProperlyEfficient_iff_multiStageLinearRgp (hω : ∀ q, 0 < ω q) :
    IsGeoffrionProperlyEfficient L.linearFeasibleSet L.linearMetaObj XStar ↔
      ∃ ε > 0, ∃ (δStar : MetaObjective m p → ℝ) (φStar : ℝ),
        IsMultiStageLinearRgpFeasible L ω (L.linearMetaObj XStar) XStar δStar φStar ∧
          IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
            {v | IsMultiStageLinearRgpFeasible L ω (L.linearMetaObj XStar) v.1 v.2.1 v.2.2}
            (XStar, δStar, φStar) := by
  rw [isGeoffrionProperlyEfficient_iff_exists_eps_pos_isMinOn_rgpObj_self hω]
  exact ⟨fun ⟨hX, ε, hε, hm⟩ ↦ ⟨ε, hε, _, _,
      isMultiStageLinearRgpFeasible_and_isMinOn_iff.mpr ⟨hX, hm, fun _ ↦ rfl, rfl⟩⟩,
    fun ⟨ε, hε, _, _, hf, hm⟩ ↦
      let ⟨hX, hmr, _⟩ := isMultiStageLinearRgpFeasible_and_isMinOn_iff.mp ⟨hf, hm⟩
      ⟨hX, ε, hε, hmr⟩⟩
end MultiStageEfficiency

/-! ### Maximization reduction via negated cost coefficients and negated aspiration goals -/

section MaximizationReduction
section NegCostDefs
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} {R : Fin T → ℕ}
  {L : LinearMultiStageProgram T p n m R} {ω g : MetaObjective m p → ℝ}
  {X : MultiStagePolicy T p n} {δ : MetaObjective m p → ℝ} {φ : ℝ}

/-- Negates all linear objective cost coefficients of `L` while keeping all stagewise constraints
unchanged, reducing maximization of `Z(X) = L.linearMetaObj X` to minimization of `-Z(X)`. -/
def LinearMultiStageProgram.negCost (L : LinearMultiStageProgram T p n m R) :
    LinearMultiStageProgram T p n m R :=
  ⟨fun θ hist τ i j ↦ -L.costCoeff θ hist τ i j, L.constrMat, L.constrRhs⟩
theorem LinearMultiStageProgram.negCost_def (L : LinearMultiStageProgram T p n m R) :
    L.negCost = ⟨fun θ hist τ i j ↦ -L.costCoeff θ hist τ i j, L.constrMat, L.constrRhs⟩ := rfl
@[simp, grind =] theorem LinearMultiStageProgram.negCost_linearMetaObj
    (L : LinearMultiStageProgram T p n m R) (X : MultiStagePolicy T p n) (q : MetaObjective m p) :
    L.negCost.linearMetaObj X q = -L.linearMetaObj X q := by
  rcases q with ⟨i, π⟩; rw [L.negCost.linearMetaObj_apply, L.linearMetaObj_apply]
  simp only [LinearMultiStageProgram.negCost, neg_mul, Finset.sum_neg_distrib]
/-- `L.negCost` has the exact same linear feasibility predicate as `L`. -/
@[grind =] theorem LinearMultiStageProgram.negCost_isLinearFeasible_iff :
    L.negCost.IsLinearFeasible X ↔ L.IsLinearFeasible X := by
  rw [L.negCost.isLinearFeasible_iff, L.isLinearFeasible_iff]; rfl
@[simp, grind =] theorem LinearMultiStageProgram.negCost_linearFeasibleSet
    (L : LinearMultiStageProgram T p n m R) :
    L.negCost.linearFeasibleSet = L.linearFeasibleSet := by
  ext X; simp only [LinearMultiStageProgram.mem_linearFeasibleSet_iff,
    LinearMultiStageProgram.negCost_isLinearFeasible_iff]

/-- Minimization Pareto optimality for `L.negCost` is equivalent to `IsMaxEfficient
L.linearFeasibleSet L.linearMetaObj`. -/
theorem LinearMultiStageProgram.negCost_isLinearParetoOptimal_iff :
    L.negCost.IsLinearParetoOptimal X ↔ IsMaxEfficient L.linearFeasibleSet L.linearMetaObj X := by
  rw [L.negCost.isLinearParetoOptimal_iff, L.negCost_linearFeasibleSet,
    isMaxEfficient_iff_isEfficient_neg]
  rw [show L.negCost.linearMetaObj = -L.linearMetaObj from
    funext fun Y ↦ funext fun q ↦ L.negCost_linearMetaObj Y q]

/-- Applying `IsGoalDeviation` to `L.negCost` and `-g` yields the under-achievement goal constraint
`L.linearMetaObj X q + δ q = g q`. -/
theorem isGoalDeviation_negCost_neg_iff :
    IsGoalDeviation L.negCost (-g) X δ ↔ ∀ q, L.linearMetaObj X q + δ q = g q := by
  simp only [isGoalDeviation_iff, LinearMultiStageProgram.negCost_linearMetaObj, Pi.neg_apply]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit shortfall form `δ q = g q - L.linearMetaObj X q` of `IsGoalDeviation L.negCost (-g)`.
-/
theorem isGoalDeviation_negCost_neg_iff_sub :
    IsGoalDeviation L.negCost (-g) X δ ↔ ∀ q, δ q = g q - L.linearMetaObj X q := by
  rw [isGoalDeviation_negCost_neg_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Linearized multi-stage RGP feasibility for `L.negCost` and `-g` expands to the shortfall LP
constraints `(∀ q, ω q * δ q - φ ≤ 0) ∧ (∀ q, L.linearMetaObj X q + δ q = g q) ∧
L.IsLinearFeasible X`. -/
theorem isMultiStageLinearRgpFeasible_negCost_neg_iff :
    IsMultiStageLinearRgpFeasible L.negCost ω (-g) X δ φ ↔
      (∀ q, ω q * δ q - φ ≤ 0) ∧ (∀ q, L.linearMetaObj X q + δ q = g q) ∧
        L.IsLinearFeasible X := by
  rw [isMultiStageLinearRgpFeasible_iff, L.negCost_isLinearFeasible_iff,
    ← isGoalDeviation_iff, isGoalDeviation_negCost_neg_iff]
end NegCostDefs

section NegCostOpt
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} [NeZero m] [∀ t, NeZero (p t)] {R : Fin T → ℕ}
  {L : LinearMultiStageProgram T p n m R} {ω g : MetaObjective m p → ℝ} {ε : ℝ}
  {XStar : MultiStagePolicy T p n} {δStar : MetaObjective m p → ℝ} {φStar : ℝ}

/-- **Maximization Pareto-efficiency guarantee**: under `∀ q, 0 < ω q` and `0 < ε`, any optimal
solution `(XStar, δStar, φStar)` of the linearized multi-stage RGP LP for `L.negCost` against `-g`
satisfies `IsMaxEfficient L.linearFeasibleSet L.linearMetaObj XStar`. -/
theorem isMaxEfficient_of_multiStageLinearRgp_negCost
    (hfeas : IsMultiStageLinearRgpFeasible L.negCost ω (-g) XStar δStar φStar)
    (hω : ∀ q, 0 < ω q) (hε : 0 < ε)
    (hmin : IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
      {v | IsMultiStageLinearRgpFeasible L.negCost ω (-g) v.1 v.2.1 v.2.2}
      (XStar, δStar, φStar)) :
    IsMaxEfficient L.linearFeasibleSet L.linearMetaObj XStar :=
  L.negCost_isLinearParetoOptimal_iff.mp
    (isLinearParetoOptimal_of_isMinOn_multiStageLinearRgp hfeas hω hε hmin)

/-- **Maximization Geoffrion proper-efficiency guarantee**: under `∀ q, 0 < ω q` and `0 < ε`, any
optimal solution `(XStar, δStar, φStar)` of the linearized multi-stage RGP LP for `L.negCost`
against `-g` satisfies `IsMaxGeoffrionProperlyEfficient L.linearFeasibleSet L.linearMetaObj XStar`.
-/
theorem isMaxGeoffrionProperlyEfficient_of_linearRgp_negCost
    (hfeas : IsMultiStageLinearRgpFeasible L.negCost ω (-g) XStar δStar φStar)
    (hω : ∀ q, 0 < ω q) (hε : 0 < ε)
    (hmin : IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
      {v | IsMultiStageLinearRgpFeasible L.negCost ω (-g) v.1 v.2.1 v.2.2}
      (XStar, δStar, φStar)) :
    IsMaxGeoffrionProperlyEfficient L.linearFeasibleSet L.linearMetaObj XStar := by
  have hG := isGeoffrionProperlyEfficient_of_multiStageLinearRgp hfeas hω hε hmin
  rw [L.negCost_linearFeasibleSet, show L.negCost.linearMetaObj = -L.linearMetaObj from
    funext fun Y ↦ funext fun q ↦ L.negCost_linearMetaObj Y q] at hG
  exact isMaxGeoffrionProperlyEfficient_iff_neg.mpr hG
end NegCostOpt
end MaximizationReduction

/-! ### Concrete three-stage (`T = 3`, `p = ![2, 2]`, `m = 2`) RGP witness with scenario conflict -/

section ThreeStageWitness

/-- Binary scenario branching counts `p = ![2, 2]` across the two scenario-realization stages of a
three-stage (`T = 3`) decision tree (`4` scenario paths). -/
def threeStageBranchTwo : Fin (3 - 1) → ℕ := ![2, 2]

/-- Every stage of `threeStageBranchTwo` has a nonzero number of scenarios. -/
instance instNeZeroThreeStageBranchTwo (t : Fin (3 - 1)) : NeZero (threeStageBranchTwo t) := by
  fin_cases t <;> exact ⟨by decide⟩

/-- `MetaObjective 2 threeStageBranchTwo` has `8` meta-objectives. -/
theorem card_metaObjective_threeStageBranchTwo :
    Fintype.card (MetaObjective 2 threeStageBranchTwo) = 8 := by
  rw [card_metaObjective, Fin.prod_univ_two]; rfl

/-- Non-degenerate three-stage (`T = 3`, `p = ![2, 2]`, `n = 1`, `m = 2`, `R = fun _ ↦ 1`) linear
program whose stage-`0` and stage-`1` decisions experience opposite signs across scenario branches
`k(1), k(2) ∈ {0, 1}` and whose two objectives `i = 0, 1` trade off exposure against return. -/
def threeStageConflictProgram : LinearMultiStageProgram 3 threeStageBranchTwo 1 2 (fun _ ↦ 1) where
  costCoeff θ hist τ i _ :=
    let base : ℝ :=
      if h2 : θ.val = 2 then
        if τ.val = 0 then (if (hist ⟨0, by omega⟩).val = 0 then 1 else -1)
        else if τ.val = 1 then (if (hist ⟨1, by omega⟩).val = 0 then 1 else -1)
        else 1
      else 0
    if i.val = 0 then base else -base
  constrMat t _ τ _ _ := if τ = Fin.last t.val then 1 else 0
  constrRhs _ _ _ := 2

/-- Aspiration goal vector `g` setting `g (0, π) = 0` and `g (1, π) = -2` on each scenario path. -/
def threeStageAspirationGoal (q : MetaObjective 2 threeStageBranchTwo) : ℝ :=
  if q.1.val = 0 then 0 else -2

/-- Explicit adaptive three-stage policy `XStar` with `x⁰ = 1/4`, `x¹_{k(1)} = 1/4`, and
scenario-specific stage-`2` recourse `x²_{0,0} = 1/2`, `x²_{0,1} = 1`, `x²_{1,0} = 1`,
`x²_{1,1} = 3/2` equalizing net path exposure to `1` across all four scenario paths. -/
noncomputable def threeStageOptPolicy : MultiStagePolicy 3 threeStageBranchTwo 1 where
  init := fun _ ↦ 1 / 4
  recourse t hist := fun _ ↦
    if ht : t.val = 0 then 1 / 4
    else (if (hist ⟨0, by omega⟩).val = 0 then (0 : ℝ) else 1 / 2) +
      (if (hist ⟨1, by omega⟩).val = 0 then 1 / 2 else 1)

private def pathExposure (X : MultiStagePolicy 3 threeStageBranchTwo 1)
    (π : ScenarioPath threeStageBranchTwo) : ℝ :=
  (if (π 0).val = 0 then (1 : ℝ) else -1) * X.init 0 +
    (if (π 1).val = 0 then (1 : ℝ) else -1) * X.recourse 0 (truncatePath π 1 (by omega)) 0 +
    X.recourse 1 (truncatePath π 2 (by omega)) 0

private lemma boxTwo_isLinearFeasible (X : MultiStagePolicy 3 threeStageBranchTwo 1)
    (hi0 : 0 ≤ X.init 0) (hi2 : X.init 0 ≤ 2)
    (hr0 : ∀ t hist, 0 ≤ X.recourse t hist 0) (hr2 : ∀ t hist, X.recourse t hist 0 ≤ 2) :
    threeStageConflictProgram.IsLinearFeasible X := by
  rw [LinearMultiStageProgram.isLinearFeasible_iff]
  refine ⟨fun t hist _ ↦ ?_, fun j ↦ by fin_cases j; exact hi0,
    fun t hist j ↦ by fin_cases j; exact hr0 t hist⟩
  simp only [Fin.sum_univ_one]
  rcases t with ⟨_ | _ | _ | tv, hlt⟩
  · rw [Fin.sum_univ_one, prefixDecisionChain_zero]; dsimp [threeStageConflictProgram]; linarith
  · rw [Fin.sum_univ_two]
    have hlast := congrFun (prefixDecisionChain_last_succ X (0 : Fin 2) hist) 0
    change prefixDecisionChain X hist (Fin.last 1) 0 = X.recourse 0 hist 0 at hlast
    dsimp [threeStageConflictProgram]
    change (if (0 : Fin 2) = Fin.last 1 then (1 : ℝ) else 0) * prefixDecisionChain X hist 0 0 +
      (if (1 : Fin 2) = Fin.last 1 then 1 else 0) * prefixDecisionChain X hist (Fin.last 1) 0 ≤ 2
    rw [hlast]; have hb := hr2 0 hist; norm_num; linarith
  · rw [Fin.sum_univ_three]
    have hlast := congrFun (prefixDecisionChain_last_succ X (1 : Fin 2) hist) 0
    change prefixDecisionChain X hist (Fin.last 2) 0 = X.recourse 1 hist 0 at hlast
    dsimp [threeStageConflictProgram]
    change (if (0 : Fin 3) = Fin.last 2 then (1 : ℝ) else 0) * prefixDecisionChain X hist 0 0 +
      (if (1 : Fin 3) = Fin.last 2 then 1 else 0) * prefixDecisionChain X hist 1 0 +
      (if (2 : Fin 3) = Fin.last 2 then 1 else 0) * prefixDecisionChain X hist (Fin.last 2) 0 ≤ 2
    rw [hlast]; have hb := hr2 1 hist; norm_num; linarith
  · omega

private lemma threeStageConflictProgram_linearMetaObj_eq
    (X : MultiStagePolicy 3 threeStageBranchTwo 1) (i : Fin 2)
    (π : ScenarioPath threeStageBranchTwo) :
    threeStageConflictProgram.linearMetaObj X (i, π) =
      if i.val = 0 then pathExposure X π else -pathExposure X π := by
  rw [LinearMultiStageProgram.linearMetaObj_apply, Fin.sum_univ_three]
  dsimp only [threeStageConflictProgram, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [Fin.sum_univ_one, truncatePath_apply]
  have hm0 : metaDecision X π ⟨0, by omega⟩ 0 = X.init 0 :=
    congrFun (metaDecision_of_val_eq_zero X π (stage := ⟨0, by omega⟩) rfl) 0
  have hm1 : metaDecision X π ⟨1, by omega⟩ 0 = X.recourse 0 (truncatePath π 1 (by omega)) 0 :=
    congrFun (metaDecision_mk_succ X π 0) 0
  have hm2 : metaDecision X π ⟨2, by omega⟩ 0 = X.recourse 1 (truncatePath π 2 (by omega)) 0 :=
    congrFun (metaDecision_mk_succ X π 1) 0
  rw [hm0, hm1, hm2]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceDIte, ↓reduceIte, pathExposure]; norm_num
  · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceDIte, ↓reduceIte, pathExposure]
    norm_num; ring

private lemma pathExposure_threeStageOptPolicy (π : ScenarioPath threeStageBranchTwo) :
    pathExposure threeStageOptPolicy π = 1 := by
  simp only [pathExposure, threeStageOptPolicy, truncatePath_apply, Fin.val_zero, Fin.val_one,
    one_ne_zero, ↓reduceDIte, Fin.zero_eta, Fin.mk_one]
  by_cases h0 : (π 0).val = 0 <;> by_cases h1 : (π 1).val = 0 <;>
    simp only [h0, h1, ↓reduceIte] <;> norm_num

/-- **Cross-scenario and cross-objective conflict**: in `threeStageConflictProgram`, criterion
`i = 0` strictly conflicts across scenario paths `π₀₀ = (0, 0)` and `π₁₀ = (1, 0)`, and no feasible
policy simultaneously minimizes all `8` meta-objectives. -/
theorem threeStageConflictProgram_objectives_conflict :
    let π00 : ScenarioPath threeStageBranchTwo := fun _ ↦ 0
    let π10 : ScenarioPath threeStageBranchTwo := fun t ↦ if t = 0 then 1 else 0
    (¬ ∃ X ∈ threeStageConflictProgram.linearFeasibleSet,
      IsMinOn (fun Y ↦ threeStageConflictProgram.linearMetaObj Y (0, π00))
        threeStageConflictProgram.linearFeasibleSet X ∧
      IsMinOn (fun Y ↦ threeStageConflictProgram.linearMetaObj Y (0, π10))
        threeStageConflictProgram.linearFeasibleSet X) ∧
    (¬ ∃ X ∈ threeStageConflictProgram.linearFeasibleSet,
      ∀ q, IsMinOn (fun Y ↦ threeStageConflictProgram.linearMetaObj Y q)
        threeStageConflictProgram.linearFeasibleSet X) := by
  intro π00 π10
  have h0_feas : threeStageConflictProgram.IsLinearFeasible 0 :=
    boxTwo_isLinearFeasible 0 le_rfl (by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
  let X_two : MultiStagePolicy 3 threeStageBranchTwo 1 := ⟨fun _ ↦ 2, 0⟩
  have h2_feas : threeStageConflictProgram.IsLinearFeasible X_two :=
    boxTwo_isLinearFeasible X_two (by dsimp [X_two]; norm_num) le_rfl (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ by dsimp [X_two]; norm_num)
  have hno_pair : ¬ ∃ X ∈ threeStageConflictProgram.linearFeasibleSet,
      IsMinOn (fun Y ↦ threeStageConflictProgram.linearMetaObj Y (0, π00))
        threeStageConflictProgram.linearFeasibleSet X ∧
      IsMinOn (fun Y ↦ threeStageConflictProgram.linearMetaObj Y (0, π10))
        threeStageConflictProgram.linearFeasibleSet X := by
    rintro ⟨X, hX_mem, hmin00, hmin10⟩
    have hX := threeStageConflictProgram.mem_linearFeasibleSet_iff.mp hX_mem
    have hle00 := isMinOn_iff.mp hmin00 0
      (threeStageConflictProgram.mem_linearFeasibleSet_iff.mpr h0_feas)
    have hle10 := isMinOn_iff.mp hmin10 X_two
      (threeStageConflictProgram.mem_linearFeasibleSet_iff.mpr h2_feas)
    rw [threeStageConflictProgram_linearMetaObj_eq, threeStageConflictProgram_linearMetaObj_eq]
      at hle00 hle10
    have hr1_0 := hX.2.2 0 (truncatePath π00 1 (by omega)) 0
    have hr2_00 := hX.2.2 1 (truncatePath π00 2 (by omega)) 0
    have hr1_1 := hX.2.2 0 (truncatePath π10 1 (by omega)) 0
    have hr2_10 := hX.2.2 1 (truncatePath π10 2 (by omega)) 0
    simp only [Fin.val_zero, ↓reduceIte, pathExposure, π00, π10, X_two,
      MultiStagePolicy.zero_init, MultiStagePolicy.zero_recourse, Pi.zero_apply] at hle00 hle10
    norm_num [threeStageBranchTwo] at hle00 hle10; linarith
  exact ⟨hno_pair, fun ⟨X, hX, hall⟩ ↦ hno_pair ⟨X, hX, hall (0, π00), hall (0, π10)⟩⟩

/-- Linear feasibility of `threeStageOptPolicy` for `threeStageConflictProgram`. -/
theorem threeStageOptPolicy_isLinearFeasible :
    threeStageConflictProgram.IsLinearFeasible threeStageOptPolicy := by
  have hrec : ∀ t hist, 0 ≤ threeStageOptPolicy.recourse t hist 0 ∧
      threeStageOptPolicy.recourse t hist 0 ≤ 2 := fun t hist ↦ by
    dsimp only [threeStageOptPolicy]; fin_cases t
    · norm_num
    · dsimp only [Fin.mk_one, one_ne_zero, ↓reduceDIte]; split_ifs <;> norm_num
  exact boxTwo_isLinearFeasible threeStageOptPolicy (by dsimp [threeStageOptPolicy]; norm_num)
    (by dsimp [threeStageOptPolicy]; norm_num) (fun t hist ↦ (hrec t hist).1)
    (fun t hist ↦ (hrec t hist).2)

private lemma sub_goal_eq (X : MultiStagePolicy 3 threeStageBranchTwo 1) (i : Fin 2)
    (π : ScenarioPath threeStageBranchTwo) :
    threeStageConflictProgram.linearMetaObj X (i, π) - threeStageAspirationGoal (i, π) =
      if i.val = 0 then pathExposure X π else 2 - pathExposure X π := by
  rw [threeStageConflictProgram_linearMetaObj_eq]; dsimp only [threeStageAspirationGoal]
  fin_cases i <;> simp only [one_ne_zero, ↓reduceIte] <;> ring

private lemma achievementObj_threeStageOptPolicy :
    achievementObj (fun _ ↦ 1) threeStageAspirationGoal
      threeStageConflictProgram.linearMetaObj threeStageOptPolicy = 1 := by
  refine le_antisymm (achievementObj_le_iff.mpr fun ⟨i, π⟩ ↦ ?_) ?_
  · rw [one_mul, sub_goal_eq, pathExposure_threeStageOptPolicy]; split_ifs <;> norm_num
  · let π0 : ScenarioPath threeStageBranchTwo := fun _ ↦ 0
    have hle := le_achievementObj (fun _ ↦ (1 : ℝ)) threeStageAspirationGoal
      threeStageConflictProgram.linearMetaObj threeStageOptPolicy (0, π0)
    rw [one_mul, sub_goal_eq, pathExposure_threeStageOptPolicy] at hle; simpa using hle

/-- Epigraph LP feasibility of `(threeStageOptPolicy, fun _ ↦ 1, 1)` for
`threeStageConflictProgram` under unit weights `ω = 1` and `threeStageAspirationGoal`. -/
theorem threeStageOptPolicy_isMultiStageLinearRgpFeasible :
    IsMultiStageLinearRgpFeasible threeStageConflictProgram (fun _ ↦ 1)
      threeStageAspirationGoal threeStageOptPolicy (fun _ ↦ 1) 1 := by
  have hcan := isMultiStageLinearRgpFeasible_canonical (ω := fun _ ↦ (1 : ℝ))
    threeStageAspirationGoal threeStageOptPolicy_isLinearFeasible
  have hδ : (fun q ↦ threeStageConflictProgram.linearMetaObj threeStageOptPolicy q -
      threeStageAspirationGoal q) = fun _ ↦ 1 := by
    ext ⟨i, π⟩; rw [sub_goal_eq, pathExposure_threeStageOptPolicy]; split_ifs <;> norm_num
  rwa [hδ, achievementObj_threeStageOptPolicy] at hcan

/-- Global optimality of `(threeStageOptPolicy, fun _ ↦ 1, 1)` for `multiStageLinearRgpObj` over
the linearized multi-stage RGP LP of `threeStageConflictProgram` for every `ε : ℝ`. -/
theorem threeStageOptPolicy_isMinOn_multiStageLinearRgpObj (ε : ℝ) :
    IsMinOn (fun v ↦ multiStageLinearRgpObj (fun _ ↦ 1) ε v.2.1 v.2.2)
      {v | IsMultiStageLinearRgpFeasible threeStageConflictProgram (fun _ ↦ 1)
        threeStageAspirationGoal v.1 v.2.1 v.2.2} (threeStageOptPolicy, fun _ ↦ 1, 1) := by
  have hsum_const : ∀ X : MultiStagePolicy 3 threeStageBranchTwo 1,
      (∑ q : MetaObjective 2 threeStageBranchTwo, (1 : ℝ) *
        (threeStageConflictProgram.linearMetaObj X q - threeStageAspirationGoal q)) = 8 := by
    intro X; rw [sum_metaObjective_eq_sum_scenarioPath]
    have hpath : ∀ π : ScenarioPath threeStageBranchTwo,
        (∑ i : Fin 2, (1 : ℝ) *
          (threeStageConflictProgram.linearMetaObj X (i, π) - threeStageAspirationGoal (i, π))) =
          2 := fun π ↦ by
      rw [Fin.sum_univ_two, one_mul, one_mul, sub_goal_eq, sub_goal_eq]
      simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl fun π _ ↦ hpath π, Finset.sum_const, Finset.card_univ,
      card_scenarioPath, Fin.prod_univ_two]
    dsimp [threeStageBranchTwo]; norm_num
  have hmin_rgp : IsMinOn (rgpObj (fun _ ↦ 1) threeStageAspirationGoal ε
      threeStageConflictProgram.linearMetaObj)
      threeStageConflictProgram.linearFeasibleSet threeStageOptPolicy := by
    refine isMinOn_iff.mpr fun X _ ↦ ?_
    rw [rgpObj_apply, rgpObj_apply, achievementObj_threeStageOptPolicy, hsum_const, hsum_const]
    let π0 : ScenarioPath threeStageBranchTwo := fun _ ↦ 0
    have h0 := le_achievementObj (fun _ ↦ (1 : ℝ)) threeStageAspirationGoal
      threeStageConflictProgram.linearMetaObj X (0, π0)
    have h1 := le_achievementObj (fun _ ↦ (1 : ℝ)) threeStageAspirationGoal
      threeStageConflictProgram.linearMetaObj X (1, π0)
    rw [one_mul, sub_goal_eq] at h0 h1
    simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] at h0 h1; linarith
  exact (isMultiStageLinearRgpFeasible_and_isMinOn_iff.mpr
    ⟨threeStageConflictProgram.mem_linearFeasibleSet_iff.mpr threeStageOptPolicy_isLinearFeasible,
      hmin_rgp, fun ⟨i, π⟩ ↦ by
        rw [sub_goal_eq, pathExposure_threeStageOptPolicy]; split_ifs <;> norm_num,
      achievementObj_threeStageOptPolicy.symm⟩).2

/-- `threeStageOptPolicy` is Pareto optimal (`IsLinearParetoOptimal`) for
`threeStageConflictProgram`. -/
theorem threeStageOptPolicy_isLinearParetoOptimal :
    threeStageConflictProgram.IsLinearParetoOptimal threeStageOptPolicy :=
  isLinearParetoOptimal_of_isMinOn_multiStageLinearRgp
    threeStageOptPolicy_isMultiStageLinearRgpFeasible (fun _ ↦ zero_lt_one)
    (by norm_num : (0 : ℝ) < 1 / 10) (threeStageOptPolicy_isMinOn_multiStageLinearRgpObj (1 / 10))

/-- `threeStageOptPolicy` is Geoffrion properly efficient for `threeStageConflictProgram`. -/
theorem threeStageOptPolicy_isGeoffrionProperlyEfficient :
    IsGeoffrionProperlyEfficient threeStageConflictProgram.linearFeasibleSet
      threeStageConflictProgram.linearMetaObj threeStageOptPolicy :=
  isGeoffrionProperlyEfficient_of_multiStageLinearRgp
    threeStageOptPolicy_isMultiStageLinearRgpFeasible (fun _ ↦ zero_lt_one)
    (by norm_num : (0 : ℝ) < 1 / 10) (threeStageOptPolicy_isMinOn_multiStageLinearRgpObj (1 / 10))

/-- Bundled three-stage (`T = 3`, `p = ![2, 2]`, `m = 2`, `8` meta-objectives) witness exhibiting
genuine objective conflict and an explicit optimal linearized RGP LP solution `(XStar, δStar,
φStar)` that is both `IsLinearParetoOptimal` and `IsGeoffrionProperlyEfficient`. -/
theorem exists_threeStage_linearRgp_paretoOptimal_witness :
    ∃ (L : LinearMultiStageProgram 3 threeStageBranchTwo 1 2 (fun _ ↦ 1))
      (ω g : MetaObjective 2 threeStageBranchTwo → ℝ) (ε : ℝ)
      (XStar : MultiStagePolicy 3 threeStageBranchTwo 1)
      (δStar : MetaObjective 2 threeStageBranchTwo → ℝ) (φStar : ℝ),
      Fintype.card (MetaObjective 2 threeStageBranchTwo) = 8 ∧ (∀ q, 0 < ω q) ∧ 0 < ε ∧
      (¬ ∃ X ∈ L.linearFeasibleSet,
        ∀ q, IsMinOn (fun Y ↦ L.linearMetaObj Y q) L.linearFeasibleSet X) ∧
      IsMultiStageLinearRgpFeasible L ω g XStar δStar φStar ∧
      IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
        {v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} (XStar, δStar, φStar) ∧
      L.IsLinearParetoOptimal XStar ∧
      IsGeoffrionProperlyEfficient L.linearFeasibleSet L.linearMetaObj XStar :=
  ⟨threeStageConflictProgram, fun _ ↦ 1, threeStageAspirationGoal, 1 / 10,
    threeStageOptPolicy, fun _ ↦ 1, 1, card_metaObjective_threeStageBranchTwo,
    fun _ ↦ zero_lt_one, by norm_num, threeStageConflictProgram_objectives_conflict.2,
    threeStageOptPolicy_isMultiStageLinearRgpFeasible,
    threeStageOptPolicy_isMinOn_multiStageLinearRgpObj (1 / 10),
    threeStageOptPolicy_isLinearParetoOptimal,
    threeStageOptPolicy_isGeoffrionProperlyEfficient⟩

end ThreeStageWitness

/-! ### Counterexample for nonnegative weights with zero coordinate (`main.tex` line 436) -/

section WeightPositivityCounterexample

private def zeroWeightBranch : Fin (3 - 1) → ℕ := fun _ ↦ 1

private instance instNeZeroZeroWeightBranch (t : Fin (3 - 1)) : NeZero (zeroWeightBranch t) :=
  ⟨Nat.one_ne_zero⟩

private def zeroWeightTestProgram : LinearMultiStageProgram 3 zeroWeightBranch 1 2 (fun _ ↦ 1) where
  costCoeff θ _ τ i _ :=
    if θ.val = 0 ∧ τ.val = 0 ∧ i.val = 0 then 1
    else if θ.val = 1 ∧ τ.val = 1 ∧ i.val = 1 then 1
    else 0
  constrMat t _ τ _ _ := if τ.val = t.val then -1 else 0
  constrRhs _ _ _ := -1

private lemma zeroWeightTestProgram_isLinearFeasible_iff
    (X : MultiStagePolicy 3 zeroWeightBranch 1) :
    zeroWeightTestProgram.IsLinearFeasible X ↔
      1 ≤ X.init 0 ∧ (∀ hist, 1 ≤ X.recourse 0 hist 0) ∧
        (∀ hist, 1 ≤ X.recourse 1 hist 0) := by
  rw [LinearMultiStageProgram.isLinearFeasible_iff]
  constructor
  · rintro ⟨hc, -, -⟩
    refine ⟨?_, fun hist ↦ ?_, fun hist ↦ ?_⟩
    · have h0 := hc 0 (fun s ↦ s.elim0) 0
      erw [Fin.sum_univ_one, Fin.sum_univ_one, prefixDecisionChain_zero] at h0
      dsimp only [zeroWeightTestProgram] at h0; norm_num at h0; exact h0
    · have h1 := hc 1 hist 0
      erw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one] at h1
      have hl : prefixDecisionChain X hist 1 0 = X.recourse 0 hist 0 :=
        congrFun (prefixDecisionChain_last_succ X 0 hist) 0
      dsimp only [zeroWeightTestProgram] at h1; norm_num at h1; linarith
    · have h2 := hc 2 hist 0
      erw [Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one] at h2
      have hl : prefixDecisionChain X hist 2 0 = X.recourse 1 hist 0 :=
        congrFun (prefixDecisionChain_last_succ X 1 hist) 0
      dsimp only [zeroWeightTestProgram] at h2; norm_num at h2; linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun t hist _ ↦ ?_, fun j ↦ ?_, fun t hist j ↦ ?_⟩
    · rcases t with ⟨_ | _ | _ | tv, hlt⟩
      · erw [Fin.sum_univ_one, Fin.sum_univ_one, prefixDecisionChain_zero]
        dsimp only [zeroWeightTestProgram]; norm_num; exact h0
      · erw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
        have hl : prefixDecisionChain X hist 1 0 = X.recourse 0 hist 0 :=
          congrFun (prefixDecisionChain_last_succ X 0 hist) 0
        dsimp only [zeroWeightTestProgram]; norm_num; linarith [h1 hist]
      · erw [Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
        have hl : prefixDecisionChain X hist 2 0 = X.recourse 1 hist 0 :=
          congrFun (prefixDecisionChain_last_succ X 1 hist) 0
        dsimp only [zeroWeightTestProgram]; norm_num; linarith [h2 hist]
      · omega
    · rw [Fin.eq_zero j]; linarith
    · rw [Fin.eq_zero j]; fin_cases t
      · exact (by linarith [h1 hist] : 0 ≤ X.recourse 0 hist 0)
      · exact (by linarith [h2 hist] : 0 ≤ X.recourse 1 hist 0)

private lemma zeroWeightTestProgram_linearMetaObj_eq (X : MultiStagePolicy 3 zeroWeightBranch 1)
    (i : Fin 2) (π : ScenarioPath zeroWeightBranch) :
    zeroWeightTestProgram.linearMetaObj X (i, π) =
      if i = 0 then X.init 0 else X.recourse 0 (truncatePath π 1 (by decide)) 0 := by
  rw [LinearMultiStageProgram.linearMetaObj_apply]
  erw [Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [zeroWeightTestProgram, Fin.sum_univ_one]
  have hm0 : metaDecision X π 0 0 = X.init 0 :=
    congrFun (metaDecision_of_val_eq_zero X π rfl) 0
  have hm1 : metaDecision X π 1 0 = X.recourse 0 (truncatePath π 1 (by decide)) 0 :=
    congrFun (metaDecision_mk_succ X π 0) 0
  fin_cases i
  · erw [hm0]; norm_num [Fin.zero_eta]
  · erw [hm1]; norm_num [Fin.mk_one]

/-- Counterexample showing that allowing zero coordinates in `ω ≥ 0` (`\label{eq:lrpg}`,
`main.tex` line 436) guarantees only weak Pareto efficiency rather than strict Pareto optimality:
minimizing `multiStageLinearRgpObj ω 1` with `ω (0, _) = 1` and `ω (1, _) = 0` admits an LP
minimizer `XBad` that is weakly efficient yet strictly dominated by another feasible policy. -/
theorem exists_multiStageLinearRgp_zero_weight_not_isLinearParetoOptimal :
    ∃ (p : Fin (3 - 1) → ℕ) (_ : ∀ t, NeZero (p t))
      (L : LinearMultiStageProgram 3 p 1 2 (fun _ ↦ 1))
      (ω g : MetaObjective 2 p → ℝ) (ε : ℝ) (XBad : MultiStagePolicy 3 p 1)
      (δBad : MetaObjective 2 p → ℝ) (φBad : ℝ),
      (∀ q, 0 ≤ ω q) ∧ (∃ q₀, 0 < ω q₀) ∧ 0 < ε ∧
      IsMultiStageLinearRgpFeasible L ω g XBad δBad φBad ∧
      IsMinOn (fun v ↦ multiStageLinearRgpObj ω ε v.2.1 v.2.2)
        {v | IsMultiStageLinearRgpFeasible L ω g v.1 v.2.1 v.2.2} (XBad, δBad, φBad) ∧
      IsWeaklyEfficient L.linearFeasibleSet L.linearMetaObj XBad ∧
      ¬ L.IsLinearParetoOptimal XBad := by
  let ω : MetaObjective 2 zeroWeightBranch → ℝ := fun q ↦ if q.1 = 0 then 1 else 0
  let g : MetaObjective 2 zeroWeightBranch → ℝ := fun _ ↦ 1
  let XBad : MultiStagePolicy 3 zeroWeightBranch 1 :=
    ⟨fun _ ↦ 1, fun t _ _ ↦ if t = 0 then 2 else 1⟩
  let XGood : MultiStagePolicy 3 zeroWeightBranch 1 := ⟨fun _ ↦ 1, fun _ _ _ ↦ 1⟩
  let δBad : MetaObjective 2 zeroWeightBranch → ℝ := fun q ↦ if q.1 = 0 then 0 else 1
  let π0 : ScenarioPath zeroWeightBranch := fun _ ↦ 0
  have huniq : ∀ π : ScenarioPath zeroWeightBranch, π = π0 := fun π ↦ funext fun t ↦ Fin.ext
    (by have h1 := (π t).isLt; dsimp [zeroWeightBranch] at h1; dsimp [π0]; omega)
  have hBad_feas : zeroWeightTestProgram.IsLinearFeasible XBad :=
    (zeroWeightTestProgram_isLinearFeasible_iff XBad).mpr
      ⟨le_rfl, fun _ ↦ by norm_num [XBad], fun _ ↦ by norm_num [XBad]⟩
  have hGood_feas : zeroWeightTestProgram.IsLinearFeasible XGood :=
    (zeroWeightTestProgram_isLinearFeasible_iff XGood).mpr
      ⟨le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hfeas : IsMultiStageLinearRgpFeasible zeroWeightTestProgram ω g XBad δBad 0 := by
    refine ⟨fun ⟨i, π⟩ ↦ ?_, fun ⟨i, π⟩ ↦ ?_, hBad_feas⟩
    · fin_cases i <;> norm_num [ω, δBad]
    · rw [zeroWeightTestProgram_linearMetaObj_eq]; fin_cases i <;> norm_num [XBad, δBad, g]
  have hmin : IsMinOn (fun v ↦ multiStageLinearRgpObj ω 1 v.2.1 v.2.2)
      {v | IsMultiStageLinearRgpFeasible zeroWeightTestProgram ω g v.1 v.2.1 v.2.2}
      (XBad, δBad, 0) := by
    refine isMinOn_iff.mpr fun ⟨X, δ, φ⟩ ⟨hφ, hδ, hX⟩ ↦ ?_
    have hX' := (zeroWeightTestProgram_isLinearFeasible_iff X).mp hX
    have hδ0 : δ (0, π0) = X.init 0 - 1 := by
      have h := hδ (0, π0); rw [zeroWeightTestProgram_linearMetaObj_eq] at h
      dsimp only [g] at h; norm_num at h; linarith
    have hφ0 : X.init 0 - 1 ≤ φ := by have h := hφ (0, π0); simpa [ω, hδ0] using h
    have hsum_eq : ∑ q : MetaObjective 2 zeroWeightBranch, ω q * δ q = X.init 0 - 1 := by
      rw [sum_metaObjective_eq_sum_scenarioPath, Finset.sum_eq_single π0
        (fun π _ hne ↦ absurd (huniq π) hne) (fun h ↦ absurd (Finset.mem_univ π0) h)]
      simp only [Fin.sum_univ_two, ω, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, zero_mul,
        add_zero, hδ0]
    have hsum_bad : ∑ q : MetaObjective 2 zeroWeightBranch, ω q * δBad q = 0 := by
      rw [sum_metaObjective_eq_sum_scenarioPath, Finset.sum_eq_single π0
        (fun π _ hne ↦ absurd (huniq π) hne) (fun h ↦ absurd (Finset.mem_univ π0) h)]
      simp [ω, δBad, Fin.sum_univ_two]
    dsimp only; rw [multiStageLinearRgpObj_apply, multiStageLinearRgpObj_apply, hsum_bad, hsum_eq]
    linarith [hX'.1]
  have hnot : ¬ zeroWeightTestProgram.IsLinearParetoOptimal XBad := by
    intro hpar
    refine (zeroWeightTestProgram.isLinearParetoOptimal_iff.mp hpar).2 XGood
      (zeroWeightTestProgram.mem_linearFeasibleSet_iff.mpr hGood_feas) (Pi.lt_def.mpr ⟨?_, ?_⟩)
    · rintro ⟨i, π⟩
      rw [zeroWeightTestProgram_linearMetaObj_eq, zeroWeightTestProgram_linearMetaObj_eq]
      fin_cases i <;> norm_num [XGood, XBad]
    · refine ⟨(1, π0), ?_⟩
      rw [zeroWeightTestProgram_linearMetaObj_eq, zeroWeightTestProgram_linearMetaObj_eq]
      norm_num [XGood, XBad]
  exact ⟨zeroWeightBranch, instNeZeroZeroWeightBranch, zeroWeightTestProgram, ω, g, 1, XBad,
    δBad, 0, fun q ↦ by dsimp only [ω]; split_ifs <;> norm_num, ⟨(0, π0), by norm_num [ω]⟩,
    zero_lt_one, hfeas, hmin, isWeaklyEfficient_of_isMinOn_multiStageLinearRgp hfeas
      (fun q ↦ by dsimp only [ω]; split_ifs <;> norm_num) ⟨(0, π0), by norm_num [ω]⟩
      zero_lt_one hmin, hnot⟩

end WeightPositivityCounterexample

end Papers.arxiv_2312_11745
