module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Nurkanović, Jonathan Frey, Anton
   Pozharskiy, Moritz Diehl, "Finite Elements with Switch Detection for Direct Optimal Control
   of Nonsmooth Systems with Set-Valued Step Functions", arXiv:2303.18066,
   https://arxiv.org/abs/2303.18066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Complementarity.FischerBurmeister
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Filippov Systems via Set-Valued Step Functions and Equivalent DCS

This module formalizes Sections I and II of Armin Nurkanović, Jonathan Frey, Anton Pozharskiy,
and Moritz Diehl, *"Finite Elements with Switch Detection for Direct Optimal Control of Nonsmooth
Systems with Set-Valued Step Functions"* (`arXiv:2303.18066v2`), under standard Lean axioms:

1. **Set-valued step functions and nonsmooth optimal control (`\label{eq:ocp}`,
   `\label{eq:step_function}`)**: scalar and vector set-valued Heaviside step maps
   `stepFun` and `vecStepFun`, convexity and nonemptiness, and feasibility `IsStepOCPFeasible`
   for optimal control problems governed by Aizerman–Pyatnitskii differential inclusions.
2. **Parametric LP and KKT characterization (`\label{eq:step_parametric_lp}`,
   `\label{eq:step_parametric_lp_kkt}`, `\label{eq:step_continuity_lambda}`)**: equivalence of
   `vecStepFun y` with optimal solutions `IsParametricLPMin` of `min_{0 ≤ α ≤ 1} -yᵀ α`,
   KKT equivalence `IsStepKKT` via `Complementarity.IsNCPSolution`, closed-form multiplier
   uniqueness `λᵖ = max(y, 0)` and `λⁿ = -min(y, 0)`, and continuity along trajectories.
3. **Sign-matrix piecewise-smooth systems (`\label{ex:filippv_set}`, `\label{lem:dieci}`,
   Proposition 2)**: sign matrices `IsValidSignMatrix`, regions `pssRegion`, multi-affine
   convex multipliers `stepMultiplier`, Dieci's sign-product identity
   `sum_sign_products_eq_two_pow`, complete binary sign-tree partitions
   `IsCompleteSignPartition`, partition of unity `sum_stepMultiplier_eq_one`, inclusion
   `stepFilippovSet_subset_filippovSet`, codimension-1 equality
   `filippovSet_eq_stepFilippovSet_of_atMostOneZero`, and full-space equality in Example 1
   (`filippovSet_eq_stepFilippovSet_example1`).
4. **Equivalent Dynamic Complementarity System, nonsmooth DAE, and Boolean algebra
   (`\label{eq:step_dcs}`, `\label{eq:dcs_step_2}`, `\label{tab:step_summary}`)**: algebraic DCS
   equivalence `isStepDCSAlg_iff_mem_stepFilippovSet`, Fischer–Burmeister DAE equivalence
   `isStepDAEAlg_iff_isStepDCSAlg` via `Complementarity.fischerBurmeisterVec`, and the
   elementary set-operation multiplier formulas of Table I (`table1_inter`, `table1_compl`,
   `table1_union_general`, `table1_union_of_disjoint`, `table1_sdiff_general`,
   `table1_sdiff_of_subset`).

## Main declarations

- Step functions and OCP: `stepFun`, `vecStepFun`, `mem_stepFun_iff`, `stepFun_nonempty`,
  `convex_stepFun`, `IsStepOCPFeasible`.
- Parametric LP & KKT: `IsParametricLPMin`, `mem_vecStepFun_iff_isParametricLPMin`, `IsStepKKT`,
  `mem_vecStepFun_iff_exists_isStepKKT`, `isStepKKT_multipliers_eq`,
  `continuousOn_stepKKT_multipliers`.
- Sign-matrix PSS & Filippov sets: `IsValidSignMatrix`, `activeSwitchIndices`, `pssRegion`,
  `stepMultiplier`, `filippovSet`, `stepFilippovSet`, `sum_sign_products_eq_two_pow`,
  `IsCompleteSignPartition`, `sum_stepMultiplier_eq_one`, `stepFilippovSet_subset_filippovSet`,
  `filippovSet_eq_stepFilippovSet_of_atMostOneZero`, `example1SignMatrix`,
  `isCompleteSignPartition_example1`, `filippovSet_eq_stepFilippovSet_example1`.
- DCS, DAE & Table I: `IsStepDCSAlg`, `isStepDCSAlg_iff_mem_stepFilippovSet`, `IsStepDAEAlg`,
  `isStepDAEAlg_iff_isStepDCSAlg`, `table1_inter`, `table1_compl`, `table1_union_general`,
  `table1_union_of_disjoint`, `table1_sdiff_general`, `table1_sdiff_of_subset`.

## Source correspondence

- `cdc2023_fesd_step.tex` (`arXiv:2303.18066v2`):
  - Section I, `\label{eq:ocp}`: `IsStepOCPFeasible`.
  - Section I, `\label{eq:step_function}`: `stepFun`, `vecStepFun`, `mem_stepFun_iff`,
    `mem_stepFun_of_pos`, `mem_stepFun_of_neg`, `mem_stepFun_zero`, `stepFun_nonempty`,
    `convex_stepFun`, `mem_vecStepFun_iff`, `vecStepFun_nonempty`, `convex_vecStepFun`.
  - Section II.A, `\label{eq:filippov_di_with_multiplers}`–`\label{eq:step_set}`:
    `filippovSet`, `IsValidSignMatrix`, `activeSwitchIndices`, `pssRegion`, `stepMultiplier`,
    `stepFilippovSet`.
  - Section II.A, Example 1 (`\label{ex:filippv_set}`): `example1SignMatrix`,
    `isCompleteSignPartition_example1`, `stepMultiplier_example1_zero`,
    `stepMultiplier_example1_one`, `stepMultiplier_example1_two`, `sum_stepMultiplier_example1`,
    `filippovSet_eq_stepFilippovSet_example1`.
  - Section II.A, Lemma 1 (`\label{lem:dieci}`): `sum_sign_products_eq_two_pow`.
  - Section II.A, Proposition 2: `IsCompleteSignPartition`, `stepMultiplier_nonneg`,
    `stepMultiplier_le_one`, `sum_stepMultiplier_eq_one`, `stepFilippovSet_subset_filippovSet`,
    `filippovSet_eq_stepFilippovSet_of_atMostOneZero`.
  - Section II.B, `\label{eq:step_parametric_lp}`, `\label{eq:step_parametric_lp_kkt}`,
    `\label{eq:step_continuity_lambda}`: `IsParametricLPMin`,
    `mem_vecStepFun_iff_isParametricLPMin`, `IsStepKKT`, `mem_vecStepFun_iff_exists_isStepKKT`,
    `isStepKKT_multipliers_eq`, `continuousOn_stepKKT_multipliers`.
  - Section II.B, `\label{eq:step_dcs}`, `\label{eq:dcs_step_2}`: `IsStepDCSAlg`,
    `isStepDCSAlg_iff_mem_stepFilippovSet`, `IsStepDAEAlg`, `isStepDAEAlg_iff_isStepDCSAlg`.
  - Section II.B, Table I (`\label{tab:step_summary}`): `table1_inter`, `table1_compl`,
    `table1_union_general`, `table1_union_of_disjoint`, `table1_sdiff_general`,
    `table1_sdiff_of_subset`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators Topology MeasureTheory

namespace Papers.arxiv_2303_18066

/-! ### Section 1: Set-valued step functions and nonsmooth optimal control -/

section StepFunction

/-- Scalar set-valued step function `\gamma : \R \to \mathcal{P}(\R)`
(`\label{eq:step_function}`): `{1}` if `0 < y`, `{0}` if `y < 0`, and `Set.Icc 0 1` if `y = 0`. -/
noncomputable def stepFun (y : ℝ) : Set ℝ :=
  if 0 < y then {1} else if y < 0 then {0} else Set.Icc 0 1

/-- Definitional expansion of `stepFun`. -/
theorem stepFun_def (y : ℝ) :
    stepFun y = if 0 < y then {1} else if y < 0 then {0} else Set.Icc 0 1 :=
  rfl

/-- Evaluation of `stepFun` at positive arguments. -/
theorem stepFun_of_pos {y : ℝ} (hy : 0 < y) : stepFun y = {1} := by
  simp [stepFun, hy]

/-- Evaluation of `stepFun` at negative arguments. -/
theorem stepFun_of_neg {y : ℝ} (hy : y < 0) : stepFun y = {0} := by
  simp [stepFun, hy.not_gt, hy]

/-- Evaluation of `stepFun` at zero. -/
theorem stepFun_zero : stepFun 0 = Set.Icc 0 1 := by
  simp [stepFun]

/-- Membership in `stepFun y` for `0 < y`. -/
@[simp]
theorem mem_stepFun_of_pos {y α : ℝ} (hy : 0 < y) : α ∈ stepFun y ↔ α = 1 := by
  rw [stepFun_of_pos hy, Set.mem_singleton_iff]

/-- Membership in `stepFun y` for `y < 0`. -/
@[simp]
theorem mem_stepFun_of_neg {y α : ℝ} (hy : y < 0) : α ∈ stepFun y ↔ α = 0 := by
  rw [stepFun_of_neg hy, Set.mem_singleton_iff]

/-- Membership in `stepFun 0`. -/
@[simp]
theorem mem_stepFun_zero {α : ℝ} : α ∈ stepFun 0 ↔ 0 ≤ α ∧ α ≤ 1 := by
  rw [stepFun_zero, Set.mem_Icc]

/-- Unified characterization of membership in `stepFun y`. -/
theorem mem_stepFun_iff {y α : ℝ} :
    α ∈ stepFun y ↔ 0 ≤ α ∧ α ≤ 1 ∧ (0 < y → α = 1) ∧ (y < 0 → α = 0) := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · simp only [mem_stepFun_of_neg hy_neg, hy_neg.not_gt, IsEmpty.forall_iff, hy_neg,
      forall_true_left, true_and]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, h⟩, fun h ↦ h.2.2⟩
  · simp
  · simp only [mem_stepFun_of_pos hy_pos, hy_pos, forall_true_left, hy_pos.not_gt,
      IsEmpty.forall_iff, and_true]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, h⟩, fun h ↦ h.2.2⟩

/-- Every value of `stepFun y` lies in `[0, 1]`. -/
theorem stepFun_subset_Icc (y : ℝ) : stepFun y ⊆ Set.Icc 0 1 := fun _ hα ↦
  ⟨(mem_stepFun_iff.mp hα).1, (mem_stepFun_iff.mp hα).2.1⟩

/-- `stepFun y` is nonempty for every `y : ℝ`. -/
theorem stepFun_nonempty (y : ℝ) : (stepFun y).Nonempty := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · exact ⟨0, (mem_stepFun_of_neg hy_neg).mpr rfl⟩
  · exact ⟨0, mem_stepFun_zero.mpr ⟨le_rfl, zero_le_one⟩⟩
  · exact ⟨1, (mem_stepFun_of_pos hy_pos).mpr rfl⟩

/-- `stepFun y` is convex for every `y : ℝ`. -/
theorem convex_stepFun (y : ℝ) : Convex ℝ (stepFun y) := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · rw [stepFun_of_neg hy_neg]; exact convex_singleton 0
  · rw [stepFun_zero]; exact convex_Icc 0 1
  · rw [stepFun_of_pos hy_pos]; exact convex_singleton 1

/-- Vector-valued set-valued step function `\Gamma(y) = (\gamma(y_1), \dots, \gamma(y_{n_c}))`
(`\label{eq:step_function}`). -/
def vecStepFun {n_c : ℕ} (y : Fin n_c → ℝ) : Set (Fin n_c → ℝ) :=
  {α | ∀ j, α j ∈ stepFun (y j)}

/-- Definitional expansion of `vecStepFun`. -/
theorem vecStepFun_def {n_c : ℕ} (y : Fin n_c → ℝ) :
    vecStepFun y = {α | ∀ j, α j ∈ stepFun (y j)} :=
  rfl

/-- Coordinatewise characterization of membership in `vecStepFun y`. -/
@[simp, grind =]
theorem mem_vecStepFun_iff {n_c : ℕ} {y α : Fin n_c → ℝ} :
    α ∈ vecStepFun y ↔ ∀ j, α j ∈ stepFun (y j) :=
  Iff.rfl

/-- Every selection in `vecStepFun y` lies in the unit hypercube `[0, 1]^{n_c}`. -/
theorem vecStepFun_subset_Icc {n_c : ℕ} (y : Fin n_c → ℝ) :
    vecStepFun y ⊆ {α | ∀ j, α j ∈ Set.Icc 0 1} := fun _ hα j ↦
  stepFun_subset_Icc (y j) (hα j)

/-- `vecStepFun y` is nonempty for every `y : Fin n_c → ℝ`. -/
theorem vecStepFun_nonempty {n_c : ℕ} (y : Fin n_c → ℝ) : (vecStepFun y).Nonempty :=
  ⟨fun j ↦ (stepFun_nonempty (y j)).choose, fun j ↦ (stepFun_nonempty (y j)).choose_spec⟩

/-- `vecStepFun y` is convex for every `y : Fin n_c → ℝ`. -/
theorem convex_vecStepFun {n_c : ℕ} (y : Fin n_c → ℝ) : Convex ℝ (vecStepFun y) :=
  fun _ hα₁ _ hα₂ _ _ ha hb hsum j ↦ convex_stepFun (y j) (hα₁ j) (hα₂ j) ha hb hsum

/-- Feasibility of a continuous state-control trajectory `(x, u)` for the nonsmooth optimal
control problem `\label{eq:ocp}` on `[0, T]` with initial value `s₀`, switching map `c`,
differential inclusion right-hand side `F` holding for Lebesgue-almost every `t ∈ [0, T]`
(Eq. 1c), path constraints `gp ≤ 0`, and terminal constraints `gt ≤ 0`. -/
def IsStepOCPFeasible {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n_c n_p n_t : ℕ} (T : ℝ) (s₀ : E) (c : E → (Fin n_c → ℝ))
    (F : E → U → (Fin n_c → ℝ) → Set E) (gp : E → U → (Fin n_p → ℝ))
    (gt : E → (Fin n_t → ℝ)) (x : ℝ → E) (u : ℝ → U) : Prop :=
  x 0 = s₀ ∧
    ContinuousOn x (Set.Icc 0 T) ∧
    (∃ dx : ℝ → E, ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.Icc 0 T →
      HasDerivAt x (dx t) t ∧ ∃ α ∈ vecStepFun (c (x t)), dx t ∈ F (x t) (u t) α) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ p, gp (x t) (u t) p ≤ 0) ∧
    (∀ q, gt (x T) q ≤ 0)

end StepFunction

/-! ### Section 2: Parametric LP and KKT characterization -/

section ParametricLP

/-- Optimality predicate for the parametric linear program (`\label{eq:step_parametric_lp}`):
`α ∈ arg min_{0 ≤ α' ≤ 1} -yᵀ α'`. -/
def IsParametricLPMin {n_c : ℕ} (y α : Fin n_c → ℝ) : Prop :=
  (∀ j, 0 ≤ α j ∧ α j ≤ 1) ∧
    ∀ α' : Fin n_c → ℝ, (∀ j, 0 ≤ α' j ∧ α' j ≤ 1) → -(∑ j, y j * α j) ≤ -(∑ j, y j * α' j)

/-- Definitional expansion of `IsParametricLPMin`. -/
theorem isParametricLPMin_def {n_c : ℕ} (y α : Fin n_c → ℝ) :
    IsParametricLPMin y α ↔
      (∀ j, 0 ≤ α j ∧ α j ≤ 1) ∧
        ∀ α' : Fin n_c → ℝ, (∀ j, 0 ≤ α' j ∧ α' j ≤ 1) → -(∑ j, y j * α j) ≤ -(∑ j, y j * α' j) :=
  Iff.rfl

/-- Equivalence (`\label{eq:step_parametric_lp}`) between `α ∈ vecStepFun y` and optimality of `α`
in the parametric box linear program `min_{0 ≤ α' ≤ 1} -yᵀ α'`. -/
theorem mem_vecStepFun_iff_isParametricLPMin {n_c : ℕ} {y α : Fin n_c → ℝ} :
    α ∈ vecStepFun y ↔ IsParametricLPMin y α := by
  classical
  rw [mem_vecStepFun_iff, isParametricLPMin_def]
  constructor
  · intro hα
    refine ⟨fun j ↦ ⟨(mem_stepFun_iff.mp (hα j)).1, (mem_stepFun_iff.mp (hα j)).2.1⟩, ?_⟩
    intro α' hα'
    rw [neg_le_neg_iff]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases lt_trichotomy (y j) 0 with hy_neg | hy_zero | hy_pos
    · rw [(mem_stepFun_of_neg hy_neg).mp (hα j), mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hy_neg.le (hα' j).1
    · simp [hy_zero]
    · rw [(mem_stepFun_of_pos hy_pos).mp (hα j), mul_one]
      calc
        y j * α' j ≤ y j * 1 := mul_le_mul_of_nonneg_left (hα' j).2 hy_pos.le
        _ = y j := mul_one _
  · rintro ⟨hα_box, hmin⟩ j
    rw [mem_stepFun_iff]
    refine ⟨(hα_box j).1, (hα_box j).2, fun hy_pos ↦ ?_, fun hy_neg ↦ ?_⟩
    · let α' : Fin n_c → ℝ := Function.update α j 1
      have hα' : ∀ k, 0 ≤ α' k ∧ α' k ≤ 1 := fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp [α']
        · simp [α', hk, hα_box k]
      have hle : ∑ k, y k * α' k ≤ ∑ k, y k * α k := neg_le_neg_iff.mp (hmin α' hα')
      have hsum_upd : ∑ k, y k * α' k = y j * 1 + (∑ k, y k * α k) - y j * α j := by
        have hfun : (fun k ↦ y k * α' k) = Function.update (fun k ↦ y k * α k) j (y j * 1) := by
          ext k; by_cases hk : k = j <;> simp [α', hk]
        rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        ring
      rw [hsum_upd] at hle
      have h1_le : 1 ≤ α j := by nlinarith
      linarith [(hα_box j).2]
    · let α' : Fin n_c → ℝ := Function.update α j 0
      have hα' : ∀ k, 0 ≤ α' k ∧ α' k ≤ 1 := fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp [α']
        · simp [α', hk, hα_box k]
      have hle : ∑ k, y k * α' k ≤ ∑ k, y k * α k := neg_le_neg_iff.mp (hmin α' hα')
      have hsum_upd : ∑ k, y k * α' k = y j * 0 + (∑ k, y k * α k) - y j * α j := by
        have hfun : (fun k ↦ y k * α' k) = Function.update (fun k ↦ y k * α k) j (y j * 0) := by
          ext k; by_cases hk : k = j <;> simp [α', hk]
        rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        ring
      rw [hsum_upd] at hle
      have hnonneg : 0 ≤ y j * α j := by linarith
      by_contra hne
      have hpos : 0 < α j := lt_of_le_of_ne (hα_box j).1 (Ne.symm hne)
      linarith [mul_neg_of_neg_of_pos hy_neg hpos]

/-- KKT optimality conditions (`\label{eq:step_parametric_lp_kkt}`) for the parametric LP
`\label{eq:step_parametric_lp}` with lower-bound multiplier `lamN` (`\lambda^{\mathrm{n}}`) and
upper-bound multiplier `lamP` (`\lambda^{\mathrm{p}}`). -/
def IsStepKKT {n_c : ℕ} (y α lamP lamN : Fin n_c → ℝ) : Prop :=
  (∀ j, y j = lamP j - lamN j) ∧
    Complementarity.IsNCPSolution (fun _ ↦ α) lamN ∧
    Complementarity.IsNCPSolution (fun _ ↦ fun j ↦ 1 - α j) lamP

/-- Definitional expansion of `IsStepKKT`. -/
theorem isStepKKT_def {n_c : ℕ} (y α lamP lamN : Fin n_c → ℝ) :
    IsStepKKT y α lamP lamN ↔
      (∀ j, y j = lamP j - lamN j) ∧
        Complementarity.IsNCPSolution (fun _ ↦ α) lamN ∧
        Complementarity.IsNCPSolution (fun _ ↦ fun j ↦ 1 - α j) lamP :=
  Iff.rfl

/-- Closed-form uniqueness (`\label{eq:step_continuity_lambda}`) of the KKT multipliers:
`lamP j = max (y j) 0` and `lamN j = -min (y j) 0`. -/
theorem isStepKKT_multipliers_eq {n_c : ℕ} {y α lamP lamN : Fin n_c → ℝ}
    (hKKT : IsStepKKT y α lamP lamN) :
    (∀ j, lamP j = max (y j) 0) ∧ (∀ j, lamN j = -min (y j) 0) := by
  rcases hKKT with ⟨hlag, hncpN, hncpP⟩
  rw [Complementarity.isNCPSolution_iff] at hncpN hncpP
  rcases hncpN with ⟨hlamN, _, hcompN⟩
  rcases hncpP with ⟨hlamP, _, hcompP⟩
  have horth : ∀ j, lamP j = 0 ∨ lamN j = 0 := fun j ↦ by
    have hprod : lamP j * lamN j = 0 := by
      have hid : lamP j * lamN j =
          lamP j * (lamN j * α j) + (lamP j * (1 - α j)) * lamN j := by ring
      rw [hid, hcompN j, hcompP j]; ring
    exact mul_eq_zero.mp hprod
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases horth j with hP0 | hN0
    · rw [hP0, max_eq_right (by linarith [hlag j, hlamN j])]
    · have hy_eq : y j = lamP j := by linarith [hlag j]
      rw [hy_eq, max_eq_left (hlamP j)]
  · rcases horth j with hP0 | hN0
    · have hy_eq : y j = -lamN j := by linarith [hlag j]
      rw [hy_eq, min_eq_left (by linarith [hlamN j]), neg_neg]
    · rw [hN0, min_eq_right (by linarith [hlag j, hlamP j]), neg_zero]

/-- KKT equivalence (`\label{eq:step_parametric_lp_kkt}`): `α ∈ vecStepFun y` if and only if
there exist Lagrange multipliers `lamP, lamN` solving `IsStepKKT y α lamP lamN`. -/
theorem mem_vecStepFun_iff_exists_isStepKKT {n_c : ℕ} {y α : Fin n_c → ℝ} :
    α ∈ vecStepFun y ↔ ∃ lamP lamN, IsStepKKT y α lamP lamN := by
  rw [mem_vecStepFun_iff]
  constructor
  · intro hα
    refine ⟨fun j ↦ max (y j) 0, fun j ↦ -min (y j) 0,
      fun j ↦ by linarith [max_add_min (y j) (0 : ℝ)], ?_, ?_⟩
    · rw [Complementarity.isNCPSolution_iff]
      refine ⟨fun j ↦ neg_nonneg.mpr (min_le_right _ _),
        fun j ↦ (mem_stepFun_iff.mp (hα j)).1, fun j ↦ ?_⟩
      rcases le_or_gt 0 (y j) with hy_nonneg | hy_neg
      · simp [min_eq_right hy_nonneg]
      · rw [(mem_stepFun_of_neg hy_neg).mp (hα j), mul_zero]
    · rw [Complementarity.isNCPSolution_iff]
      refine ⟨fun j ↦ le_max_right _ _,
        fun j ↦ sub_nonneg.mpr (mem_stepFun_iff.mp (hα j)).2.1, fun j ↦ ?_⟩
      rcases le_or_gt (y j) 0 with hy_nonpos | hy_pos
      · simp [max_eq_right hy_nonpos]
      · rw [(mem_stepFun_of_pos hy_pos).mp (hα j), sub_self, mul_zero]
  · rintro ⟨lamP, lamN, hlag, hncpN, hncpP⟩ j
    rw [Complementarity.isNCPSolution_iff] at hncpN hncpP
    rcases hncpN with ⟨hlamN, hα_nonneg, hcompN⟩
    rcases hncpP with ⟨hlamP, h1_sub_α, hcompP⟩
    rw [mem_stepFun_iff]
    refine ⟨hα_nonneg j, sub_nonneg.mp (h1_sub_α j), fun hy_pos ↦ ?_, fun hy_neg ↦ ?_⟩
    · have hlamP_pos : 0 < lamP j := by linarith [hlag j, hlamN j]
      have hsub0 : 1 - α j = 0 := (mul_eq_zero.mp (hcompP j)).resolve_left hlamP_pos.ne'
      linarith
    · have hlamN_pos : 0 < lamN j := by linarith [hlag j, hlamP j]
      exact (mul_eq_zero.mp (hcompN j)).resolve_left hlamN_pos.ne'

/-- Continuity (`\label{eq:step_continuity_lambda}`) of the KKT multipliers
`t ↦ max (c (x t) j) 0` and `t ↦ -min (c (x t) j) 0` along any continuous switching trajectory
`t ↦ c (x t)`. -/
theorem continuousOn_stepKKT_multipliers {T E : Type*} [TopologicalSpace T] {n_c : ℕ}
    {s : Set T} {x : T → E} {c : E → (Fin n_c → ℝ)}
    (hc : ContinuousOn (fun t ↦ c (x t)) s) :
    ContinuousOn (fun t (j : Fin n_c) ↦ max (c (x t) j) 0) s ∧
      ContinuousOn (fun t (j : Fin n_c) ↦ -min (c (x t) j) 0) s := by
  refine ⟨continuousOn_pi.mpr fun j ↦ ?_, continuousOn_pi.mpr fun j ↦ ?_⟩
  · exact (continuous_id.max continuous_const).comp_continuousOn
      ((continuous_apply j).comp_continuousOn hc)
  · exact (continuous_id.min continuous_const).neg.comp_continuousOn
      ((continuous_apply j).comp_continuousOn hc)

/-- Continuity of any KKT multiplier curves `(lamP, lamN)` along a continuous trajectory `c ∘ x`. -/
theorem continuousOn_of_isStepKKT {T E : Type*} [TopologicalSpace T] {n_c : ℕ}
    {s : Set T} {x : T → E} {c : E → (Fin n_c → ℝ)} {α lamP lamN : T → Fin n_c → ℝ}
    (hc : ContinuousOn (fun t ↦ c (x t)) s)
    (hKKT : ∀ t ∈ s, IsStepKKT (c (x t)) (α t) (lamP t) (lamN t)) :
    ContinuousOn lamP s ∧ ContinuousOn lamN s := by
  obtain ⟨hP, hN⟩ := continuousOn_stepKKT_multipliers hc
  refine ⟨hP.congr fun t ht ↦ ?_, hN.congr fun t ht ↦ ?_⟩
  · ext j; exact (isStepKKT_multipliers_eq (hKKT t ht)).1 j
  · ext j; exact (isStepKKT_multipliers_eq (hKKT t ht)).2 j

end ParametricLP

/-! ### Section 3: Sign-matrix PSS, Lemma 1, Proposition 2, and Example 1 -/

section SignMatrixPSS

/-- A sign matrix `S ∈ ℝ^{n_f × n_c}` has entries in `{-1, 0, 1}` and no identically zero row
(Section II.A, `\label{eq:sparse_sign_matrix}`). -/
def IsValidSignMatrix {n_f n_c : ℕ} (S : Matrix (Fin n_f) (Fin n_c) ℝ) : Prop :=
  (∀ i j, S i j ∈ ({-1, 0, 1} : Set ℝ)) ∧ (∀ i, ∃ j, S i j ≠ 0)

/-- Active switching-function index set `\mathcal{C}_i = \{j \mid S_{i,j} \ne 0\}` for row `i`. -/
noncomputable def activeSwitchIndices {n_f n_c : ℕ} (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (i : Fin n_f) : Finset (Fin n_c) :=
  Finset.univ.filter fun j ↦ S i j ≠ 0

/-- Membership characterization for `activeSwitchIndices`. -/
@[simp]
theorem mem_activeSwitchIndices_iff {n_f n_c : ℕ} {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    {i : Fin n_f} {j : Fin n_c} :
    j ∈ activeSwitchIndices S i ↔ S i j ≠ 0 := by
  simp [activeSwitchIndices]

/-- Polyhedral switching region `R_i = \{x \mid \forall j \in \mathcal{C}_i, S_{i,j} c_j(x) > 0\}`
(`\label{eq:standard_sets_step}`). -/
def pssRegion {E : Type*} {n_f n_c : ℕ} (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (c : E → (Fin n_c → ℝ)) (i : Fin n_f) : Set E :=
  {x | ∀ j ∈ activeSwitchIndices S i, 0 < S i j * c x j}

/-- Multi-affine convex multiplier `\theta_i = \prod_{j \in \mathcal{C}_i} ((1 - S_{i,j})/2 +
S_{i,j} \alpha_j)` (`\label{eq:theta_via_step}`). -/
noncomputable def stepMultiplier {n_f n_c : ℕ} (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (α : Fin n_c → ℝ) (i : Fin n_f) : ℝ :=
  ∏ j ∈ activeSwitchIndices S i, ((1 - S i j) / 2 + S i j * α j)

/-- Definitional expansion of `stepMultiplier`. -/
theorem stepMultiplier_def {n_f n_c : ℕ} (S : Matrix (Fin n_f) (Fin n_c) ℝ)
    (α : Fin n_c → ℝ) (i : Fin n_f) :
    stepMultiplier S α i = ∏ j ∈ activeSwitchIndices S i, ((1 - S i j) / 2 + S i j * α j) :=
  rfl

private lemma stepFactor_of_eq_one {s a : ℝ} (hs : s = 1) : (1 - s) / 2 + s * a = a := by
  rw [hs]; ring

private lemma stepFactor_of_eq_neg_one {s a : ℝ} (hs : s = -1) :
    (1 - s) / 2 + s * a = 1 - a := by
  rw [hs]; ring

private lemma stepFactor_nonneg {s a : ℝ} (hs : s ∈ ({-1, 0, 1} : Set ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ (1 - s) / 2 + s * a := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> linarith

private lemma stepFactor_le_one {s a : ℝ} (hs : s ∈ ({-1, 0, 1} : Set ℝ))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : (1 - s) / 2 + s * a ≤ 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> linarith

private lemma prod_le_one_of_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hprod0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hprod1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    calc
      f j * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i :=
        mul_le_mul_of_nonneg_right (h1 j (Finset.mem_insert_self j s)) hprod0
      _ = ∏ i ∈ s, f i := one_mul _
      _ ≤ 1 := hprod1

/-- Nonnegativity of `stepMultiplier S α i` when `S` has entries in `{-1, 0, 1}` and
`α ∈ [0, 1]^{n_c}` (Proposition 2). -/
theorem stepMultiplier_nonneg {n_f n_c : ℕ} {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    (hS : ∀ i j, S i j ∈ ({-1, 0, 1} : Set ℝ)) {α : Fin n_c → ℝ}
    (hα : ∀ j, 0 ≤ α j ∧ α j ≤ 1) (i : Fin n_f) :
    0 ≤ stepMultiplier S α i :=
  Finset.prod_nonneg fun j _ ↦ stepFactor_nonneg (hS i j) (hα j).1 (hα j).2

/-- Upper bound `stepMultiplier S α i ≤ 1` when `S` has entries in `{-1, 0, 1}` and
`α ∈ [0, 1]^{n_c}` (Proposition 2). -/
theorem stepMultiplier_le_one {n_f n_c : ℕ} {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    (hS : ∀ i j, S i j ∈ ({-1, 0, 1} : Set ℝ)) {α : Fin n_c → ℝ}
    (hα : ∀ j, 0 ≤ α j ∧ α j ≤ 1) (i : Fin n_f) :
    stepMultiplier S α i ≤ 1 :=
  prod_le_one_of_nonneg (fun j _ ↦ stepFactor_nonneg (hS i j) (hα j).1 (hα j).2)
    (fun j _ ↦ stepFactor_le_one (hS i j) (hα j).1 (hα j).2)

/-- Filippov convexification set `F_{\mathrm{F}}(x, u)`
(`\label{eq:filippov_di_with_multiplers}`). -/
def filippovSet {E U V : Type*} [TopologicalSpace E] [AddCommMonoid V] [Module ℝ V]
    {n_f : ℕ} (f : Fin n_f → E → U → V) (R : Fin n_f → Set E) (x : E) (u : U) : Set V :=
  {v | ∃ θ : Fin n_f → ℝ,
    (∀ i, 0 ≤ θ i) ∧
    (∑ i, θ i = 1) ∧
    (∀ i, x ∉ closure (R i) → θ i = 0) ∧
    v = ∑ i, θ i • f i x u}

/-- Step-function convexification set `F_{\mathrm{S}}(x, u)` (`\label{eq:step_set}`). -/
def stepFilippovSet {E U V : Type*} [AddCommMonoid V] [Module ℝ V] {n_f n_c : ℕ}
    (S : Matrix (Fin n_f) (Fin n_c) ℝ) (f : Fin n_f → E → U → V)
    (c : E → (Fin n_c → ℝ)) (x : E) (u : U) : Set V :=
  {v | ∃ α ∈ vecStepFun (c x), v = ∑ i, stepMultiplier S α i • f i x u}

/-- **Lemma 1 (`\label{lem:dieci}`, Dieci & Lopez 2011, Lemma 1.5)**: the sum of the `2^m`
multi-affine sign products `\prod_{j=1}^m (1 \pm a_j)` equals `2^m`. -/
theorem sum_sign_products_eq_two_pow :
    ∀ {m : ℕ} (a : Fin m → ℝ),
      ∑ σ : Fin m → Bool, ∏ j : Fin m, (1 + (if σ j then (1 : ℝ) else -1) * a j) = 2 ^ m
  | 0, _ => by simp
  | m + 1, a => by
    simp_rw [Fin.prod_univ_succ]
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool), Fintype.sum_prod_type]
    have hterm : ∀ (b : Bool) (τ : Fin m → Bool),
        (1 + (if (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool) (b, τ) 0 then (1 : ℝ) else -1) * a 0) *
          ∏ j : Fin m,
            (1 + (if (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool) (b, τ) j.succ
              then (1 : ℝ) else -1) * a j.succ) =
        (1 + (if b then (1 : ℝ) else -1) * a 0) *
          ∏ j : Fin m, (1 + (if τ j then (1 : ℝ) else -1) * a j.succ) := by
      intro b τ
      simp
    simp_rw [hterm, ← Finset.mul_sum, sum_sign_products_eq_two_pow (fun j ↦ a j.succ)]
    rw [Fintype.sum_bool, pow_succ']
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

/-- Sign map `Bool → ℝ` sending `true ↦ 1` and `false ↦ -1`. -/
def signBool (b : Bool) : ℝ :=
  if b then 1 else -1

/-- A sign matrix `S` defines a **complete binary sign-tree partition** if `IsValidSignMatrix S`
holds and every full sign assignment `σ : Fin n_c → Bool` matches the active entries of a
unique row `i` of `S` (the tree expansion property in Proposition 2). -/
def IsCompleteSignPartition {n_f n_c : ℕ} (S : Matrix (Fin n_f) (Fin n_c) ℝ) : Prop :=
  IsValidSignMatrix S ∧
    ∀ σ : Fin n_c → Bool, ∃! i : Fin n_f, ∀ j ∈ activeSwitchIndices S i, signBool (σ j) = S i j

private lemma stepMultiplier_eq_sum_cylinder {n_f n_c : ℕ} {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    (hS : ∀ i j, S i j ∈ ({-1, 0, 1} : Set ℝ)) (α : Fin n_c → ℝ) (i : Fin n_f) :
    stepMultiplier S α i =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n_c → Bool ↦
        ∀ j ∈ activeSwitchIndices S i, signBool (σ j) = S i j),
        ∏ j : Fin n_c, ((1 + signBool (σ j) * (2 * α j - 1)) / 2) := by
  classical
  let s := activeSwitchIndices S i
  let b : Fin n_c → ℝ := fun j ↦ 2 * α j - 1
  have hlhs : stepMultiplier S α i = ∏ j ∈ s, ((1 + S i j * b j) / 2) := by
    rw [stepMultiplier_def]
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp [b]; ring
  let g : (Fin n_c → Bool) → ℝ := fun σ ↦ ∏ j : Fin n_c, ((1 + signBool (σ j) * b j) / 2)
  have hsign_dec : ∀ j ∈ s, signBool (decide (S i j = 1)) = S i j := by
    intro j hj
    have hj_ne : S i j ≠ 0 := mem_activeSwitchIndices_iff.mp hj
    have hmem := hS i j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hneg | hzero | hpos
    · norm_num [signBool, hneg]
    · exact absurd hzero hj_ne
    · norm_num [signBool, hpos]
  have hleft_inv : ∀ σ ∈ Finset.univ.filter (fun σ : Fin n_c → Bool ↦
      ∀ j ∈ s, signBool (σ j) = S i j),
      (fun j ↦ if hj : j ∈ s then decide (S i j = 1)
        else σ (⟨j, Finset.mem_compl.mpr hj⟩ : ↥sᶜ).1) = σ := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    ext j
    by_cases hj : j ∈ s
    · simp only [hj, ↓reduceDIte]
      have h1 := hσ.2 j hj
      have h2 := hsign_dec j hj
      rw [← h2] at h1
      cases hσj : σ j <;> cases hd : decide (S i j = 1)
      · rfl
      · simp [signBool, hσj, hd] at h1; norm_num at h1
      · simp [signBool, hσj, hd] at h1; norm_num at h1
      · rfl
    · simp [hj]
  have hrhs :
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n_c → Bool ↦ ∀ j ∈ s, signBool (σ j) = S i j), g σ) =
        ∑ τ : ↥sᶜ → Bool,
          g (fun j ↦ if hj : j ∈ s then decide (S i j = 1)
            else τ ⟨j, Finset.mem_compl.mpr hj⟩) := by
    refine Finset.sum_nbij' (fun σ (k : ↥sᶜ) ↦ σ k.1)
      (fun τ j ↦ if hj : j ∈ s then decide (S i j = 1) else τ ⟨j, Finset.mem_compl.mpr hj⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ hleft_inv ?_ (fun σ hσ ↦ by rw [hleft_inv σ hσ])
    · intro τ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
      simp only [hj, ↓reduceDIte]
      exact hsign_dec j hj
    · intro τ _
      ext ⟨j, hj⟩
      simp [Finset.mem_compl.mp hj]
  have hterm : ∀ τ : ↥sᶜ → Bool,
      g (fun j ↦ if hj : j ∈ s then decide (S i j = 1) else τ ⟨j, Finset.mem_compl.mpr hj⟩) =
        (∏ j ∈ s, ((1 + S i j * b j) / 2)) *
          ∏ k : ↥sᶜ, ((1 + signBool (τ k) * b k.1) / 2) := by
    intro τ
    dsimp [g]
    rw [← Finset.prod_mul_prod_compl s]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [hj, ↓reduceDIte, hsign_dec j hj]
    · rw [← Finset.prod_coe_sort sᶜ]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [Finset.mem_compl.mp k.2]
  have hcompl_sum :
      ∑ τ : ↥sᶜ → Bool, ∏ k : ↥sᶜ, ((1 + signBool (τ k) * b k.1) / 2) = 1 := by
    let eqv := Fintype.equivFin ↥sᶜ
    let a' : Fin (Fintype.card ↥sᶜ) → ℝ := fun r ↦ b (eqv.symm r).1
    have hprod_div : ∀ τ : ↥sᶜ → Bool,
        ∏ k : ↥sᶜ, ((1 + signBool (τ k) * b k.1) / 2) =
          ((2 : ℝ)⁻¹ ^ Fintype.card ↥sᶜ) *
            ∏ r : Fin (Fintype.card ↥sᶜ),
              (1 + (if τ (eqv.symm r) then (1 : ℝ) else -1) * a' r) := by
      intro τ
      simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [mul_comm]
      congr 1
      exact (Equiv.prod_comp eqv.symm (fun k ↦ 1 + signBool (τ k) * b k.1)).symm
    simp_rw [hprod_div, ← Finset.mul_sum]
    have hcongr :
        (∑ τ : ↥sᶜ → Bool,
          ∏ r : Fin (Fintype.card ↥sᶜ), (1 + (if τ (eqv.symm r) then (1 : ℝ) else -1) * a' r)) =
        ∑ ρ : Fin (Fintype.card ↥sᶜ) → Bool,
          ∏ r : Fin (Fintype.card ↥sᶜ), (1 + (if ρ r then (1 : ℝ) else -1) * a' r) := by
      have harg :
          (∑ τ : ↥sᶜ → Bool, ∏ r : Fin (Fintype.card ↥sᶜ),
            (1 + (if ((Equiv.piCongrLeft' (fun _ ↦ Bool) eqv) τ) r then (1 : ℝ) else -1) *
              a' r)) =
          ∑ τ : ↥sᶜ → Bool, ∏ r : Fin (Fintype.card ↥sᶜ),
            (1 + (if τ (eqv.symm r) then (1 : ℝ) else -1) * a' r) := by
        refine Finset.sum_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
        simp [Equiv.piCongrLeft']
      rw [← harg]
      exact Equiv.sum_comp (Equiv.piCongrLeft' (fun _ ↦ Bool) eqv)
        (fun ρ : Fin (Fintype.card ↥sᶜ) → Bool ↦
          ∏ r : Fin (Fintype.card ↥sᶜ), (1 + (if ρ r then (1 : ℝ) else -1) * a' r))
    rw [hcongr, sum_sign_products_eq_two_pow a', ← mul_pow,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_pow]
  rw [hlhs, hrhs]
  simp_rw [hterm, ← Finset.mul_sum, hcompl_sum, mul_one]

/-- Partition-of-unity identity (`\sum_{i=1}^{n_f} \theta_i = 1`, Proposition 2) for any complete
binary sign-tree partition `S`. -/
theorem sum_stepMultiplier_eq_one {n_f n_c : ℕ} {S : Matrix (Fin n_f) (Fin n_c) ℝ}
    (hS : IsCompleteSignPartition S) (α : Fin n_c → ℝ) :
    ∑ i : Fin n_f, stepMultiplier S α i = 1 := by
  classical
  let b : Fin n_c → ℝ := fun j ↦ 2 * α j - 1
  let g : (Fin n_c → Bool) → ℝ := fun σ ↦ ∏ j : Fin n_c, ((1 + signBool (σ j) * b j) / 2)
  have hpart : ∑ i : Fin n_f, stepMultiplier S α i = ∑ σ : Fin n_c → Bool, g σ := by
    simp_rw [stepMultiplier_eq_sum_cylinder hS.1.1 α]
    choose row hrow_sat hrow_uniq using hS.2
    have hfib : ∀ i : Fin n_f,
        Finset.univ.filter (fun σ : Fin n_c → Bool ↦
          ∀ j ∈ activeSwitchIndices S i, signBool (σ j) = S i j) =
        Finset.univ.filter (fun σ : Fin n_c → Bool ↦ row σ = i) := by
      intro i
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ (hrow_uniq σ i h).symm, fun h ↦ h ▸ hrow_sat σ⟩
    simp_rw [hfib]
    exact Finset.sum_fiberwise Finset.univ row g
  rw [hpart]
  have hprod_div : ∀ σ : Fin n_c → Bool,
      g σ = ((2 : ℝ)⁻¹ ^ n_c) *
        ∏ j : Fin n_c, (1 + (if σ j then (1 : ℝ) else -1) * b j) := by
    intro σ
    dsimp [g, signBool]
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [mul_comm]
  simp_rw [hprod_div, ← Finset.mul_sum]
  rw [sum_sign_products_eq_two_pow b, ← mul_pow, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    one_pow]

/-- Inclusion `F_{\mathrm{S}}(x, u) \subseteq F_{\mathrm{F}}(x, u)` (Proposition 2) whenever
every point outside `\overline{R_i}` strictly violates at least one active inequality
`S_{i,j} c_j(x) \ge 0`. -/
theorem stepFilippovSet_subset_filippovSet {E U V : Type*} [TopologicalSpace E]
    [AddCommMonoid V] [Module ℝ V] {n_f n_c : ℕ}
    {S : Matrix (Fin n_f) (Fin n_c) ℝ} (hS : IsCompleteSignPartition S)
    (f : Fin n_f → E → U → V) (c : E → (Fin n_c → ℝ)) (x : E) (u : U)
    (hcl : ∀ i, x ∉ closure (pssRegion S c i) → ∃ j ∈ activeSwitchIndices S i, S i j * c x j < 0) :
    stepFilippovSet S f c x u ⊆ filippovSet f (pssRegion S c) x u := by
  rintro v ⟨α, hα, rfl⟩
  have hα_box : ∀ j, 0 ≤ α j ∧ α j ≤ 1 := fun j ↦
    ⟨(mem_stepFun_iff.mp (hα j)).1, (mem_stepFun_iff.mp (hα j)).2.1⟩
  refine ⟨stepMultiplier S α, fun i ↦ stepMultiplier_nonneg hS.1.1 hα_box i,
    sum_stepMultiplier_eq_one hS α, fun i hnotcl ↦ ?_, rfl⟩
  obtain ⟨j, hj_act, hstrict⟩ := hcl i hnotcl
  rw [stepMultiplier_def]
  refine Finset.prod_eq_zero hj_act ?_
  have hj_ne : S i j ≠ 0 := mem_activeSwitchIndices_iff.mp hj_act
  have hmem := hS.1.1 i j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hneg | hzero | hpos
  · have hcx_pos : 0 < c x j := by rw [hneg] at hstrict; linarith
    rw [stepFactor_of_eq_neg_one hneg, (mem_stepFun_of_pos hcx_pos).mp (hα j), sub_self]
  · exact absurd hzero hj_ne
  · have hcx_neg : c x j < 0 := by rw [hpos] at hstrict; linarith
    rw [stepFactor_of_eq_one hpos, (mem_stepFun_of_neg hcx_neg).mp (hα j)]

/-- Exact equality `F_{\mathrm{F}}(x, u) = F_{\mathrm{S}}(x, u)` (Proposition 2) at every state `x`
where at most one switching function vanishes (`Set.Subsingleton \{j \mid c_j(x) = 0\}`) and the
region closures coincide with `{y | ∀ j ∈ 𝒞ᵢ, 0 ≤ S i j * c y j}`. -/
theorem filippovSet_eq_stepFilippovSet_of_atMostOneZero {E U V : Type*} [TopologicalSpace E]
    [AddCommMonoid V] [Module ℝ V] {n_f n_c : ℕ}
    {S : Matrix (Fin n_f) (Fin n_c) ℝ} (hS : IsCompleteSignPartition S)
    (f : Fin n_f → E → U → V) (c : E → (Fin n_c → ℝ)) (x : E) (u : U)
    (hcl : ∀ i, closure (pssRegion S c i) =
      {y | ∀ j ∈ activeSwitchIndices S i, 0 ≤ S i j * c y j})
    (hzero : Set.Subsingleton {j : Fin n_c | c x j = 0}) :
    filippovSet f (pssRegion S c) x u = stepFilippovSet S f c x u := by
  classical
  apply Set.Subset.antisymm _ (stepFilippovSet_subset_filippovSet hS f c x u fun i hnotcl ↦ ?_)
  swap
  · rw [hcl i] at hnotcl
    change ¬ ∀ j ∈ activeSwitchIndices S i, 0 ≤ S i j * c x j at hnotcl
    push Not at hnotcl
    exact hnotcl
  rintro v ⟨θ, hθ_nonneg, hθ_sum, hθ_supp, rfl⟩
  have hθ_le_one : ∀ i, θ i ≤ 1 := fun i ↦ by
    rw [← hθ_sum]
    exact Finset.single_le_sum (fun k _ ↦ hθ_nonneg k) (Finset.mem_univ i)
  have hrow_sign : ∀ i, θ i ≠ 0 → ∀ j ∈ activeSwitchIndices S i, 0 ≤ S i j * c x j := by
    intro i hi j hj
    have hcl_mem : x ∈ closure (pssRegion S c i) := by
      by_contra hnot
      exact hi (hθ_supp i hnot)
    rw [hcl i] at hcl_mem
    exact hcl_mem j hj
  let w : Fin n_f → Fin n_c → ℝ := fun i j ↦
    if S i j = 1 then 1 else if S i j = 0 then 1 / 2 else 0
  have hw_bounds : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1 := fun i j ↦ by
    dsimp [w]; split_ifs <;> norm_num
  let α : Fin n_c → ℝ := fun j ↦
    if c x j = 0 then ∑ i : Fin n_f, θ i * w i j
    else if 0 < c x j then 1 else 0
  have hα_mem : α ∈ vecStepFun (c x) := by
    intro j
    dsimp [α]
    by_cases hcj0 : c x j = 0
    · simp only [hcj0, ↓reduceIte, mem_stepFun_zero]
      refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ_nonneg i) (hw_bounds i j).1, ?_⟩
      calc
        ∑ i : Fin n_f, θ i * w i j ≤ ∑ i : Fin n_f, θ i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw_bounds i j).2 (hθ_nonneg i)
        _ = 1 := by simp [hθ_sum]
    · simp only [hcj0, ↓reduceIte]
      rcases lt_or_gt_of_ne hcj0 with hlt | hgt
      · simp [hlt.not_gt, mem_stepFun_of_neg hlt]
      · simp [hgt, mem_stepFun_of_pos hgt]
  have hfactor_nonzero : ∀ i, θ i ≠ 0 → ∀ j ∈ activeSwitchIndices S i, c x j ≠ 0 →
      (1 - S i j) / 2 + S i j * α j = 1 := by
    intro i hi j hj hcj0
    have hprod_nonneg : 0 ≤ S i j * c x j := hrow_sign i hi j hj
    have hj_ne : S i j ≠ 0 := mem_activeSwitchIndices_iff.mp hj
    have hmem := hS.1.1 i j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hneg | hzero' | hpos
    · have hcx_neg : c x j < 0 := by
        rw [hneg] at hprod_nonneg; exact lt_of_le_of_ne (by linarith) hcj0
      have hαj : α j = 0 := by simp [α, hcj0, hcx_neg.not_gt]
      rw [stepFactor_of_eq_neg_one hneg, hαj, sub_zero]
    · exact absurd hzero' hj_ne
    · have hcx_pos : 0 < c x j := by
        rw [hpos] at hprod_nonneg; exact lt_of_le_of_ne (by linarith) (Ne.symm hcj0)
      have hαj : α j = 1 := by simp [α, hcj0, hcx_pos]
      rw [stepFactor_of_eq_one hpos, hαj]
  have hθ_eq : ∀ i, θ i = stepMultiplier S α i := by
    suffices hle : ∀ i, θ i ≤ stepMultiplier S α i by
      intro i
      by_contra hne
      have hlt : θ i < stepMultiplier S α i := lt_of_le_of_ne (hle i) hne
      have hsum_lt : ∑ k : Fin n_f, θ k < ∑ k : Fin n_f, stepMultiplier S α k :=
        Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hlt⟩
      linarith [hθ_sum, sum_stepMultiplier_eq_one hS α]
    intro i
    by_cases hi : θ i = 0
    · rw [hi]
      exact stepMultiplier_nonneg hS.1.1
        (fun j ↦ ⟨(mem_stepFun_iff.mp (hα_mem j)).1, (mem_stepFun_iff.mp (hα_mem j)).2.1⟩) i
    · by_cases hex0 : ∃ j₀ ∈ activeSwitchIndices S i, c x j₀ = 0
      · obtain ⟨j₀, hj₀_act, hcx_j₀⟩ := hex0
        have huniq_zero : ∀ j ∈ activeSwitchIndices S i, j ≠ j₀ → c x j ≠ 0 :=
          fun j _ hj_ne hcj0 ↦ hj_ne (hzero hcj0 hcx_j₀)
        have hmult_eq : stepMultiplier S α i = (1 - S i j₀) / 2 + S i j₀ * α j₀ := by
          rw [stepMultiplier_def, ← Finset.mul_prod_erase _ _ hj₀_act]
          have hrest :
              ∏ j ∈ (activeSwitchIndices S i).erase j₀, ((1 - S i j) / 2 + S i j * α j) = 1 :=
            Finset.prod_eq_one fun j hj ↦
              hfactor_nonzero i hi j (Finset.mem_of_mem_erase hj)
                (huniq_zero j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
          rw [hrest, mul_one]
        have hαj₀ : α j₀ = ∑ k : Fin n_f, θ k * w k j₀ := by simp [α, hcx_j₀]
        have hj₀_ne : S i j₀ ≠ 0 := mem_activeSwitchIndices_iff.mp hj₀_act
        have hmem := hS.1.1 i j₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with hneg | hzero' | hpos
        · rw [hmult_eq, stepFactor_of_eq_neg_one hneg, hαj₀]
          have hsub_eq : 1 - ∑ k : Fin n_f, θ k * w k j₀ = ∑ k : Fin n_f, θ k * (1 - w k j₀) := by
            conv_lhs => rw [← hθ_sum]
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hsub_eq]
          have hterm_i : θ i * (1 - w i j₀) = θ i := by norm_num [w, hneg]
          rw [← hterm_i]
          exact Finset.single_le_sum
            (fun k _ ↦ mul_nonneg (hθ_nonneg k) (sub_nonneg.mpr (hw_bounds k j₀).2))
            (Finset.mem_univ i)
        · exact absurd hzero' hj₀_ne
        · rw [hmult_eq, stepFactor_of_eq_one hpos, hαj₀]
          have hterm_i : θ i * w i j₀ = θ i := by norm_num [w, hpos]
          rw [← hterm_i]
          exact Finset.single_le_sum
            (fun k _ ↦ mul_nonneg (hθ_nonneg k) (hw_bounds k j₀).1) (Finset.mem_univ i)
      · push Not at hex0
        have hmult_one : stepMultiplier S α i = 1 := by
          rw [stepMultiplier_def]
          exact Finset.prod_eq_one fun j hj ↦ hfactor_nonzero i hi j hj (hex0 j hj)
        rw [hmult_one]
        exact hθ_le_one i
  refine ⟨α, hα_mem, ?_⟩
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hθ_eq i]

/-- Sign matrix `S = [[1, 0], [-1, 1], [-1, -1]]` of Example 1 (`\label{ex:filippv_set}`). -/
def example1SignMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-1, 1], ![-1, -1]]

/-- `example1SignMatrix` defines a complete binary sign-tree partition. -/
theorem isCompleteSignPartition_example1 : IsCompleteSignPartition example1SignMatrix := by
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun σ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [example1SignMatrix]
  · fin_cases i <;> exact ⟨0, by simp [example1SignMatrix]⟩
  · cases h0 : σ 0
    · cases h1 : σ 1
      · refine ⟨2, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
        · fin_cases j <;> simp [example1SignMatrix, signBool, h0, h1]
        · fin_cases i <;> dsimp only at hi ⊢
          · have h := hi 0 (by simp [activeSwitchIndices, example1SignMatrix])
            norm_num [example1SignMatrix, signBool, h0] at h
          · have h := hi 1 (by simp [activeSwitchIndices, example1SignMatrix])
            norm_num [example1SignMatrix, signBool, h1] at h
          · rfl
      · refine ⟨1, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
        · fin_cases j <;> simp [example1SignMatrix, signBool, h0, h1]
        · fin_cases i <;> dsimp only at hi ⊢
          · have h := hi 0 (by simp [activeSwitchIndices, example1SignMatrix])
            norm_num [example1SignMatrix, signBool, h0] at h
          · rfl
          · have h := hi 1 (by simp [activeSwitchIndices, example1SignMatrix])
            norm_num [example1SignMatrix, signBool, h1] at h
    · refine ⟨0, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j
        · simp [example1SignMatrix, signBool, h0]
        · simp [activeSwitchIndices, example1SignMatrix] at hj
      · fin_cases i <;> dsimp only at hi ⊢
        · rfl
        · have h := hi 0 (by simp [activeSwitchIndices, example1SignMatrix])
          norm_num [example1SignMatrix, signBool, h0] at h
        · have h := hi 0 (by simp [activeSwitchIndices, example1SignMatrix])
          norm_num [example1SignMatrix, signBool, h0] at h

/-- First multiplier `\theta_1 = \alpha_1` in Example 1 (`\label{ex:filippv_set}`). -/
@[simp]
theorem stepMultiplier_example1_zero (α : Fin 2 → ℝ) :
    stepMultiplier example1SignMatrix α 0 = α 0 := by
  have hact : activeSwitchIndices example1SignMatrix 0 = {0} := by
    ext j; fin_cases j <;> simp [activeSwitchIndices, example1SignMatrix]
  rw [stepMultiplier_def, hact, Finset.prod_singleton]
  simp [example1SignMatrix]

/-- Second multiplier `\theta_2 = (1 - \alpha_1)\alpha_2` in Example 1
(`\label{ex:filippv_set}`). -/
@[simp]
theorem stepMultiplier_example1_one (α : Fin 2 → ℝ) :
    stepMultiplier example1SignMatrix α 1 = (1 - α 0) * α 1 := by
  have hact : activeSwitchIndices example1SignMatrix 1 = Finset.univ := by
    ext j; fin_cases j <;> simp [activeSwitchIndices, example1SignMatrix]
  rw [stepMultiplier_def, hact, Fin.prod_univ_two]
  simp only [example1SignMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Third multiplier `\theta_3 = (1 - \alpha_1)(1 - \alpha_2)` in Example 1
(`\label{ex:filippv_set}`). -/
@[simp]
theorem stepMultiplier_example1_two (α : Fin 2 → ℝ) :
    stepMultiplier example1SignMatrix α 2 = (1 - α 0) * (1 - α 1) := by
  have hact : activeSwitchIndices example1SignMatrix 2 = Finset.univ := by
    ext j; fin_cases j <;> simp [activeSwitchIndices, example1SignMatrix]
  rw [stepMultiplier_def, hact, Fin.prod_univ_two]
  simp [example1SignMatrix]
  ring

/-- Sum identity `\theta_1 + \theta_2 + \theta_3 = 1` in Example 1 (`\label{ex:filippv_set}`). -/
theorem sum_stepMultiplier_example1 (α : Fin 2 → ℝ) :
    ∑ i : Fin 3, stepMultiplier example1SignMatrix α i = 1 := by
  rw [Fin.sum_univ_three, stepMultiplier_example1_zero, stepMultiplier_example1_one,
    stepMultiplier_example1_two]
  ring

/-- Full-space equality `F_{\mathrm{F}}(x, u) = F_{\mathrm{S}}(x, u)` in Example 1
(`\label{ex:filippv_set}`), holding for all states `x` including the codimension-2 origin
`c₁(x) = c₂(x) = 0`. -/
theorem filippovSet_eq_stepFilippovSet_example1 {E U V : Type*} [TopologicalSpace E]
    [AddCommMonoid V] [Module ℝ V] (f : Fin 3 → E → U → V)
    (c : E → (Fin 2 → ℝ)) (x : E) (u : U)
    (hcl : ∀ i, closure (pssRegion example1SignMatrix c i) =
      {y | ∀ j ∈ activeSwitchIndices example1SignMatrix i,
        0 ≤ example1SignMatrix i j * c y j}) :
    filippovSet f (pssRegion example1SignMatrix c) x u =
      stepFilippovSet example1SignMatrix f c x u := by
  by_cases hboth : c x 0 = 0 ∧ c x 1 = 0
  · apply Set.Subset.antisymm _ (stepFilippovSet_subset_filippovSet
      isCompleteSignPartition_example1 f c x u fun i hnotcl ↦ ?_)
    swap
    · rw [hcl i] at hnotcl
      change ¬ ∀ j ∈ activeSwitchIndices example1SignMatrix i,
        0 ≤ example1SignMatrix i j * c x j at hnotcl
      push Not at hnotcl
      exact hnotcl
    rintro v ⟨θ, hθ_nonneg, hθ_sum, _, rfl⟩
    rw [Fin.sum_univ_three] at hθ_sum
    let α : Fin 2 → ℝ := ![θ 0, if θ 0 = 1 then 0 else θ 1 / (1 - θ 0)]
    have hθ0_le : θ 0 ≤ 1 := by linarith [hθ_nonneg 1, hθ_nonneg 2]
    have hα_mem : α ∈ vecStepFun (c x) := by
      intro j
      fin_cases j
      · simp [α, hboth.1, hθ_nonneg 0, hθ0_le]
      · dsimp [α]
        rw [hboth.2, mem_stepFun_zero]
        split_ifs with h1
        · exact ⟨le_rfl, zero_le_one⟩
        · have hden : 0 < 1 - θ 0 := sub_pos.mpr (lt_of_le_of_ne hθ0_le h1)
          refine ⟨div_nonneg (hθ_nonneg 1) hden.le, (div_le_one hden).mpr ?_⟩
          linarith [hθ_nonneg 2]
    refine ⟨α, hα_mem, ?_⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_three, stepMultiplier_example1_zero,
      stepMultiplier_example1_one, stepMultiplier_example1_two]
    have h0 : α 0 = θ 0 := rfl
    have h1 : (1 - α 0) * α 1 = θ 1 := by
      simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs with h1'
      · linarith [hθ_nonneg 1, hθ_nonneg 2]
      · exact mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h1'))
    have h2 : (1 - α 0) * (1 - α 1) = θ 2 := by
      have hid : (1 - α 0) * (1 - α 1) = 1 - α 0 - (1 - α 0) * α 1 := by ring
      rw [hid, h1, h0]
      linarith
    rw [h2, h1, h0]
  · refine filippovSet_eq_stepFilippovSet_of_atMostOneZero isCompleteSignPartition_example1 f c x u
      hcl fun j₁ hj₁ j₂ hj₂ ↦ ?_
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd ⟨hj₁, hj₂⟩ hboth
    · exact absurd ⟨hj₂, hj₁⟩ hboth
    · rfl

end SignMatrixPSS

/-! ### Section 4: Equivalent DCS, nonsmooth DAE, and Table I identities -/

section EquivalentDCSAndTable1

/-- Algebraic equations of the Dynamic Complementarity System (`\label{eq:step_dcs}`):
`\theta_i = \mathrm{stepMultiplier}\,S\,\alpha\,i` together with the parametric LP KKT system
`IsStepKKT (c x) \alpha \lambda^{\mathrm{p}} \lambda^{\mathrm{n}}`. -/
def IsStepDCSAlg {E : Type*} {n_f n_c : ℕ}
    (S : Matrix (Fin n_f) (Fin n_c) ℝ) (c : E → (Fin n_c → ℝ))
    (x : E) (θ : Fin n_f → ℝ) (α lamP lamN : Fin n_c → ℝ) : Prop :=
  (∀ i, θ i = stepMultiplier S α i) ∧
    IsStepKKT (c x) α lamP lamN

/-- Definitional expansion of `IsStepDCSAlg`. -/
theorem isStepDCSAlg_def {E : Type*} {n_f n_c : ℕ}
    (S : Matrix (Fin n_f) (Fin n_c) ℝ) (c : E → (Fin n_c → ℝ))
    (x : E) (θ : Fin n_f → ℝ) (α lamP lamN : Fin n_c → ℝ) :
    IsStepDCSAlg S c x θ α lamP lamN ↔
      (∀ i, θ i = stepMultiplier S α i) ∧ IsStepKKT (c x) α lamP lamN :=
  Iff.rfl

/-- Equivalence (`\label{eq:step_dcs}`) between the step Filippov set `stepFilippovSet` and the
algebraic DCS formulation `IsStepDCSAlg`. -/
theorem isStepDCSAlg_iff_mem_stepFilippovSet {E U V : Type*}
    [AddCommMonoid V] [Module ℝ V] {n_f n_c : ℕ}
    (S : Matrix (Fin n_f) (Fin n_c) ℝ) (f : Fin n_f → E → U → V)
    (c : E → (Fin n_c → ℝ)) (x : E) (u : U) (v : V) :
    v ∈ stepFilippovSet S f c x u ↔
      ∃ θ α lamP lamN, IsStepDCSAlg S c x θ α lamP lamN ∧ v = ∑ i, θ i • f i x u := by
  constructor
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨lamP, lamN, hKKT⟩ := mem_vecStepFun_iff_exists_isStepKKT.mp hα
    exact ⟨stepMultiplier S α, α, lamP, lamN, ⟨fun _ ↦ rfl, hKKT⟩, rfl⟩
  · rintro ⟨θ, α, lamP, lamN, ⟨hθ, hKKT⟩, rfl⟩
    refine ⟨α, mem_vecStepFun_iff_exists_isStepKKT.mpr ⟨lamP, lamN, hKKT⟩, ?_⟩
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hθ i]

/-- Nonsmooth DAE algebraic residual equation (`\label{eq:dcs_step_2}`, `0 = G(x, \theta, \alpha,
\lambda^{\mathrm{p}}, \lambda^{\mathrm{n}})`) formulated with `Complementarity.fischerBurmeisterVec`
as the C-function `\Psi`. -/
noncomputable def IsStepDAEAlg {E : Type*} {n_f n_c : ℕ}
    (S : Matrix (Fin n_f) (Fin n_c) ℝ) (c : E → (Fin n_c → ℝ))
    (x : E) (θ : Fin n_f → ℝ) (α lamP lamN : Fin n_c → ℝ) : Prop :=
  (∀ i, θ i - stepMultiplier S α i = 0) ∧
    (∀ j, c x j - lamP j + lamN j = 0) ∧
    Complementarity.fischerBurmeisterVec lamN α = 0 ∧
    Complementarity.fischerBurmeisterVec lamP (fun j ↦ 1 - α j) = 0

/-- Definitional expansion of `IsStepDAEAlg`. -/
theorem isStepDAEAlg_def {E : Type*} {n_f n_c : ℕ}
    (S : Matrix (Fin n_f) (Fin n_c) ℝ) (c : E → (Fin n_c → ℝ))
    (x : E) (θ : Fin n_f → ℝ) (α lamP lamN : Fin n_c → ℝ) :
    IsStepDAEAlg S c x θ α lamP lamN ↔
      (∀ i, θ i - stepMultiplier S α i = 0) ∧
        (∀ j, c x j - lamP j + lamN j = 0) ∧
        Complementarity.fischerBurmeisterVec lamN α = 0 ∧
        Complementarity.fischerBurmeisterVec lamP (fun j ↦ 1 - α j) = 0 :=
  Iff.rfl

/-- Exact equivalence (`\label{eq:dcs_step_2}`) between the Fischer–Burmeister nonsmooth DAE
residuals `IsStepDAEAlg` and the DCS algebraic conditions `IsStepDCSAlg`. -/
theorem isStepDAEAlg_iff_isStepDCSAlg {E : Type*} {n_f n_c : ℕ}
    (S : Matrix (Fin n_f) (Fin n_c) ℝ) (c : E → (Fin n_c → ℝ))
    (x : E) (θ : Fin n_f → ℝ) (α lamP lamN : Fin n_c → ℝ) :
    IsStepDAEAlg S c x θ α lamP lamN ↔ IsStepDCSAlg S c x θ α lamP lamN := by
  rw [isStepDAEAlg_def, isStepDCSAlg_def, isStepKKT_def,
    Complementarity.fischerBurmeisterVec_eq_zero_iff,
    Complementarity.fischerBurmeisterVec_eq_zero_iff,
    Complementarity.isNCPSolution_iff, Complementarity.isNCPSolution_iff]
  constructor
  · rintro ⟨hθ, hlag, hfbN, hfbP⟩
    exact ⟨fun i ↦ sub_eq_zero.mp (hθ i), fun j ↦ by linarith [hlag j], hfbN, hfbP⟩
  · rintro ⟨hθ, hlag, hncpN, hncpP⟩
    exact ⟨fun i ↦ sub_eq_zero.mpr (hθ i), fun j ↦ by linarith [hlag j], hncpN, hncpP⟩

/-- Table I (`\label{tab:step_summary}`), intersection
`A \cap B = \{x \mid c_1(x) > 0, c_2(x) > 0\}`:
`\theta = \alpha_1 \alpha_2 \in \gamma(\min(c_1(x), c_2(x)))`. -/
theorem table1_inter {E : Type*} {c : E → (Fin 2 → ℝ)} {x : E} {α : Fin 2 → ℝ}
    (hα : α ∈ vecStepFun (c x)) :
    stepMultiplier (Matrix.of ![![1, 1]]) α 0 = α 0 * α 1 ∧
      α 0 * α 1 ∈ stepFun (min (c x 0) (c x 1)) := by
  have hact : activeSwitchIndices (Matrix.of ![![1, 1]]) 0 = Finset.univ := by
    ext j; fin_cases j <;> simp [activeSwitchIndices]
  have hmult : stepMultiplier (Matrix.of ![![1, 1]]) α 0 = α 0 * α 1 := by
    rw [stepMultiplier_def, hact, Fin.prod_univ_two]
    simp
  refine ⟨hmult, mem_stepFun_iff.mpr ?_⟩
  have h0 := mem_stepFun_iff.mp (hα 0)
  have h1 := mem_stepFun_iff.mp (hα 1)
  have hle1 : α 0 * α 1 ≤ 1 := by
    calc
      α 0 * α 1 ≤ 1 * α 1 := mul_le_mul_of_nonneg_right h0.2.1 h1.1
      _ = α 1 := one_mul _
      _ ≤ 1 := h1.2.1
  refine ⟨mul_nonneg h0.1 h1.1, hle1, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [lt_min_iff] at hpos
    rw [h0.2.2.1 hpos.1, h1.2.2.1 hpos.2, mul_one]
  · rw [min_lt_iff] at hneg
    rcases hneg with hn0 | hn1
    · rw [h0.2.2.2 hn0, zero_mul]
    · rw [h1.2.2.2 hn1, mul_zero]

/-- Table I (`\label{tab:step_summary}`), complement interior
`\mathrm{int}(\R^{n_x} \setminus A) = \{x \mid c_1(x) < 0\}`:
`\theta = 1 - \alpha_1 \in \gamma(-c_1(x))`. -/
theorem table1_compl {E : Type*} {c : E → (Fin 1 → ℝ)} {x : E} {α : Fin 1 → ℝ}
    (hα : α ∈ vecStepFun (c x)) :
    stepMultiplier (Matrix.of ![![-1]]) α 0 = 1 - α 0 ∧
      1 - α 0 ∈ stepFun (-c x 0) := by
  have hact : activeSwitchIndices (Matrix.of ![![-1]]) 0 = Finset.univ := by
    ext j; fin_cases j; simp [activeSwitchIndices]
  have hmult : stepMultiplier (Matrix.of ![![-1]]) α 0 = 1 - α 0 := by
    rw [stepMultiplier_def, hact, Fin.prod_univ_one]
    simp only [Matrix.of_apply, Matrix.cons_val_zero]
    ring
  refine ⟨hmult, mem_stepFun_iff.mpr ?_⟩
  have h0 := mem_stepFun_iff.mp (hα 0)
  refine ⟨sub_nonneg.mpr h0.2.1, by linarith [h0.1], fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [h0.2.2.2 (neg_pos.mp hpos), sub_zero]
  · rw [h0.2.2.1 (neg_lt_zero.mp hneg), sub_self]

/-- Table I (`\label{tab:step_summary}`), general union
`A \cup B = \{x \mid \max(c_1(x), c_2(x)) > 0\}`:
`\alpha_1 + \alpha_2 - \alpha_1 \alpha_2 \in \gamma(\max(c_1(x), c_2(x)))`. -/
theorem table1_union_general {E : Type*} {c : E → (Fin 2 → ℝ)} {x : E} {α : Fin 2 → ℝ}
    (hα : α ∈ vecStepFun (c x)) :
    α 0 + α 1 - α 0 * α 1 ∈ stepFun (max (c x 0) (c x 1)) := by
  have h0 := mem_stepFun_iff.mp (hα 0)
  have h1 := mem_stepFun_iff.mp (hα 1)
  rw [mem_stepFun_iff]
  refine ⟨?_, ?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · nlinarith
  · nlinarith
  · rw [lt_max_iff] at hpos
    rcases hpos with hp0 | hp1
    · rw [h0.2.2.1 hp0]; ring
    · rw [h1.2.2.1 hp1]; ring
  · rw [max_lt_iff] at hneg
    rw [h0.2.2.2 hneg.1, h1.2.2.2 hneg.2]; ring

/-- Table I (`\label{tab:step_summary}`), disjoint union (`\alpha_1 \alpha_2 = 0`):
`\alpha_1 + \alpha_2 \in \gamma(\max(c_1(x), c_2(x)))`. -/
theorem table1_union_of_disjoint {E : Type*} {c : E → (Fin 2 → ℝ)} {x : E} {α : Fin 2 → ℝ}
    (hα : α ∈ vecStepFun (c x)) (hdisj : α 0 * α 1 = 0) :
    α 0 + α 1 ∈ stepFun (max (c x 0) (c x 1)) := by
  have hgen := table1_union_general hα
  rwa [hdisj, sub_zero] at hgen

/-- Table I (`\label{tab:step_summary}`), general set difference
`A \setminus B = \{x \mid c_1(x) > 0, c_2(x) < 0\}`:
`\alpha_1 - \alpha_1 \alpha_2 = \alpha_1(1 - \alpha_2) \in \gamma(\min(c_1(x), -c_2(x)))`. -/
theorem table1_sdiff_general {E : Type*} {c : E → (Fin 2 → ℝ)} {x : E} {α : Fin 2 → ℝ}
    (hα : α ∈ vecStepFun (c x)) :
    stepMultiplier (Matrix.of ![![1, -1]]) α 0 = α 0 - α 0 * α 1 ∧
      α 0 - α 0 * α 1 ∈ stepFun (min (c x 0) (-c x 1)) := by
  have hact : activeSwitchIndices (Matrix.of ![![1, -1]]) 0 = Finset.univ := by
    ext j; fin_cases j <;> simp [activeSwitchIndices]
  have hmult : stepMultiplier (Matrix.of ![![1, -1]]) α 0 = α 0 - α 0 * α 1 := by
    rw [stepMultiplier_def, hact, Fin.prod_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h0 := mem_stepFun_iff.mp (hα 0)
  have h1 := mem_stepFun_iff.mp (hα 1)
  refine ⟨hmult, mem_stepFun_iff.mpr ⟨?_, ?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩⟩
  · nlinarith
  · nlinarith
  · rw [lt_min_iff] at hpos
    rw [h0.2.2.1 hpos.1, h1.2.2.2 (neg_pos.mp hpos.2)]; ring
  · rw [min_lt_iff] at hneg
    rcases hneg with hn0 | hn1
    · rw [h0.2.2.2 hn0]; ring
    · rw [h1.2.2.1 (neg_lt_zero.mp hn1)]; ring

/-- Table I (`\label{tab:step_summary}`), nested set difference (`\alpha_1 \alpha_2 = \alpha_2`):
`\alpha_1 - \alpha_2 \in \gamma(\min(c_1(x), -c_2(x)))`. -/
theorem table1_sdiff_of_subset {E : Type*} {c : E → (Fin 2 → ℝ)} {x : E} {α : Fin 2 → ℝ}
    (hα : α ∈ vecStepFun (c x)) (hsub : α 0 * α 1 = α 1) :
    α 0 - α 1 ∈ stepFun (min (c x 0) (-c x 1)) := by
  have hgen := (table1_sdiff_general hα).2
  rwa [hsub] at hgen

end EquivalentDCSAndTable1

end Papers.arxiv_2303_18066
