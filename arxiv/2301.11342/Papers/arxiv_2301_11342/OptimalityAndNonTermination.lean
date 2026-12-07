module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Stefan Leue, Tobias Sutter,
   "A Robust Optimisation Perspective on Counterexample-Guided Repair of Neural Networks",
   arXiv:2301.11342 (v2), https://arxiv.org/abs/2301.11342v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11342.ProblemFormulation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimality on Termination and Non-Termination of Counterexample-Guided Repair

This module formalizes Sections 4.1, 4.2, 4.6 and Appendices A.1, A.2, A.5 of Boetius, Leue, and
Sutter (`arXiv:2301.11342v2`), establishing optimality on termination for counterexample-guided
repair (CGR) and constructing explicit non-terminating CGR executions.

## Main declarations

* `Papers.arxiv_2301_11342.cgr_local_optimal_on_termination`,
  `Papers.arxiv_2301_11342.cgr_global_optimal_on_termination`,
  `Papers.arxiv_2301_11342.robust_cgr_local_optimal_on_termination`,
  `Papers.arxiv_2301_11342.robust_cgr_global_optimal_on_termination`: optimality of the terminal
  iterate for repair problems and general robust optimisation problems.
* `Papers.arxiv_2301_11342.lemmaA1RepairProblem`,
  `Papers.arxiv_2301_11342.lemmaA1_global_step_divergence`,
  `Papers.arxiv_2301_11342.lemmaA1_no_global_terminating_run`,
  `Papers.arxiv_2301_11342.lemmaA1_global_non_termination`,
  `Papers.arxiv_2301_11342.lemmaA1_unique_global_min`,
  `Papers.arxiv_2301_11342.lemmaA1_unique_local_min`,
  `Papers.arxiv_2301_11342.lemmaA1_local_terminating_run_exists`: one-dimensional ReLU repair
  problem illustrating divergence under global `CR_k` minimisers despite a unique global and local
  optimum at `-1` and a 2-step terminating run under local `CR_k` minimisers.
* `Papers.arxiv_2301_11342.prop32RepairProblem`,
  `Papers.arxiv_2301_11342.prop32_non_termination`,
  `Papers.arxiv_2301_11342.prop32_terminating_run_exists`,
  `Papers.arxiv_2301_11342.prop32_infeasible_of_neg_nonneg`,
  `Papers.arxiv_2301_11342.prop32_converging_non_terminating_run`: two-parameter ReLU
  non-termination, infeasibility of the second quadrant, existence of a terminating execution, and
  a non-terminating execution converging to `![0, 2]`.
* `Papers.arxiv_2301_11342.example1MLPSpec`, `Papers.arxiv_2301_11342.example1Params`,
  `Papers.arxiv_2301_11342.example1MLPSpec_realize_eq`,
  `Papers.arxiv_2301_11342.example1RepairProblem`,
  `Papers.arxiv_2301_11342.example1_non_termination`,
  `Papers.arxiv_2301_11342.example1_no_global_terminating_run`,
  `Papers.arxiv_2301_11342.example1_unique_global_min`,
  `Papers.arxiv_2301_11342.example1_local_terminating_run_exists`: 2-hidden-layer ReLU FCNN
  instance, its diverging CGR execution, non-existence of global terminating runs, unique global
  optimum, and a 2-step terminating run under local `CR_k` minimisers.
* `Papers.arxiv_2301_11342.prop35RepairProblem`,
  `Papers.arxiv_2301_11342.prop35_early_exit_global_non_termination`,
  `Papers.arxiv_2301_11342.prop35_early_exit_non_termination`,
  `Papers.arxiv_2301_11342.prop35_cr_unique_local_min`,
  `Papers.arxiv_2301_11342.prop35_theta_tendsto_half`,
  `Papers.arxiv_2301_11342.prop35_half_not_feasible`,
  `Papers.arxiv_2301_11342.prop35_unique_global_min`: non-termination, unique `CR_k` local
  minimisers, and convergence to an infeasible point `1 / 2` under an early-exit verifier on
  `[0, 1]`.

## Source correspondence

* Section 4.1, Appendix A.1, Proposition 4.1:
  `IsRobustCgrStepSequence`, `IsRobustCgrTerminatingRun`, `IsRobustCgrGlobalStepSequence`,
  `IsRobustCgrGlobalTerminatingRun`, `robust_cgr_local_optimal_on_termination`,
  `robust_cgr_global_optimal_on_termination`, `cgr_local_optimal_on_termination`,
  `cgr_global_optimal_on_termination`.
* Appendix A.2, Lemma A.1, Equations (14)–(19) (with Eq. (15)), and Remark A.2: `lemmaA1Net`,
  `lemmaA1FSat`, `lemmaA1Objective`,
  `lemmaA1Property`, `lemmaA1RepairProblem`, `lemmaA1_global_step_divergence`,
  `lemmaA1_no_global_terminating_run`, `lemmaA1_global_non_termination`,
  `lemmaA1_unique_global_min`, `lemmaA1_unique_local_min`, `lemmaA1_local_terminating_run_exists`.
* Section 4.2, Appendix A.2, Proposition 4.2, Equations (10),
  (20)–(23), and Remark A.3: `prop32Net`, `prop32Objective`, `prop32RepairProblem`,
  `prop32_non_termination`, `prop32_terminating_run_exists`, `prop32_infeasible_of_neg_nonneg`,
  `prop32_converging_non_terminating_run`.
* Section 4.2, Appendix A.2.1, Example 1, Equation (11),
  and Figure 7: `example1MLPSpec`, `example1Params`,
  `example1MLPSpec_realize_eq`, `example1RepairProblem`, `example1_non_termination`,
  `example1_no_global_terminating_run`, `example1_unique_global_min`,
  `example1_local_terminating_run_exists`.
* Section 4.6, Appendix A.5, Proposition 4.5, Equations
  (27)–(30): `prop35Net`, `prop35FSat`, `prop35Objective`, `prop35Property`, `prop35RepairProblem`,
  `prop35Theta`, `prop35Counterexample`, `prop35_early_exit_global_non_termination`,
  `prop35_early_exit_non_termination`, `prop35_cr_unique_local_min`, `prop35_theta_tendsto_half`,
  `prop35_half_not_feasible`, `prop35_unique_global_min`.

## Formalization Notes

* Appendix A.2 (`main.tex:1916-1917`, `2068-2079`): under Algorithm 1's literal local-minimiser
  step, `θ^{(1)} = -1` is a valid local minimiser of `CR_1` (`lemmaA1_local_terminating_run`),
  and likewise `θ^{(1)} = 1` is a valid local minimiser of `CR_1` for Example 1
  (`example1_local_terminating_run`; see `README.md#formalization-notes` §3), whereas the
  divergence claim holds for global minimisers of `CR_N` (`lemmaA1_global_step_divergence`,
  `example1_no_global_terminating_run`).
-/

public section

namespace Papers.arxiv_2301_11342

/-! ### Section 4.1 & Appendix A.1: Optimality on Termination -/

/-- A `K`-step prefix of Algorithm 1 generalised to a robust optimisation problem `P`
(local-minimiser scenario subproblems `SP` and maximal constraint violation on
`P.uncertaintySet`). -/
def IsRobustCgrStepSequence {Θ X : Type*} [TopologicalSpace Θ]
    (P : RobustProblem Θ X) (v : ℕ → Θ) (d : ℕ → X) (K : ℕ) : Prop :=
  ∀ k < K, IsScenarioLocalMin P (fun i : Fin k => d i.1) (v k) ∧
    d k ∈ P.uncertaintySet ∧ IsMinOn (fun d' => P.constraint (v k) d') P.uncertaintySet (d k)

/-- Unfolding lemma for `IsRobustCgrStepSequence`. -/
theorem isRobustCgrStepSequence_iff {Θ X : Type*} [TopologicalSpace Θ]
    {P : RobustProblem Θ X} {v : ℕ → Θ} {d : ℕ → X} {K : ℕ} :
    IsRobustCgrStepSequence P v d K ↔
      ∀ k < K, IsScenarioLocalMin P (fun i : Fin k => d i.1) (v k) ∧
        d k ∈ P.uncertaintySet ∧
        IsMinOn (fun d' => P.constraint (v k) d') P.uncertaintySet (d k) :=
  Iff.rfl

/-- A terminating execution of Algorithm 1 for a general robust optimisation problem `P`
after `nBar ≥ 1` iterations. -/
def IsRobustCgrTerminatingRun {Θ X : Type*} [TopologicalSpace Θ]
    (P : RobustProblem Θ X) (v : ℕ → Θ) (d : ℕ → X) (nBar : ℕ) : Prop :=
  1 ≤ nBar ∧ IsRobustCgrStepSequence P v d nBar ∧
    (∀ k : ℕ, k + 1 < nBar → P.constraint (v k) (d k) < 0) ∧
    0 ≤ P.constraint (v (nBar - 1)) (d (nBar - 1))

/-- Unfolding lemma for `IsRobustCgrTerminatingRun`. -/
theorem isRobustCgrTerminatingRun_iff {Θ X : Type*} [TopologicalSpace Θ]
    {P : RobustProblem Θ X} {v : ℕ → Θ} {d : ℕ → X} {nBar : ℕ} :
    IsRobustCgrTerminatingRun P v d nBar ↔
      1 ≤ nBar ∧ IsRobustCgrStepSequence P v d nBar ∧
        (∀ k : ℕ, k + 1 < nBar → P.constraint (v k) (d k) < 0) ∧
        0 ≤ P.constraint (v (nBar - 1)) (d (nBar - 1)) :=
  Iff.rfl

/-- A `K`-step prefix of Algorithm 1 for a general robust optimisation problem `P` using global
minimisers of the scenario subproblems `SP`. -/
def IsRobustCgrGlobalStepSequence {Θ X : Type*}
    (P : RobustProblem Θ X) (v : ℕ → Θ) (d : ℕ → X) (K : ℕ) : Prop :=
  ∀ k < K, IsScenarioGlobalMin P (fun i : Fin k => d i.1) (v k) ∧
    d k ∈ P.uncertaintySet ∧ IsMinOn (fun d' => P.constraint (v k) d') P.uncertaintySet (d k)

/-- Unfolding lemma for `IsRobustCgrGlobalStepSequence`. -/
theorem isRobustCgrGlobalStepSequence_iff {Θ X : Type*}
    {P : RobustProblem Θ X} {v : ℕ → Θ} {d : ℕ → X} {K : ℕ} :
    IsRobustCgrGlobalStepSequence P v d K ↔
      ∀ k < K, IsScenarioGlobalMin P (fun i : Fin k => d i.1) (v k) ∧
        d k ∈ P.uncertaintySet ∧
        IsMinOn (fun d' => P.constraint (v k) d') P.uncertaintySet (d k) :=
  Iff.rfl

/-- Every global step sequence for `P` is a local step sequence for `P`. -/
theorem IsRobustCgrGlobalStepSequence.isRobustCgrStepSequence {Θ X : Type*} [TopologicalSpace Θ]
    {P : RobustProblem Θ X} {v : ℕ → Θ} {d : ℕ → X} {K : ℕ}
    (h : IsRobustCgrGlobalStepSequence P v d K) : IsRobustCgrStepSequence P v d K :=
  fun k hk => ⟨(h k hk).1.isScenarioLocalMin, (h k hk).2⟩

/-- A terminating execution of Algorithm 1 for a general robust optimisation problem `P` using
global minimisers of the scenario subproblems `SP`. -/
def IsRobustCgrGlobalTerminatingRun {Θ X : Type*}
    (P : RobustProblem Θ X) (v : ℕ → Θ) (d : ℕ → X) (nBar : ℕ) : Prop :=
  1 ≤ nBar ∧ IsRobustCgrGlobalStepSequence P v d nBar ∧
    (∀ k : ℕ, k + 1 < nBar → P.constraint (v k) (d k) < 0) ∧
    0 ≤ P.constraint (v (nBar - 1)) (d (nBar - 1))

/-- Unfolding lemma for `IsRobustCgrGlobalTerminatingRun`. -/
theorem isRobustCgrGlobalTerminatingRun_iff {Θ X : Type*}
    {P : RobustProblem Θ X} {v : ℕ → Θ} {d : ℕ → X} {nBar : ℕ} :
    IsRobustCgrGlobalTerminatingRun P v d nBar ↔
      1 ≤ nBar ∧ IsRobustCgrGlobalStepSequence P v d nBar ∧
        (∀ k : ℕ, k + 1 < nBar → P.constraint (v k) (d k) < 0) ∧
        0 ≤ P.constraint (v (nBar - 1)) (d (nBar - 1)) :=
  Iff.rfl

/-- Every global terminating run for `P` is a local terminating run for `P`. -/
theorem IsRobustCgrGlobalTerminatingRun.isRobustCgrTerminatingRun {Θ X : Type*}
    [TopologicalSpace Θ] {P : RobustProblem Θ X} {v : ℕ → Θ} {d : ℕ → X} {nBar : ℕ}
    (h : IsRobustCgrGlobalTerminatingRun P v d nBar) : IsRobustCgrTerminatingRun P v d nBar :=
  ⟨h.1, h.2.1.isRobustCgrStepSequence, h.2.2⟩

/-- Local optimality on termination for general robust optimisation problems: whenever Algorithm 1
terminates after `nBar` iterations on `P`, the terminal iterate `v (nBar - 1)` is a local
minimiser of `P`. -/
theorem robust_cgr_local_optimal_on_termination {Θ X : Type*} [TopologicalSpace Θ]
    {P : RobustProblem Θ X} {v : ℕ → Θ} {d : ℕ → X} {nBar : ℕ}
    (hterm : IsRobustCgrTerminatingRun P v d nBar) :
    IsRobustLocalMin P (v (nBar - 1)) := by
  obtain ⟨hnBar, hseq, _, hnonneg⟩ := isRobustCgrTerminatingRun_iff.1 hterm
  have hk₀ : nBar - 1 < nBar := Nat.sub_lt hnBar Nat.one_pos
  obtain ⟨hscen, _, hd_min⟩ := (isRobustCgrStepSequence_iff.1 hseq) (nBar - 1) hk₀
  obtain ⟨hmem_scen, hmin_scen⟩ := isScenarioLocalMin_iff.1 hscen
  have hfeas : v (nBar - 1) ∈ robustFeasibleSet P := by
    rw [mem_robustFeasibleSet_iff]
    exact ⟨(mem_scenarioFeasibleSet_iff.1 hmem_scen).1, fun d' hd' => hnonneg.trans (hd_min hd')⟩
  have hsub : robustFeasibleSet P ⊆ scenarioFeasibleSet P (fun i : Fin (nBar - 1) => d i.1) := by
    refine robustFeasibleSet_subset_scenarioFeasibleSet P fun i => ?_
    exact ((isRobustCgrStepSequence_iff.1 hseq) i.1 (lt_trans i.2 hk₀)).2.1
  exact isRobustLocalMin_iff.2 ⟨hfeas, hmin_scen.mono hsub⟩

/-- Global optimality on termination for general robust optimisation problems: whenever Algorithm 1
terminates after `nBar` iterations on `P` using global minimisers of `SP`, the terminal iterate
`v (nBar - 1)` is a global minimiser of `P`. -/
theorem robust_cgr_global_optimal_on_termination {Θ X : Type*}
    {P : RobustProblem Θ X} {v : ℕ → Θ} {d : ℕ → X} {nBar : ℕ}
    (hterm : IsRobustCgrGlobalTerminatingRun P v d nBar) :
    IsRobustGlobalMin P (v (nBar - 1)) := by
  obtain ⟨hnBar, hseq, _, hnonneg⟩ := isRobustCgrGlobalTerminatingRun_iff.1 hterm
  have hk₀ : nBar - 1 < nBar := Nat.sub_lt hnBar Nat.one_pos
  obtain ⟨hscen, _, hd_min⟩ := (isRobustCgrGlobalStepSequence_iff.1 hseq) (nBar - 1) hk₀
  obtain ⟨hmem_scen, hmin_scen⟩ := isScenarioGlobalMin_iff.1 hscen
  have hfeas : v (nBar - 1) ∈ robustFeasibleSet P := by
    rw [mem_robustFeasibleSet_iff]
    exact ⟨(mem_scenarioFeasibleSet_iff.1 hmem_scen).1, fun d' hd' => hnonneg.trans (hd_min hd')⟩
  have hsub : robustFeasibleSet P ⊆ scenarioFeasibleSet P (fun i : Fin (nBar - 1) => d i.1) := by
    refine robustFeasibleSet_subset_scenarioFeasibleSet P fun i => ?_
    exact ((isRobustCgrGlobalStepSequence_iff.1 hseq) i.1 (lt_trans i.2 hk₀)).2.1
  exact isRobustGlobalMin_iff.2 ⟨hfeas, hmin_scen.of_subset hsub⟩

/-- Local optimality on termination for neural network repair: whenever Algorithm 1 terminates after
`nBar` iterations on `R` equipped with a satisfaction function `R.fSat`, the terminal network
`R.net (θ (nBar - 1))` satisfies `R.property` and `θ (nBar - 1)` is a local minimiser of `R`. -/
theorem cgr_local_optimal_on_termination {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hterm : IsCgrTerminatingRun R θ x nBar) :
    ModelsProperty (R.net (θ (nBar - 1))) R.property ∧ IsRepairLocalMin R (θ (nBar - 1)) := by
  obtain ⟨hnBar, hseq, _, hnonneg⟩ := isCgrTerminatingRun_iff.1 hterm
  have hk₀ : nBar - 1 < nBar := Nat.sub_lt hnBar Nat.one_pos
  obtain ⟨hcr, hv⟩ := (isCgrStepSequence_iff.1 hseq) (nBar - 1) hk₀
  have hmodels : ModelsProperty (R.net (θ (nBar - 1))) R.property :=
    (modelsProperty_iff_isGlobalMinV_nonneg hf hv).2 hnonneg
  have hfeas : θ (nBar - 1) ∈ repairFeasibleSet R :=
    (mem_repairFeasibleSet_iff_modelsProperty hf).2 hmodels
  have hsub : repairFeasibleSet R ⊆ crFeasibleSet R (fun i : Fin (nBar - 1) => x i.1) := by
    refine repairFeasibleSet_subset_crFeasibleSet R fun i => ?_
    exact (isGlobalMinV_iff.1 ((isCgrStepSequence_iff.1 hseq) i.1 (lt_trans i.2 hk₀)).2).1
  exact ⟨hmodels, isRepairLocalMin_iff.2 ⟨hfeas, (isLocalMinCR_iff.1 hcr).2.mono hsub⟩⟩

/-- Global optimality on termination for neural network repair: whenever Algorithm 1 terminates
after `nBar` iterations using global minimisers of `CR_k`, the terminal parameter `θ (nBar - 1)` is
a global minimiser of `R`. -/
theorem cgr_global_optimal_on_termination {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrGlobalTerminatingRun R θ x nBar) :
    IsRepairGlobalMin R (θ (nBar - 1)) := by
  obtain ⟨hnBar, hseq, _, hnonneg⟩ := hterm
  have hk₀ : nBar - 1 < nBar := Nat.sub_lt hnBar Nat.one_pos
  obtain ⟨hcr, hv⟩ := hseq (nBar - 1) hk₀
  obtain ⟨_, hx_min⟩ := isGlobalMinV_iff.1 hv
  have hfeas : θ (nBar - 1) ∈ repairFeasibleSet R := by
    rw [mem_repairFeasibleSet_iff]
    exact fun x' hx' => hnonneg.trans (hx_min hx')
  have hsub : repairFeasibleSet R ⊆ crFeasibleSet R (fun i : Fin (nBar - 1) => x i.1) := by
    refine repairFeasibleSet_subset_crFeasibleSet R fun i => ?_
    exact (isGlobalMinV_iff.1 (hseq i.1 (lt_trans i.2 hk₀)).2).1
  exact isRepairGlobalMin_iff.2 ⟨hfeas, (isGlobalMinCR_iff.1 hcr).2.of_subset hsub⟩

/-! ### Appendix A.2: One-Dimensional Non-Termination Construction (Lemma A.1) -/

/-- The 1-parameter, 1-input, 2-output ReLU network `x ↦ [ReLU(-θ), ReLU(θ - x₀)]ᵀ`. -/
def lemmaA1Net (θ : ℝ) (x : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![reluScalar (-θ), reluScalar (θ - x 0)]

/-- First output coordinate of `lemmaA1Net`. -/
@[simp]
theorem lemmaA1Net_zero (θ : ℝ) (x : Fin 1 → ℝ) :
    lemmaA1Net θ x 0 = reluScalar (-θ) := by rfl

/-- Second output coordinate of `lemmaA1Net`. -/
@[simp]
theorem lemmaA1Net_one (θ : ℝ) (x : Fin 1 → ℝ) :
    lemmaA1Net θ x 1 = reluScalar (θ - x 0) := by rfl

/-- The satisfaction function `y ↦ y₁ + y₀ - 1` on `ℝ²`. -/
def lemmaA1FSat (y : Fin 2 → ℝ) : ℝ :=
  y 1 + y 0 - 1

/-- Unfolding lemma for `lemmaA1FSat`. -/
theorem lemmaA1FSat_def (y : Fin 2 → ℝ) :
    lemmaA1FSat y = y 1 + y 0 - 1 := by rfl

/-- Evaluation of `lemmaA1FSat` on `lemmaA1Net θ x`. -/
@[simp]
theorem lemmaA1FSat_lemmaA1Net (θ : ℝ) (x : Fin 1 → ℝ) :
    lemmaA1FSat (lemmaA1Net θ x) = reluScalar (θ - x 0) + reluScalar (-θ) - 1 := by rfl

/-- The repair objective `θ ↦ lemmaA1Net θ 0 0` (`= ReLU(-θ)`). -/
def lemmaA1Objective (θ : ℝ) : ℝ :=
  lemmaA1Net θ 0 0

/-- Evaluation of `lemmaA1Objective`. -/
@[simp]
theorem lemmaA1Objective_eq (θ : ℝ) :
    lemmaA1Objective θ = reluScalar (-θ) := by rfl

/-- The unbounded input-set property `(Set.univ, {y | 0 ≤ lemmaA1FSat y})`. -/
def lemmaA1Property : Property 1 2 :=
  ⟨Set.univ, {y | 0 ≤ lemmaA1FSat y}⟩

/-- `lemmaA1FSat` is a satisfaction function for `lemmaA1Property`. -/
theorem lemmaA1Property_isSatisfactionFunction :
    IsSatisfactionFunction lemmaA1Property lemmaA1FSat := by
  exact fun _ => Iff.rfl

/-- The one-dimensional repair problem `R` from the non-termination lemma. -/
def lemmaA1RepairProblem : RepairProblem ℝ 1 2 where
  net := lemmaA1Net
  property := lemmaA1Property
  fSat := lemmaA1FSat
  objective := lemmaA1Objective

private theorem reluScalar_le_zero_iff {z : ℝ} : reluScalar z ≤ 0 ↔ z ≤ 0 := by
  rw [reluScalar_def]
  exact max_le_iff.trans (and_iff_right le_rfl)

private theorem one_le_reluScalar_iff {z : ℝ} : 1 ≤ reluScalar z ↔ 1 ≤ z := by
  rw [reluScalar_def]
  constructor
  · intro h
    rcases le_max_iff.1 h with h1 | h2
    · linarith
    · exact h2
  · intro h
    exact le_max_of_le_right h

private theorem lemmaA1_le_x_of_nonneg {θ : ℝ} {x : Fin 1 → ℝ} (hθ : 0 ≤ θ)
    (hv : IsGlobalMinV (lemmaA1Net θ) lemmaA1Property lemmaA1FSat x) :
    θ ≤ x 0 := by
  have hmin := (isGlobalMinV_iff.1 hv).2 (Set.mem_univ (fun _ => θ))
  change lemmaA1FSat (lemmaA1Net θ x) ≤ lemmaA1FSat (lemmaA1Net θ (fun _ => θ)) at hmin
  simp only [lemmaA1FSat_lemmaA1Net, sub_self, reluScalar_of_nonpos le_rfl,
    reluScalar_of_nonpos (neg_nonpos.2 hθ), add_zero] at hmin
  have hle : reluScalar (θ - x 0) ≤ 0 := by linarith
  exact sub_nonpos.1 (reluScalar_le_zero_iff.1 hle)

private theorem lemmaA1_global_step_invariant {θ : ℕ → ℝ} {x : ℕ → (Fin 1 → ℝ)} {K : ℕ}
    (hseq : IsCgrGlobalStepSequence lemmaA1RepairProblem θ x K) :
    ∀ k < K, 0 ≤ θ k ∧ θ k ≤ x k 0 ∧ (∀ j ≤ k, x j 0 ≤ x k 0) := by
  intro k
  induction k with
  | zero =>
    intro h0
    obtain ⟨hcr, hv⟩ := hseq 0 h0
    have h0_mem : (0 : ℝ) ∈ crFeasibleSet lemmaA1RepairProblem (fun i : Fin 0 => x i.1) := by
      simp [crFeasibleSet_zero]
    have hobj := (isGlobalMinCR_iff.1 hcr).2 h0_mem
    change lemmaA1Objective (θ 0) ≤ lemmaA1Objective 0 at hobj
    simp only [lemmaA1Objective_eq, neg_zero, reluScalar_of_nonpos le_rfl] at hobj
    have hθ0 : 0 ≤ θ 0 := neg_nonpos.1 (reluScalar_le_zero_iff.1 hobj)
    have hx0 : θ 0 ≤ x 0 0 := lemmaA1_le_x_of_nonneg hθ0 hv
    exact ⟨hθ0, hx0, fun j hj => by rw [Nat.eq_zero_of_le_zero hj]⟩
  | succ m ih =>
    intro hm1
    obtain ⟨hθm, hxm, hmono⟩ := ih (Nat.lt_of_succ_lt hm1)
    obtain ⟨hcr, hv⟩ := hseq (m + 1) hm1
    have hcand_mem :
        x m 0 + 1 ∈ crFeasibleSet lemmaA1RepairProblem (fun i : Fin (m + 1) => x i.1) := by
      rw [mem_crFeasibleSet_iff]
      intro i
      change 0 ≤ lemmaA1FSat (lemmaA1Net (x m 0 + 1) (x i.1))
      rw [lemmaA1FSat_lemmaA1Net]
      have hxi : x i.1 0 ≤ x m 0 := hmono i.1 (Nat.lt_succ_iff.1 i.2)
      have hge1 : 1 ≤ x m 0 + 1 - x i.1 0 := by linarith
      have hrelu : 1 ≤ reluScalar (x m 0 + 1 - x i.1 0) := one_le_reluScalar_iff.2 hge1
      have hnonneg : 0 ≤ reluScalar (-(x m 0 + 1)) := reluScalar_nonneg _
      linarith
    have hobj := (isGlobalMinCR_iff.1 hcr).2 hcand_mem
    change lemmaA1Objective (θ (m + 1)) ≤ lemmaA1Objective (x m 0 + 1) at hobj
    have hneg_cand : -(x m 0 + 1) ≤ 0 := by linarith
    simp only [lemmaA1Objective_eq, reluScalar_of_nonpos hneg_cand] at hobj
    have hθm1 : 0 ≤ θ (m + 1) := neg_nonpos.1 (reluScalar_le_zero_iff.1 hobj)
    have hfeas_m := mem_crFeasibleSet_iff.1 (isGlobalMinCR_iff.1 hcr).1 ⟨m, Nat.lt_succ_self m⟩
    change 0 ≤ lemmaA1FSat (lemmaA1Net (θ (m + 1)) (x m)) at hfeas_m
    rw [lemmaA1FSat_lemmaA1Net, reluScalar_of_nonpos (neg_nonpos.2 hθm1), add_zero] at hfeas_m
    have hstep : x m 0 + 1 ≤ θ (m + 1) := by
      have : 1 ≤ θ (m + 1) - x m 0 := one_le_reluScalar_iff.1 (by linarith)
      linarith
    have hxm1 : θ (m + 1) ≤ x (m + 1) 0 := lemmaA1_le_x_of_nonneg hθm1 hv
    refine ⟨hθm1, hxm1, fun j hj => ?_⟩
    rcases Nat.of_le_succ hj with hjm | rfl
    · exact (hmono j hjm).trans (by linarith)
    · exact le_rfl

/-- Step-by-step divergence along any global-minimiser CGR prefix on `lemmaA1RepairProblem`:
`0 ≤ θ k ≤ x k 0` for all `k < K`, and `x k 0 + 1 ≤ θ (k + 1)` with negative satisfaction
`lemmaA1FSat (lemmaA1Net (θ k) (x k)) < 0` for all `k + 1 < K`. -/
theorem lemmaA1_global_step_divergence {θ : ℕ → ℝ} {x : ℕ → (Fin 1 → ℝ)} {K : ℕ}
    (hseq : IsCgrGlobalStepSequence lemmaA1RepairProblem θ x K) :
    (∀ k < K, 0 ≤ θ k ∧ θ k ≤ x k 0) ∧
      (∀ k, k + 1 < K → x k 0 + 1 ≤ θ (k + 1) ∧ lemmaA1FSat (lemmaA1Net (θ k) (x k)) < 0) := by
  have hinv := lemmaA1_global_step_invariant hseq
  refine ⟨fun k hk => ⟨(hinv k hk).1, (hinv k hk).2.1⟩, fun k hk1 => ?_⟩
  have hk : k < K := Nat.lt_of_succ_lt hk1
  obtain ⟨hθk, hxk, _⟩ := hinv k hk
  have hθk1 : 0 ≤ θ (k + 1) := (hinv (k + 1) hk1).1
  have hcr := (hseq (k + 1) hk1).1
  have hfeas := mem_crFeasibleSet_iff.1 (isGlobalMinCR_iff.1 hcr).1 ⟨k, Nat.lt_succ_self k⟩
  change 0 ≤ lemmaA1FSat (lemmaA1Net (θ (k + 1)) (x k)) at hfeas
  rw [lemmaA1FSat_lemmaA1Net, reluScalar_of_nonpos (neg_nonpos.2 hθk1), add_zero] at hfeas
  have hstep : x k 0 + 1 ≤ θ (k + 1) := by
    have : 1 ≤ θ (k + 1) - x k 0 := one_le_reluScalar_iff.1 (by linarith)
    linarith
  have hneg : lemmaA1FSat (lemmaA1Net (θ k) (x k)) < 0 := by
    rw [lemmaA1FSat_lemmaA1Net, reluScalar_of_nonpos (sub_nonpos.2 hxk),
      reluScalar_of_nonpos (neg_nonpos.2 hθk)]
    norm_num
  exact ⟨hstep, hneg⟩

/-- No execution of Algorithm 1 using global `CR_k` minimisers can terminate on
`lemmaA1RepairProblem`. -/
theorem lemmaA1_no_global_terminating_run :
    ¬ ∃ θ x nBar, IsCgrGlobalTerminatingRun lemmaA1RepairProblem θ x nBar := by
  rintro ⟨θ, x, nBar, hnBar, hseq, _, hnonneg⟩
  have hk₀ : nBar - 1 < nBar := Nat.sub_lt hnBar Nat.one_pos
  obtain ⟨hθ, hx⟩ := (lemmaA1_global_step_divergence hseq).1 (nBar - 1) hk₀
  change 0 ≤ lemmaA1FSat (lemmaA1Net (θ (nBar - 1)) (x (nBar - 1))) at hnonneg
  rw [lemmaA1FSat_lemmaA1Net, reluScalar_of_nonpos (sub_nonpos.2 hx),
    reluScalar_of_nonpos (neg_nonpos.2 hθ)] at hnonneg
  linarith

private theorem lemmaA1_nat_crFeasible (k : ℕ) :
    (k : ℝ) ∈ crFeasibleSet lemmaA1RepairProblem (fun i : Fin k => (fun _ => (i.1 : ℝ))) := by
  rw [mem_crFeasibleSet_iff]
  intro i
  change 0 ≤ lemmaA1FSat (lemmaA1Net (k : ℝ) (fun _ => (i.1 : ℝ)))
  rw [lemmaA1FSat_lemmaA1Net]
  have hik : (i.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
  have hge1 : 1 ≤ reluScalar ((k : ℝ) - (i.1 : ℝ)) := one_le_reluScalar_iff.2 (by linarith)
  have hnonneg : 0 ≤ reluScalar (-(k : ℝ)) := reluScalar_nonneg _
  linarith

private theorem lemmaA1_nat_globalMinV (k : ℕ) :
    IsGlobalMinV (lemmaA1Net (k : ℝ)) lemmaA1Property lemmaA1FSat (fun _ => (k : ℝ)) := by
  rw [isGlobalMinV_iff]
  refine ⟨Set.mem_univ _, fun z _ => ?_⟩
  change lemmaA1FSat (lemmaA1Net (k : ℝ) (fun _ => (k : ℝ))) ≤
    lemmaA1FSat (lemmaA1Net (k : ℝ) z)
  have hk0 : -(k : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg k)
  simp only [lemmaA1FSat_lemmaA1Net, sub_self, reluScalar_of_nonpos le_rfl,
    reluScalar_of_nonpos hk0, add_zero]
  have h1 : 0 ≤ reluScalar ((k : ℝ) - z 0) := reluScalar_nonneg _
  have h2 : 0 ≤ reluScalar (-(k : ℝ)) := reluScalar_nonneg _
  linarith

/-- Existence of an infinite CGR run with global `CR_k` minimisers on `lemmaA1RepairProblem`,
given by `θ k = (k : ℝ)` and `x k = fun _ => (k : ℝ)`. -/
theorem lemmaA1_global_non_termination :
    ∃ θ x, IsCgrGlobalInfiniteRun lemmaA1RepairProblem θ x := by
  refine ⟨fun k => (k : ℝ), fun k _ => (k : ℝ), fun k => ?_⟩
  refine ⟨?_, lemmaA1_nat_globalMinV k, ?_⟩
  · rw [isGlobalMinCR_iff]
    refine ⟨lemmaA1_nat_crFeasible k, fun θ' _ => ?_⟩
    change lemmaA1Objective (k : ℝ) ≤ lemmaA1Objective θ'
    have hk0 : -(k : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg k)
    simp only [lemmaA1Objective_eq, reluScalar_of_nonpos hk0]
    exact reluScalar_nonneg _
  · change lemmaA1FSat (lemmaA1Net (k : ℝ) (fun _ => (k : ℝ))) < 0
    have hk0 : -(k : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg k)
    simp only [lemmaA1FSat_lemmaA1Net, sub_self, reluScalar_of_nonpos le_rfl,
      reluScalar_of_nonpos hk0]
    norm_num

/-- Existence of an infinite CGR run on `lemmaA1RepairProblem`. -/
theorem lemmaA1_non_termination :
    ∃ θ x, IsCgrInfiniteRun lemmaA1RepairProblem θ x :=
  let ⟨θ, x, h⟩ := lemmaA1_global_non_termination
  ⟨θ, x, h.isCgrInfiniteRun⟩

private theorem mem_lemmaA1_repairFeasibleSet_iff {θ : ℝ} :
    θ ∈ repairFeasibleSet lemmaA1RepairProblem ↔ θ ≤ -1 := by
  rw [mem_repairFeasibleSet_iff]
  constructor
  · intro h
    have hx := h (fun _ => θ) (Set.mem_univ _)
    change 0 ≤ lemmaA1FSat (lemmaA1Net θ (fun _ => θ)) at hx
    simp only [lemmaA1FSat_lemmaA1Net, sub_self, reluScalar_of_nonpos le_rfl, zero_add] at hx
    have : 1 ≤ -θ := one_le_reluScalar_iff.1 (by linarith)
    linarith
  · intro hθ x _
    change 0 ≤ lemmaA1FSat (lemmaA1Net θ x)
    rw [lemmaA1FSat_lemmaA1Net]
    have h1 : 1 ≤ reluScalar (-θ) := one_le_reluScalar_iff.2 (by linarith)
    have h2 : 0 ≤ reluScalar (θ - x 0) := reluScalar_nonneg _
    linarith

/-- The repair problem `lemmaA1RepairProblem` admits a unique global minimiser at `θ = -1`. -/
theorem lemmaA1_unique_global_min (θ : ℝ) :
    IsRepairGlobalMin lemmaA1RepairProblem θ ↔ θ = -1 := by
  rw [isRepairGlobalMin_iff, mem_lemmaA1_repairFeasibleSet_iff]
  constructor
  · rintro ⟨hθ, hmin⟩
    have hm1_mem : (-1 : ℝ) ∈ repairFeasibleSet lemmaA1RepairProblem :=
      mem_lemmaA1_repairFeasibleSet_iff.2 le_rfl
    have hle := hmin hm1_mem
    change lemmaA1Objective θ ≤ lemmaA1Objective (-1) at hle
    have hpos : 0 ≤ -θ := by linarith
    simp only [lemmaA1Objective_eq, reluScalar_of_nonneg hpos, neg_neg,
      reluScalar_of_nonneg zero_le_one] at hle
    linarith
  · rintro rfl
    refine ⟨le_rfl, fun θ' hθ' => ?_⟩
    have hθ'_le : θ' ≤ -1 := mem_lemmaA1_repairFeasibleSet_iff.1 hθ'
    change lemmaA1Objective (-1) ≤ lemmaA1Objective θ'
    have hpos : 0 ≤ -θ' := by linarith
    simp only [lemmaA1Objective_eq, neg_neg, reluScalar_of_nonneg zero_le_one,
      reluScalar_of_nonneg hpos]
    linarith

/-- The repair problem `lemmaA1RepairProblem` admits a unique local minimiser at `θ = -1`. -/
theorem lemmaA1_unique_local_min (θ : ℝ) :
    IsRepairLocalMin lemmaA1RepairProblem θ ↔ θ = -1 := by
  constructor
  · intro h
    obtain ⟨hfeas, hloc⟩ := isRepairLocalMin_iff.1 h
    have hle : θ ≤ -1 := mem_lemmaA1_repairFeasibleSet_iff.1 hfeas
    by_contra hne
    have hlt : θ < -1 := lt_of_le_of_ne hle hne
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
    obtain ⟨ε, hε, hmin⟩ := hloc
    let θ' : ℝ := min (-1) (θ + ε / 2)
    have hθ'_lt : θ < θ' := lt_min hlt (by linarith)
    have hθ'_le : θ' ≤ -1 := min_le_left _ _
    have hθ'_ball : dist θ' θ < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [min_le_right (-1 : ℝ) (θ + ε / 2)]⟩
    have hobj : lemmaA1Objective θ ≤ lemmaA1Objective θ' :=
      hmin hθ'_ball (mem_lemmaA1_repairFeasibleSet_iff.2 hθ'_le)
    simp only [lemmaA1Objective_eq, reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ -θ),
      reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ -θ')] at hobj
    linarith
  · rintro rfl
    exact ((lemmaA1_unique_global_min (-1)).2 rfl).isRepairLocalMin

/-- When local minimisers of `CR_k` are permitted, `lemmaA1RepairProblem` admits a 2-step
terminating CGR execution via `θ 0 = 0`, `θ 1 = -1`, and `x 0 = x 1 = 0`. -/
theorem lemmaA1_local_terminating_run :
    IsCgrTerminatingRun lemmaA1RepairProblem
      (fun k => if k = 0 then 0 else -1) (fun _ _ => 0) 2 := by
  let θ : ℕ → ℝ := fun k => if k = 0 then 0 else -1
  let x : ℕ → (Fin 1 → ℝ) := fun _ _ => 0
  refine isCgrTerminatingRun_iff.2 ⟨by omega, ?_, ?_, ?_⟩
  · rw [isCgrStepSequence_iff]
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · refine ⟨IsGlobalMinCR.isLocalMinCR ?_, ?_⟩
      · rw [isGlobalMinCR_iff]
        refine ⟨by simp [crFeasibleSet_zero], fun θ' _ => ?_⟩
        change lemmaA1Objective (θ 0) ≤ lemmaA1Objective θ'
        simp only [θ, ↓reduceIte, lemmaA1Objective_eq, neg_zero, reluScalar_of_nonpos le_rfl]
        exact reluScalar_nonneg _
      · change IsGlobalMinV (lemmaA1Net (0 : ℝ)) lemmaA1Property lemmaA1FSat (fun _ => (0 : ℝ))
        simpa only [Nat.cast_zero] using lemmaA1_nat_globalMinV 0
    · refine ⟨?_, ?_⟩
      · rw [isLocalMinCR_iff]
        refine ⟨?_, ?_⟩
        · rw [mem_crFeasibleSet_iff]
          intro i
          fin_cases i
          change 0 ≤ lemmaA1FSat (lemmaA1Net (θ 1) (x 0))
          simp only [θ, x, one_ne_zero, ↓reduceIte, lemmaA1FSat_lemmaA1Net, sub_zero, neg_neg,
            reluScalar_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
            reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
          norm_num
        · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
          filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with θ' hθ'_lt hθ'_mem
          have h0 := mem_crFeasibleSet_iff.1 hθ'_mem ⟨0, Nat.zero_lt_one⟩
          change 0 ≤ lemmaA1FSat (lemmaA1Net θ' (x 0)) at h0
          have hθ'_le : θ' ≤ 0 := le_of_lt hθ'_lt
          simp only [x, lemmaA1FSat_lemmaA1Net, sub_zero, reluScalar_of_nonpos hθ'_le,
            zero_add] at h0
          have h1 : 1 ≤ -θ' := one_le_reluScalar_iff.1 (by linarith)
          change lemmaA1Objective (θ 1) ≤ lemmaA1Objective θ'
          simp only [θ, one_ne_zero, ↓reduceIte, lemmaA1Objective_eq, neg_neg,
            reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
            reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ -θ')]
          linarith
      · rw [isGlobalMinV_iff]
        refine ⟨Set.mem_univ _, fun z _ => ?_⟩
        change lemmaA1FSat (lemmaA1Net (θ 1) (x 1)) ≤ lemmaA1FSat (lemmaA1Net (θ 1) z)
        simp only [θ, x, one_ne_zero, ↓reduceIte, lemmaA1FSat_lemmaA1Net, sub_zero, neg_neg,
          reluScalar_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
          reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), zero_add, sub_self]
        have hnonneg : 0 ≤ reluScalar (-1 - z 0) := reluScalar_nonneg _
        linarith
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    change lemmaA1FSat (lemmaA1Net (θ 0) (x 0)) < 0
    simp only [θ, x, ↓reduceIte, lemmaA1FSat_lemmaA1Net, sub_zero, neg_zero,
      reluScalar_of_nonpos le_rfl]
    norm_num
  · change 0 ≤ lemmaA1FSat (lemmaA1Net (θ (2 - 1)) (x (2 - 1)))
    simp only [θ, x, Nat.reduceSubDiff, one_ne_zero, ↓reduceIte, lemmaA1FSat_lemmaA1Net, sub_zero,
      neg_neg, reluScalar_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
      reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num

/-- Existential form of `lemmaA1_local_terminating_run`. -/
theorem lemmaA1_local_terminating_run_exists :
    ∃ θ x, IsCgrTerminatingRun lemmaA1RepairProblem θ x 2 :=
  ⟨_, _, lemmaA1_local_terminating_run⟩

/-! ### Section 4.2 & Appendix A.2: Non-Termination for General Robust Programs -/

/-- The two-parameter, one-input, two-output ReLU network
`x ↦ [ReLU(θ₀ θ₁), ReLU(θ₀ x₀ + θ₁)]ᵀ`. -/
def prop32Net (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![reluScalar (θ 0 * θ 1), reluScalar (θ 0 * x 0 + θ 1)]

/-- First output coordinate of `prop32Net`. -/
@[simp]
theorem prop32Net_zero (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    prop32Net θ x 0 = reluScalar (θ 0 * θ 1) := by rfl

/-- Second output coordinate of `prop32Net`. -/
@[simp]
theorem prop32Net_one (θ : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    prop32Net θ x 1 = reluScalar (θ 0 * x 0 + θ 1) := by rfl

/-- The repair objective `θ ↦ prop32Net θ 0 0` (`= ReLU(θ₀ θ₁)`). -/
def prop32Objective (θ : Fin 2 → ℝ) : ℝ :=
  prop32Net θ 0 0

/-- Evaluation of `prop32Objective`. -/
@[simp]
theorem prop32Objective_eq (θ : Fin 2 → ℝ) :
    prop32Objective θ = reluScalar (θ 0 * θ 1) := by rfl

/-- Two-parameter ReLU repair problem with objective `θ ↦ ReLU(θ₀ θ₁)` and specification
`y₀ + y₁ ≥ 1` on `ℝ`. -/
def prop32RepairProblem : RepairProblem (Fin 2 → ℝ) 1 2 where
  net := prop32Net
  property := lemmaA1Property
  fSat := lemmaA1FSat
  objective := prop32Objective

private theorem prop32Net_neg_one (t : ℝ) (x : Fin 1 → ℝ) :
    prop32Net ![-1, t] x = lemmaA1Net t x := by
  ext j
  fin_cases j
  · simp [prop32Net, lemmaA1Net]
  · simp [prop32Net, lemmaA1Net, sub_eq_add_neg, add_comm]

/-- Non-termination of Algorithm 1 on `prop32RepairProblem`: `θ k = ![-1, (k : ℝ)]` and
`x k = fun _ => (k : ℝ)` form an infinite global-minimiser CGR execution. -/
theorem prop32_non_termination :
    ∃ θ x, IsCgrGlobalInfiniteRun prop32RepairProblem θ x := by
  refine ⟨fun k => ![-1, (k : ℝ)], fun k _ => (k : ℝ), fun k => ?_⟩
  have hnet : prop32Net ![-1, (k : ℝ)] = lemmaA1Net (k : ℝ) :=
    funext fun x => prop32Net_neg_one (k : ℝ) x
  refine ⟨?_, ?_, ?_⟩
  · rw [isGlobalMinCR_iff]
    refine ⟨?_, fun θ' _ => ?_⟩
    · rw [mem_crFeasibleSet_iff]
      intro i
      change 0 ≤ lemmaA1FSat (prop32Net ![-1, (k : ℝ)] (fun _ => (i.1 : ℝ)))
      rw [hnet]
      exact mem_crFeasibleSet_iff.1 (lemmaA1_nat_crFeasible k) i
    · change prop32Objective ![-1, (k : ℝ)] ≤ prop32Objective θ'
      have hk0 : -(k : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg k)
      simp only [prop32Objective_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_mul, one_mul, reluScalar_of_nonpos hk0]
      exact reluScalar_nonneg _
  · change IsGlobalMinV (prop32Net ![-1, (k : ℝ)]) lemmaA1Property lemmaA1FSat (fun _ => (k : ℝ))
    rw [hnet]
    exact lemmaA1_nat_globalMinV k
  · change lemmaA1FSat (prop32Net ![-1, (k : ℝ)] (fun _ => (k : ℝ))) < 0
    rw [hnet]
    have hk0 : -(k : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg k)
    simp only [lemmaA1FSat_lemmaA1Net, sub_self, reluScalar_of_nonpos le_rfl,
      reluScalar_of_nonpos hk0]
    norm_num

/-- Non-termination of Algorithm 1 (local-minimiser form) on `prop32RepairProblem`. -/
theorem prop32_non_termination_local :
    ∃ θ x, IsCgrInfiniteRun prop32RepairProblem θ x :=
  let ⟨θ, x, h⟩ := prop32_non_termination
  ⟨θ, x, h.isCgrInfiniteRun⟩

/-- Existence of a terminating CGR execution on `prop32RepairProblem`: choosing `θ 0 = ![0, 1]`
and `x 0 = fun _ => 0` terminates in `nBar = 1` iteration. -/
theorem prop32_terminating_run_exists :
    ∃ θ x nBar, IsCgrGlobalTerminatingRun prop32RepairProblem θ x nBar := by
  let θ : ℕ → Fin 2 → ℝ := fun _ => ![0, 1]
  let x : ℕ → Fin 1 → ℝ := fun _ _ => 0
  refine ⟨θ, x, 1, le_rfl, ?_, fun k hk => by omega, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨?_, ?_⟩
    · rw [isGlobalMinCR_iff]
      refine ⟨by simp [crFeasibleSet_zero], fun θ' _ => ?_⟩
      change prop32Objective (θ 0) ≤ prop32Objective θ'
      simp only [θ, prop32Objective_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, reluScalar_of_nonpos le_rfl]
      exact reluScalar_nonneg _
    · rw [isGlobalMinV_iff]
      refine ⟨Set.mem_univ _, fun z _ => ?_⟩
      change lemmaA1FSat (prop32Net (θ 0) (x 0)) ≤ lemmaA1FSat (prop32Net (θ 0) z)
      simp only [θ, x, lemmaA1FSat_def, prop32Net_zero, prop32Net_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, zero_add,
        reluScalar_of_nonpos le_rfl, reluScalar_of_nonneg zero_le_one]
      exact le_rfl
  · change 0 ≤ lemmaA1FSat (prop32Net (θ (1 - 1)) (x (1 - 1)))
    simp only [θ, x, Nat.sub_self, lemmaA1FSat_def, prop32Net_zero, prop32Net_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      reluScalar_of_nonpos le_rfl, reluScalar_of_nonneg zero_le_one]
    norm_num

/-- Every parameter `θ` with `θ 0 < 0` and `0 ≤ θ 1` is infeasible for `prop32RepairProblem`. -/
theorem prop32_infeasible_of_neg_nonneg {θ : Fin 2 → ℝ} (h0 : θ 0 < 0) (h1 : 0 ≤ θ 1) :
    θ ∉ repairFeasibleSet prop32RepairProblem := by
  intro hfeas
  have hx := mem_repairFeasibleSet_iff.1 hfeas (fun _ => -θ 1 / θ 0) (Set.mem_univ _)
  change 0 ≤ lemmaA1FSat (prop32Net θ (fun _ => -θ 1 / θ 0)) at hx
  have hmul : θ 0 * (-θ 1 / θ 0) + θ 1 = 0 := by
    rw [mul_div_cancel₀ (-θ 1) (ne_of_lt h0)]
    ring
  have hprod : θ 0 * θ 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt h0) h1
  simp only [lemmaA1FSat_def, prop32Net_zero, prop32Net_one, hmul,
    reluScalar_of_nonpos le_rfl, reluScalar_of_nonpos hprod] at hx
  linarith

/-- Convergence of a non-terminating CGR execution on `prop32RepairProblem`: `θ k = ![-2^(-k), 2]`
and `x k = fun _ => 2^(k + 1)` form an infinite global-minimiser CGR run whose parameter iterates
converge to the feasible point `![0, 2]`. -/
theorem prop32_converging_non_terminating_run :
    ∃ θ x, IsCgrGlobalInfiniteRun prop32RepairProblem θ x ∧
      Filter.Tendsto θ Filter.atTop (nhds ![0, 2]) := by
  let θ : ℕ → Fin 2 → ℝ := fun k => ![-((2 : ℝ) ^ k)⁻¹, 2]
  let x : ℕ → Fin 1 → ℝ := fun k _ => (2 : ℝ) ^ (k + 1)
  refine ⟨θ, x, fun k => ?_, ?_⟩
  · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow_ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt hpow_pos
    have hprod_nonpos : -((2 : ℝ) ^ k)⁻¹ * 2 ≤ 0 := by linarith [inv_pos.2 hpow_pos]
    have hval_zero : -((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (k + 1) + 2 = 0 := by
      rw [pow_succ, neg_mul, ← mul_assoc, inv_mul_cancel₀ hpow_ne]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [isGlobalMinCR_iff]
      refine ⟨?_, fun θ' _ => ?_⟩
      · rw [mem_crFeasibleSet_iff]
        intro i
        change 0 ≤ lemmaA1FSat (prop32Net (θ k) (x i.1))
        simp only [θ, x, lemmaA1FSat_def, prop32Net_zero, prop32Net_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hpow_le : (2 : ℝ) ^ (i.1 + 1) ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt i.2)
        have hinv_le : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (i.1 + 1) ≤ 1 := by
          calc
            ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (i.1 + 1)
                ≤ ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = 1 := inv_mul_cancel₀ hpow_ne
        have hge1 : 1 ≤ reluScalar (-((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (i.1 + 1) + 2) :=
          one_le_reluScalar_iff.2 (by linarith)
        have hnonneg : 0 ≤ reluScalar (-((2 : ℝ) ^ k)⁻¹ * 2) := reluScalar_nonneg _
        linarith
      · change prop32Objective (θ k) ≤ prop32Objective θ'
        simp only [θ, prop32Objective_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          reluScalar_of_nonpos hprod_nonpos]
        exact reluScalar_nonneg _
    · rw [isGlobalMinV_iff]
      refine ⟨Set.mem_univ _, fun z _ => ?_⟩
      change lemmaA1FSat (prop32Net (θ k) (x k)) ≤ lemmaA1FSat (prop32Net (θ k) z)
      simp only [θ, x, lemmaA1FSat_def, prop32Net_zero, prop32Net_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hval_zero,
        reluScalar_of_nonpos le_rfl, reluScalar_of_nonpos hprod_nonpos]
      have h1 : 0 ≤ reluScalar (-((2 : ℝ) ^ k)⁻¹ * z 0 + 2) := reluScalar_nonneg _
      linarith
    · change lemmaA1FSat (prop32Net (θ k) (x k)) < 0
      simp only [θ, x, lemmaA1FSat_def, prop32Net_zero, prop32Net_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hval_zero,
        reluScalar_of_nonpos le_rfl, reluScalar_of_nonpos hprod_nonpos]
      norm_num
  · rw [tendsto_pi_nhds]
    intro j
    fin_cases j
    · have hhalf : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hneg : Filter.Tendsto (fun k : ℕ => -((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
        simpa using hhalf.neg
      refine hneg.congr fun k => ?_
      simp [θ, one_div, inv_pow]
    · simp [θ]

/-! ### Section 4.2 & Appendix A.2.1: Non-Termination for an FCNN (Example 1) -/

/-- The 2-hidden-layer ReLU FCNN specification with widths `[1, 2, 2, 2]`. -/
@[expose] def example1MLPSpec : TauCeti.Neuromanifold.MLPSpec ℝ 3 where
  width := ![1, 2, 2, 2]
  activation := fun _ => reluScalar

/-- Weight matrices and bias vectors of the 2-hidden-layer FCNN parameterised by `θ : ℝ`. -/
def example1Params (θ : ℝ) : example1MLPSpec.Parameters
  | ⟨0, _⟩ => (!![0; 1], ![θ, 2])
  | ⟨1, _⟩ => (!![-1, 0; 1, -1], ![2, 0])
  | ⟨2, _⟩ => (!![1, 0; 0, 1], ![0, 0])

/-- Layer-0 parameters of `example1Params`. -/
@[simp]
theorem example1Params_zero (θ : ℝ) :
    example1Params θ 0 = (!![0; 1], ![θ, 2]) := by rfl

/-- Layer-1 parameters of `example1Params`. -/
@[simp]
theorem example1Params_one (θ : ℝ) :
    example1Params θ 1 = (!![-1, 0; 1, -1], ![2, 0]) := by rfl

/-- Layer-2 (output) parameters of `example1Params`. -/
@[simp]
theorem example1Params_two (θ : ℝ) :
    example1Params θ 2 = (!![1, 0; 0, 1], ![0, 0]) := by rfl

private theorem example1_w0 : example1MLPSpec.width 0 = 1 := rfl
private theorem example1_w1 : example1MLPSpec.width 1 = 2 := rfl
private theorem example1_w2 : example1MLPSpec.width 2 = 2 := rfl
private theorem example1_w3 : example1MLPSpec.width (Fin.last 3) = 2 := rfl
private theorem example1_w_c0 : example1MLPSpec.width (0 : Fin 3).castSucc = 1 := rfl
private theorem example1_w_c1 : example1MLPSpec.width (1 : Fin 3).castSucc = 2 := rfl
private theorem example1_w_last2 : example1MLPSpec.width (Fin.last 2 : Fin 3).castSucc = 2 := rfl

private theorem fin_sum_congr_eq {n m : ℕ} (h : n = m) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = ∑ j : Fin m, f (j.cast h.symm) := by
  subst h
  rfl

private theorem example1_evalPrefix_one (θ : ℝ) (x : Fin 1 → ℝ) :
    example1MLPSpec.evalPrefix (example1Params θ)
      (fun i : Fin (example1MLPSpec.width 0) => x (i.cast example1_w0)) (0 : Fin 3).succ =
      fun j : Fin (example1MLPSpec.width 1) =>
        ![reluScalar θ, reluScalar (x 0 + 2)] (j.cast example1_w1) := by
  rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
  have h0 : example1MLPSpec.evalPrefix (example1Params θ)
      (fun i : Fin (example1MLPSpec.width 0) => x (i.cast example1_w0)) (0 : Fin 3).castSucc =
      fun i => x (i.cast example1_w0) :=
    TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero _ _ _
  have hact0 : example1MLPSpec.layerActivation 0 = reluScalar :=
    TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc example1MLPSpec 0
  rw [h0, hact0]
  ext j
  rcases j with ⟨_ | _ | j, hj⟩
  · simp [example1MLPSpec, Matrix.mulVec, dotProduct]
  · simp only [example1Params_zero, Matrix.mulVec, dotProduct,
      fin_sum_congr_eq example1_w_c0, Fin.sum_univ_one]
    simp [example1MLPSpec]
  · simp [example1MLPSpec] at hj

private theorem example1_evalPrefix_two (θ : ℝ) (x : Fin 1 → ℝ) :
    example1MLPSpec.evalPrefix (example1Params θ)
      (fun i : Fin (example1MLPSpec.width 0) => x (i.cast example1_w0)) (1 : Fin 3).succ =
      fun j : Fin (example1MLPSpec.width 2) =>
        ![reluScalar (2 - reluScalar θ),
          reluScalar (reluScalar θ - reluScalar (x 0 + 2))] (j.cast example1_w2) := by
  rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
  have h1 : example1MLPSpec.evalPrefix (example1Params θ)
      (fun i : Fin (example1MLPSpec.width 0) => x (i.cast example1_w0)) (1 : Fin 3).castSucc =
      fun j : Fin (example1MLPSpec.width 1) =>
        ![reluScalar θ, reluScalar (x 0 + 2)] (j.cast example1_w1) :=
    example1_evalPrefix_one θ x
  have hact1 : example1MLPSpec.layerActivation 1 = reluScalar :=
    TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc example1MLPSpec 1
  rw [h1, hact1]
  ext j
  rcases j with ⟨_ | _ | j, hj⟩
  · simp only [example1Params_one, Matrix.mulVec, dotProduct,
      fin_sum_congr_eq example1_w_c1, Fin.sum_univ_two]
    simp [example1MLPSpec, sub_eq_add_neg, add_comm]
  · simp only [example1Params_one, Matrix.mulVec, dotProduct,
      fin_sum_congr_eq example1_w_c1, Fin.sum_univ_two]
    simp [example1MLPSpec, sub_eq_add_neg]
  · simp [example1MLPSpec] at hj

/-- Closed-form realization of the 2-hidden-layer ReLU FCNN `example1MLPSpec` at
`example1Params θ`. -/
theorem example1MLPSpec_realize_eq (θ : ℝ) (x : Fin 1 → ℝ) :
    fcnnRealize example1MLPSpec rfl rfl (example1Params θ) x =
      ![reluScalar (2 - reluScalar θ), reluScalar (reluScalar θ - reluScalar (x 0 + 2))] := by
  ext j
  have hreal : fcnnRealize example1MLPSpec rfl rfl (example1Params θ) x j =
      example1MLPSpec.realize (example1Params θ)
        (fun i : Fin (example1MLPSpec.width 0) => x (i.cast example1_w0))
        (j.cast example1_w3.symm) := rfl
  rw [hreal, TauCeti.Neuromanifold.MLPSpec.realize_succ, Pi.add_apply]
  have h2 : example1MLPSpec.evalPrefix (example1Params θ)
      (fun i : Fin (example1MLPSpec.width 0) => x (i.cast example1_w0))
      (Fin.last 2 : Fin 3).castSucc =
      fun j : Fin (example1MLPSpec.width 2) =>
        ![reluScalar (2 - reluScalar θ),
          reluScalar (reluScalar θ - reluScalar (x 0 + 2))] (j.cast example1_w2) :=
    example1_evalPrefix_two θ x
  have hp2 : example1Params θ (Fin.last 2) = (!![1, 0; 0, 1], ![0, 0]) := example1Params_two θ
  rw [h2, hp2]
  simp only [Matrix.mulVec, dotProduct, fin_sum_congr_eq example1_w_last2, Fin.sum_univ_two]
  fin_cases j <;> simp [example1MLPSpec]

/-- Single-parameter repair problem `R` for the two-hidden-layer ReLU FCNN `example1MLPSpec`. -/
def example1RepairProblem : RepairProblem ℝ 1 2 where
  net := fun θ => fcnnRealize example1MLPSpec rfl rfl (example1Params θ)
  property := lemmaA1Property
  fSat := lemmaA1FSat
  objective := fun θ =>
    fcnnRealize (n := 1) (m := 2) example1MLPSpec rfl rfl (example1Params θ) 0 0

private theorem example1_net_eq (θ : ℝ) (x : Fin 1 → ℝ) :
    example1RepairProblem.net θ x =
      ![reluScalar (2 - reluScalar θ), reluScalar (reluScalar θ - reluScalar (x 0 + 2))] :=
  example1MLPSpec_realize_eq θ x

private theorem example1_objective_eq (θ : ℝ) :
    example1RepairProblem.objective θ = reluScalar (2 - reluScalar θ) := by
  change example1RepairProblem.net θ 0 0 = reluScalar (2 - reluScalar θ)
  rw [example1_net_eq]
  rfl

private theorem example1_net_shifted (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    example1RepairProblem.net ((k : ℝ) + 2) (fun _ => t) = lemmaA1Net (k : ℝ) (fun _ => t) := by
  rw [example1_net_eq]
  have hk2 : 0 ≤ (k : ℝ) + 2 := by positivity
  have ht2 : 0 ≤ t + 2 := by linarith
  have h1 : 2 - ((k : ℝ) + 2) = -(k : ℝ) := by ring
  have h2 : ((k : ℝ) + 2) - (t + 2) = (k : ℝ) - t := by ring
  rw [reluScalar_of_nonneg hk2, reluScalar_of_nonneg ht2, h1, h2]
  rfl

/-- Non-termination of Algorithm 1 on the FCNN repair problem `example1RepairProblem`:
`θ k = (k : ℝ) + 2` and `x k = fun _ => (k : ℝ)` form an infinite global-minimiser CGR run. -/
theorem example1_non_termination :
    ∃ θ x, IsCgrGlobalInfiniteRun example1RepairProblem θ x := by
  refine ⟨fun k => (k : ℝ) + 2, fun k _ => (k : ℝ), fun k => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isGlobalMinCR_iff]
    refine ⟨?_, fun θ' _ => ?_⟩
    · rw [mem_crFeasibleSet_iff]
      intro i
      change 0 ≤ lemmaA1FSat (example1RepairProblem.net ((k : ℝ) + 2) (fun _ => (i.1 : ℝ)))
      rw [example1_net_shifted k (i.1 : ℝ) (Nat.cast_nonneg i.1)]
      exact mem_crFeasibleSet_iff.1 (lemmaA1_nat_crFeasible k) i
    · change example1RepairProblem.objective ((k : ℝ) + 2) ≤ example1RepairProblem.objective θ'
      rw [example1_objective_eq, example1_objective_eq]
      have hk2 : 0 ≤ (k : ℝ) + 2 := by positivity
      have hneg : 2 - ((k : ℝ) + 2) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [reluScalar_of_nonneg hk2, reluScalar_of_nonpos hneg]
      exact reluScalar_nonneg _
  · rw [isGlobalMinV_iff]
    refine ⟨Set.mem_univ _, fun z _ => ?_⟩
    change lemmaA1FSat (example1RepairProblem.net ((k : ℝ) + 2) (fun _ => (k : ℝ))) ≤
      lemmaA1FSat (example1RepairProblem.net ((k : ℝ) + 2) z)
    rw [example1_net_shifted k (k : ℝ) (Nat.cast_nonneg k),
      example1_net_eq, lemmaA1FSat_lemmaA1Net, lemmaA1FSat_def]
    have hk0 : -(k : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg k)
    simp only [sub_self, reluScalar_of_nonpos le_rfl, reluScalar_of_nonpos hk0,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : 0 ≤ reluScalar (reluScalar ((k : ℝ) + 2) - reluScalar (z 0 + 2)) :=
      reluScalar_nonneg _
    have h2 : 0 ≤ reluScalar (2 - reluScalar ((k : ℝ) + 2)) := reluScalar_nonneg _
    linarith
  · change lemmaA1FSat (example1RepairProblem.net ((k : ℝ) + 2) (fun _ => (k : ℝ))) < 0
    rw [example1_net_shifted k (k : ℝ) (Nat.cast_nonneg k), lemmaA1FSat_lemmaA1Net]
    have hk0 : -(k : ℝ) ≤ 0 := neg_nonpos.2 (Nat.cast_nonneg k)
    simp only [sub_self, reluScalar_of_nonpos le_rfl, reluScalar_of_nonpos hk0]
    norm_num

/-- Non-termination of Algorithm 1 (local-minimiser form) on `example1RepairProblem`. -/
theorem example1_non_termination_local :
    ∃ θ x, IsCgrInfiniteRun example1RepairProblem θ x :=
  let ⟨θ, x, h⟩ := example1_non_termination
  ⟨θ, x, h.isCgrInfiniteRun⟩

private theorem two_le_reluScalar_iff {z : ℝ} : 2 ≤ reluScalar z ↔ 2 ≤ z := by
  rw [reluScalar_def]
  constructor
  · intro h
    rcases le_max_iff.1 h with h1 | h2
    · linarith
    · exact h2
  · intro h
    exact le_max_of_le_right h

private theorem example1_le_x_of_two_le {θ : ℝ} {x : Fin 1 → ℝ} (hθ : 2 ≤ θ)
    (hv : IsGlobalMinV (example1RepairProblem.net θ) lemmaA1Property lemmaA1FSat x) :
    θ ≤ x 0 + 2 := by
  have hmin := (isGlobalMinV_iff.1 hv).2 (Set.mem_univ (fun _ => θ - 2))
  change lemmaA1FSat (example1RepairProblem.net θ x) ≤
    lemmaA1FSat (example1RepairProblem.net θ (fun _ => θ - 2)) at hmin
  have hθ0 : 0 ≤ θ := by linarith
  have h2θ : 2 - θ ≤ 0 := by linarith
  have hsub : θ - 2 + 2 = θ := by ring
  simp only [example1_net_eq, lemmaA1FSat_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    reluScalar_of_nonneg hθ0, reluScalar_of_nonpos h2θ, hsub, sub_self,
    reluScalar_of_nonpos le_rfl, add_zero] at hmin
  have hle : reluScalar (θ - reluScalar (x 0 + 2)) ≤ 0 := by linarith
  have hθ_le : θ ≤ reluScalar (x 0 + 2) := sub_nonpos.1 (reluScalar_le_zero_iff.1 hle)
  rw [reluScalar_def] at hθ_le
  rcases le_max_iff.1 hθ_le with h1 | h2
  · linarith
  · exact h2

private theorem example1_global_step_invariant {θ : ℕ → ℝ} {x : ℕ → (Fin 1 → ℝ)} {K : ℕ}
    (hseq : IsCgrGlobalStepSequence example1RepairProblem θ x K) :
    ∀ k < K, 2 ≤ θ k ∧ θ k ≤ x k 0 + 2 ∧ (∀ j ≤ k, x j 0 ≤ x k 0) := by
  intro k
  induction k with
  | zero =>
    intro h0
    obtain ⟨hcr, hv⟩ := hseq 0 h0
    have h2_mem : (2 : ℝ) ∈ crFeasibleSet example1RepairProblem (fun i : Fin 0 => x i.1) := by
      simp [crFeasibleSet_zero]
    have hobj := (isGlobalMinCR_iff.1 hcr).2 h2_mem
    change example1RepairProblem.objective (θ 0) ≤ example1RepairProblem.objective 2 at hobj
    rw [example1_objective_eq, example1_objective_eq,
      reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sub_self,
      reluScalar_of_nonpos le_rfl] at hobj
    have hθ0 : 2 ≤ θ 0 :=
      two_le_reluScalar_iff.1 (by linarith [reluScalar_le_zero_iff.1 hobj])
    have hx0 : θ 0 ≤ x 0 0 + 2 := example1_le_x_of_two_le hθ0 hv
    exact ⟨hθ0, hx0, fun j hj => by rw [Nat.eq_zero_of_le_zero hj]⟩
  | succ m ih =>
    intro hm1
    obtain ⟨hθm, hxm, hmono⟩ := ih (Nat.lt_of_succ_lt hm1)
    obtain ⟨hcr, hv⟩ := hseq (m + 1) hm1
    have hcand_nonneg : 0 ≤ x m 0 + 3 := by linarith
    have hcand_mem :
        x m 0 + 3 ∈ crFeasibleSet example1RepairProblem (fun i : Fin (m + 1) => x i.1) := by
      rw [mem_crFeasibleSet_iff]
      intro i
      change 0 ≤ lemmaA1FSat (example1RepairProblem.net (x m 0 + 3) (x i.1))
      rw [example1_net_eq, lemmaA1FSat_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, reluScalar_of_nonneg hcand_nonneg]
      have hxi : x i.1 0 ≤ x m 0 := hmono i.1 (Nat.lt_succ_iff.1 i.2)
      have hrelu_le : reluScalar (x i.1 0 + 2) ≤ x m 0 + 2 := by
        rw [reluScalar_def]
        exact max_le (by linarith) (by linarith)
      have hge1 : 1 ≤ reluScalar (x m 0 + 3 - reluScalar (x i.1 0 + 2)) :=
        one_le_reluScalar_iff.2 (by linarith)
      have hnonneg : 0 ≤ reluScalar (2 - (x m 0 + 3)) := reluScalar_nonneg _
      linarith
    have hobj := (isGlobalMinCR_iff.1 hcr).2 hcand_mem
    change example1RepairProblem.objective (θ (m + 1)) ≤
      example1RepairProblem.objective (x m 0 + 3) at hobj
    rw [example1_objective_eq, example1_objective_eq, reluScalar_of_nonneg hcand_nonneg,
      reluScalar_of_nonpos (by linarith : 2 - (x m 0 + 3) ≤ 0)] at hobj
    have hθm1 : 2 ≤ θ (m + 1) :=
      two_le_reluScalar_iff.1 (by linarith [reluScalar_le_zero_iff.1 hobj])
    have hfeas_m := mem_crFeasibleSet_iff.1 (isGlobalMinCR_iff.1 hcr).1 ⟨m, Nat.lt_succ_self m⟩
    change 0 ≤ lemmaA1FSat (example1RepairProblem.net (θ (m + 1)) (x m)) at hfeas_m
    rw [example1_net_eq, lemmaA1FSat_def] at hfeas_m
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
      reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ θ (m + 1)),
      reluScalar_of_nonpos (by linarith : 2 - θ (m + 1) ≤ 0),
      reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ x m 0 + 2), add_zero] at hfeas_m
    have hstep : x m 0 + 3 ≤ θ (m + 1) := by
      have : 1 ≤ θ (m + 1) - (x m 0 + 2) := one_le_reluScalar_iff.1 (by linarith)
      linarith
    have hxm1 : θ (m + 1) ≤ x (m + 1) 0 + 2 := example1_le_x_of_two_le hθm1 hv
    refine ⟨hθm1, hxm1, fun j hj => ?_⟩
    rcases Nat.of_le_succ hj with hjm | rfl
    · exact (hmono j hjm).trans (by linarith)
    · exact le_rfl

/-- No execution of Algorithm 1 using global `CR_k` minimisers can terminate on
`example1RepairProblem`. -/
theorem example1_no_global_terminating_run :
    ¬ ∃ θ x nBar, IsCgrGlobalTerminatingRun example1RepairProblem θ x nBar := by
  rintro ⟨θ, x, nBar, hnBar, hseq, _, hnonneg⟩
  have hk₀ : nBar - 1 < nBar := Nat.sub_lt hnBar Nat.one_pos
  obtain ⟨hθ, hx, _⟩ := example1_global_step_invariant hseq (nBar - 1) hk₀
  change 0 ≤ lemmaA1FSat (example1RepairProblem.net (θ (nBar - 1)) (x (nBar - 1))) at hnonneg
  rw [example1_net_eq, lemmaA1FSat_def] at hnonneg
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
    reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ θ (nBar - 1)),
    reluScalar_of_nonpos (by linarith : 2 - θ (nBar - 1) ≤ 0),
    reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ x (nBar - 1) 0 + 2),
    reluScalar_of_nonpos (by linarith : θ (nBar - 1) - (x (nBar - 1) 0 + 2) ≤ 0)] at hnonneg
  linarith

private theorem mem_example1_repairFeasibleSet_iff {θ : ℝ} :
    θ ∈ repairFeasibleSet example1RepairProblem ↔ θ ≤ 1 := by
  rw [mem_repairFeasibleSet_iff]
  constructor
  · intro h
    have hx := h (fun _ => reluScalar θ - 2) (Set.mem_univ _)
    change 0 ≤ lemmaA1FSat (example1RepairProblem.net θ (fun _ => reluScalar θ - 2)) at hx
    rw [example1_net_eq, lemmaA1FSat_def] at hx
    have hadd : reluScalar θ - 2 + 2 = reluScalar θ := by ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hadd,
      reluScalar_of_nonneg (reluScalar_nonneg θ), sub_self,
      reluScalar_of_nonpos le_rfl, zero_add] at hx
    have h1 : 1 ≤ 2 - reluScalar θ := one_le_reluScalar_iff.1 (by linarith)
    have hle : θ ≤ reluScalar θ := le_max_right 0 θ
    linarith
  · intro hθ x _
    change 0 ≤ lemmaA1FSat (example1RepairProblem.net θ x)
    rw [example1_net_eq, lemmaA1FSat_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hrelu_le : reluScalar θ ≤ 1 := max_le zero_le_one hθ
    have h1 : 1 ≤ reluScalar (2 - reluScalar θ) := one_le_reluScalar_iff.2 (by linarith)
    have h2 : 0 ≤ reluScalar (reluScalar θ - reluScalar (x 0 + 2)) := reluScalar_nonneg _
    linarith

/-- The FCNN repair problem `example1RepairProblem` admits a unique global minimiser at `θ = 1`. -/
theorem example1_unique_global_min (θ : ℝ) :
    IsRepairGlobalMin example1RepairProblem θ ↔ θ = 1 := by
  rw [isRepairGlobalMin_iff, mem_example1_repairFeasibleSet_iff]
  constructor
  · rintro ⟨hθ, hmin⟩
    have h1_mem : (1 : ℝ) ∈ repairFeasibleSet example1RepairProblem :=
      mem_example1_repairFeasibleSet_iff.2 le_rfl
    have hle := hmin h1_mem
    change example1RepairProblem.objective θ ≤ example1RepairProblem.objective 1 at hle
    have hrelu_le : reluScalar θ ≤ 1 := max_le zero_le_one hθ
    rw [example1_objective_eq, example1_objective_eq,
      reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - reluScalar θ),
      reluScalar_of_nonneg zero_le_one,
      reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 1)] at hle
    have hge1 : 1 ≤ θ := one_le_reluScalar_iff.1 (by linarith)
    linarith
  · rintro rfl
    refine ⟨le_rfl, fun θ' hθ' => ?_⟩
    have hθ'_le : θ' ≤ 1 := mem_example1_repairFeasibleSet_iff.1 hθ'
    have hrelu_le : reluScalar θ' ≤ 1 := max_le zero_le_one hθ'_le
    change example1RepairProblem.objective 1 ≤ example1RepairProblem.objective θ'
    rw [example1_objective_eq, example1_objective_eq, reluScalar_of_nonneg zero_le_one,
      reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 1),
      reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - reluScalar θ')]
    linarith

/-- When local minimisers of `CR_k` are permitted, `example1RepairProblem` admits a 2-step
terminating CGR execution via `θ 0 = 2`, `θ 1 = 1`, and `x 0 = x 1 = 0`. -/
theorem example1_local_terminating_run :
    IsCgrTerminatingRun example1RepairProblem
      (fun k => if k = 0 then 2 else 1) (fun _ _ => 0) 2 := by
  let θ : ℕ → ℝ := fun k => if k = 0 then 2 else 1
  let x : ℕ → (Fin 1 → ℝ) := fun _ _ => 0
  refine isCgrTerminatingRun_iff.2 ⟨by omega, ?_, ?_, ?_⟩
  · rw [isCgrStepSequence_iff]
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · refine ⟨IsGlobalMinCR.isLocalMinCR ?_, ?_⟩
      · rw [isGlobalMinCR_iff]
        refine ⟨by simp [crFeasibleSet_zero], fun θ' _ => ?_⟩
        change example1RepairProblem.objective (θ 0) ≤ example1RepairProblem.objective θ'
        simp only [θ, ↓reduceIte, example1_objective_eq,
          reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sub_self,
          reluScalar_of_nonpos le_rfl]
        exact reluScalar_nonneg _
      · rw [isGlobalMinV_iff]
        refine ⟨Set.mem_univ _, fun z _ => ?_⟩
        change lemmaA1FSat (example1RepairProblem.net (θ 0) (x 0)) ≤
          lemmaA1FSat (example1RepairProblem.net (θ 0) z)
        simp only [θ, x, ↓reduceIte, example1_net_eq, lemmaA1FSat_def, Matrix.cons_val_one,
          Matrix.cons_val_zero, reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sub_self,
          reluScalar_of_nonpos le_rfl, zero_add]
        have hnonneg : 0 ≤ reluScalar (2 - reluScalar (z 0 + 2)) := reluScalar_nonneg _
        linarith
    · refine ⟨?_, ?_⟩
      · rw [isLocalMinCR_iff]
        refine ⟨?_, ?_⟩
        · rw [mem_crFeasibleSet_iff]
          intro i
          fin_cases i
          change 0 ≤ lemmaA1FSat (example1RepairProblem.net (θ 1) (x 0))
          simp only [θ, x, one_ne_zero, ↓reduceIte, example1_net_eq, lemmaA1FSat_def,
            Matrix.cons_val_one, Matrix.cons_val_zero,
            reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
            reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 0 + 2)]
          norm_num
        · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
          filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1)
            (by norm_num : (1 : ℝ) < 2)] with θ' hθ'_mem hθ'_cr
          have h0 := mem_crFeasibleSet_iff.1 hθ'_cr ⟨0, Nat.zero_lt_one⟩
          change 0 ≤ lemmaA1FSat (example1RepairProblem.net θ' (x 0)) at h0
          rw [example1_net_eq, lemmaA1FSat_def] at h0
          have hθ'_pos : 0 ≤ θ' := hθ'_mem.1.le
          have hθ'_le2 : θ' ≤ 2 := hθ'_mem.2.le
          simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero,
            reluScalar_of_nonneg hθ'_pos,
            reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 0 + 2),
            reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - θ'),
            reluScalar_of_nonpos (by linarith : θ' - (0 + 2) ≤ 0)] at h0
          change example1RepairProblem.objective (θ 1) ≤ example1RepairProblem.objective θ'
          simp only [θ, one_ne_zero, ↓reduceIte, example1_objective_eq,
            reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
            reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 1),
            reluScalar_of_nonneg hθ'_pos,
            reluScalar_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - θ')]
          linarith
      · rw [isGlobalMinV_iff]
        refine ⟨Set.mem_univ _, fun z _ => ?_⟩
        change lemmaA1FSat (example1RepairProblem.net (θ 1) (x 1)) ≤
          lemmaA1FSat (example1RepairProblem.net (θ 1) z)
        simp only [θ, x, one_ne_zero, ↓reduceIte, example1_net_eq, lemmaA1FSat_def,
          Matrix.cons_val_one, Matrix.cons_val_zero,
          reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
          reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 1),
          reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 0 + 2),
          reluScalar_of_nonpos (by norm_num : (1 : ℝ) - (0 + 2) ≤ 0)]
        have hnonneg : 0 ≤ reluScalar (1 - reluScalar (z 0 + 2)) := reluScalar_nonneg _
        linarith
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    change lemmaA1FSat (example1RepairProblem.net (θ 0) (x 0)) < 0
    simp only [θ, x, ↓reduceIte, example1_net_eq, lemmaA1FSat_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sub_self,
      reluScalar_of_nonpos le_rfl, reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 0 + 2)]
    norm_num
  · change 0 ≤ lemmaA1FSat (example1RepairProblem.net (θ (2 - 1)) (x (2 - 1)))
    simp only [θ, x, Nat.reduceSubDiff, one_ne_zero, ↓reduceIte, example1_net_eq, lemmaA1FSat_def,
      Matrix.cons_val_one, Matrix.cons_val_zero,
      reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
      reluScalar_of_nonneg (by norm_num : (0 : ℝ) ≤ 0 + 2)]
    norm_num

/-- Existential form of `example1_local_terminating_run`. -/
theorem example1_local_terminating_run_exists :
    ∃ θ x, IsCgrTerminatingRun example1RepairProblem θ x 2 :=
  ⟨_, _, example1_local_terminating_run⟩

/-! ### Section 4.6 & Appendix A.5: Non-Termination for Early-Exit Verifiers -/

/-- The scalar linear model `x ↦ θ - x₀` on `ℝ^1`. -/
def prop35Net (θ : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ => θ - x 0

/-- Evaluation of `prop35Net`. -/
@[simp]
theorem prop35Net_apply (θ : ℝ) (x : Fin 1 → ℝ) (j : Fin 1) :
    prop35Net θ x j = θ - x 0 := by rfl

/-- The scalar identity satisfaction function `y ↦ y₀` on `ℝ¹`. -/
def prop35FSat (y : Fin 1 → ℝ) : ℝ :=
  y 0

/-- Evaluation of `prop35FSat`. -/
@[simp]
theorem prop35FSat_apply (y : Fin 1 → ℝ) :
    prop35FSat y = y 0 := by rfl

/-- The repair objective `θ ↦ |θ|`. -/
def prop35Objective (θ : ℝ) : ℝ :=
  |θ|

/-- Evaluation of `prop35Objective`. -/
@[simp]
theorem prop35Objective_eq (θ : ℝ) :
    prop35Objective θ = |θ| := by rfl

/-- The bounded-input property `({x | x₀ ∈ [0, 1]}, {y | 0 ≤ y₀})`. -/
def prop35Property : Property 1 1 :=
  ⟨{x | x 0 ∈ Set.Icc 0 1}, {y | 0 ≤ y 0}⟩

/-- `prop35FSat` is a satisfaction function for `prop35Property`. -/
theorem prop35Property_isSatisfactionFunction :
    IsSatisfactionFunction prop35Property prop35FSat := by
  exact fun _ => Iff.rfl

/-- One-dimensional linear repair problem on `[0, 1]` with objective `|θ|` and non-negativity
specification `θ - x₀ ≥ 0`. -/
def prop35RepairProblem : RepairProblem ℝ 1 1 where
  net := prop35Net
  property := prop35Property
  fSat := prop35FSat
  objective := prop35Objective

/-- Parameter iterates `θ k` (`0` for `k = 0`, and `1 / 2 - 1 / (k + 2)` for `k ≥ 1`). -/
noncomputable def prop35Theta (k : ℕ) : ℝ :=
  if k = 0 then 0 else 1 / 2 - 1 / ((k : ℝ) + 2)

/-- Value of `prop35Theta` at `0`. -/
@[simp]
theorem prop35Theta_zero : prop35Theta 0 = 0 := by rfl

/-- Value of `prop35Theta` at `m + 1`. -/
@[simp]
theorem prop35Theta_succ (m : ℕ) :
    prop35Theta (m + 1) = 1 / 2 - 1 / ((m : ℝ) + 3) := by
  simp only [prop35Theta, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Counterexamples `x k = fun _ => 1 / 2 - 1 / (k + 3)` generated by the early-exit verifier. -/
noncomputable def prop35Counterexample (k : ℕ) : Fin 1 → ℝ :=
  fun _ => 1 / 2 - 1 / ((k : ℝ) + 3)

/-- Evaluation of `prop35Counterexample`. -/
@[simp]
theorem prop35Counterexample_apply (k : ℕ) (j : Fin 1) :
    prop35Counterexample k j = 1 / 2 - 1 / ((k : ℝ) + 3) := by rfl

private theorem prop35_inv_le_half (k : ℕ) : 1 / ((k : ℝ) + 3) ≤ 1 / 2 := by
  have hk : (2 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact one_div_le_one_div_of_le (by norm_num) hk

private theorem prop35_mem_crFeasibleSet_of_ge {m : ℕ} {u : ℝ} (hu : prop35Theta (m + 1) ≤ u) :
    u ∈ crFeasibleSet prop35RepairProblem (fun i : Fin (m + 1) => prop35Counterexample i.1) := by
  rw [mem_crFeasibleSet_iff]
  intro i
  change 0 ≤ prop35FSat (prop35Net u (prop35Counterexample i.1))
  simp only [prop35FSat_apply, prop35Net_apply, prop35Counterexample_apply]
  rw [prop35Theta_succ] at hu
  have hi_pos : (0 : ℝ) < (i.1 : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
  have him : (i.1 : ℝ) + 3 ≤ (m : ℝ) + 3 := by
    have : i.1 ≤ m := Nat.lt_succ_iff.1 i.2
    exact_mod_cast Nat.add_le_add_right this 3
  have hdiv : 1 / ((m : ℝ) + 3) ≤ 1 / ((i.1 : ℝ) + 3) := one_div_le_one_div_of_le hi_pos him
  linarith

/-- Non-termination of Algorithm 1 with global `CR_k` minimisers and an early-exit verifier on
`prop35RepairProblem`. -/
theorem prop35_early_exit_global_non_termination :
    IsEarlyExitCgrGlobalInfiniteRun prop35RepairProblem prop35Theta prop35Counterexample := by
  rw [isEarlyExitCgrGlobalInfiniteRun_iff]
  intro k
  refine ⟨?_, ?_, ?_⟩
  · cases k with
    | zero =>
      rw [isGlobalMinCR_iff]
      refine ⟨by simp [crFeasibleSet_zero], fun θ' _ => ?_⟩
      change prop35Objective (prop35Theta 0) ≤ prop35Objective θ'
      simp only [prop35Theta_zero, prop35Objective_eq, abs_zero]
      exact abs_nonneg θ'
    | succ m =>
      rw [isGlobalMinCR_iff]
      refine ⟨prop35_mem_crFeasibleSet_of_ge le_rfl, fun θ' hθ' => ?_⟩
      have hlast := mem_crFeasibleSet_iff.1 hθ' ⟨m, Nat.lt_succ_self m⟩
      change 0 ≤ prop35FSat (prop35Net θ' (prop35Counterexample m)) at hlast
      simp only [prop35FSat_apply, prop35Net_apply, prop35Counterexample_apply] at hlast
      have hpos : 0 ≤ 1 / 2 - 1 / ((m : ℝ) + 3) := by linarith [prop35_inv_le_half m]
      change prop35Objective (prop35Theta (m + 1)) ≤ prop35Objective θ'
      simp only [prop35Theta_succ, prop35Objective_eq, abs_of_nonneg hpos]
      exact (by linarith : 1 / 2 - 1 / ((m : ℝ) + 3) ≤ θ').trans (le_abs_self θ')
  · change (prop35Counterexample k) 0 ∈ Set.Icc (0 : ℝ) 1
    simp only [prop35Counterexample_apply, Set.mem_Icc]
    have hpos : 0 ≤ 1 / ((k : ℝ) + 3) := by positivity
    exact ⟨by linarith [prop35_inv_le_half k], by linarith⟩
  · change prop35FSat (prop35Net (prop35Theta k) (prop35Counterexample k)) < 0
    cases k with
    | zero =>
      simp only [prop35FSat_apply, prop35Net_apply, prop35Theta_zero, prop35Counterexample_apply]
      norm_num
    | succ m =>
      simp only [prop35FSat_apply, prop35Net_apply, prop35Theta_succ, prop35Counterexample_apply,
        Nat.cast_add, Nat.cast_one]
      have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hm34 : (m : ℝ) + 3 < (m : ℝ) + 1 + 3 := by linarith
      have hdiv : 1 / ((m : ℝ) + 1 + 3) < 1 / ((m : ℝ) + 3) :=
        one_div_lt_one_div_of_lt hm3 hm34
      linarith

/-- Non-termination of Algorithm 1 with an early-exit verifier on `prop35RepairProblem`. -/
theorem prop35_early_exit_non_termination :
    IsEarlyExitCgrInfiniteRun prop35RepairProblem prop35Theta prop35Counterexample :=
  prop35_early_exit_global_non_termination.isEarlyExitCgrInfiniteRun

/-- At every step `k`, `prop35Theta k` is the unique local minimiser of the counterexample-removal
subproblem `CR_k` along `prop35Counterexample`. -/
theorem prop35_cr_unique_local_min (k : ℕ) (θ' : ℝ)
    (h : IsLocalMinCR prop35RepairProblem (fun i : Fin k => prop35Counterexample i.1) θ') :
    θ' = prop35Theta k := by
  obtain ⟨hfeas, hloc⟩ := isLocalMinCR_iff.1 h
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ε, hε, hmin⟩ := hloc
  cases k with
  | zero =>
    rw [prop35Theta_zero]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let u : ℝ := min 0 (θ' + ε / 2)
      have hu_lt : θ' < u := lt_min hlt (by linarith)
      have hu_le : u ≤ 0 := min_le_left _ _
      have hu_ball : dist u θ' < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [min_le_right (0 : ℝ) (θ' + ε / 2)]⟩
      have hle : prop35Objective θ' ≤ prop35Objective u :=
        hmin hu_ball (by simp [crFeasibleSet_zero])
      simp only [prop35Objective_eq, abs_of_neg hlt, abs_of_nonpos hu_le] at hle
      linarith
    · let u : ℝ := max 0 (θ' - ε / 2)
      have hu_lt : u < θ' := max_lt hgt (by linarith)
      have hu_ge : 0 ≤ u := le_max_left _ _
      have hu_ball : dist u θ' < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (θ' - ε / 2)], by linarith⟩
      have hle : prop35Objective θ' ≤ prop35Objective u :=
        hmin hu_ball (by simp [crFeasibleSet_zero])
      simp only [prop35Objective_eq, abs_of_pos hgt, abs_of_nonneg hu_ge] at hle
      linarith
  | succ m =>
    have hlast := mem_crFeasibleSet_iff.1 hfeas ⟨m, Nat.lt_succ_self m⟩
    change 0 ≤ prop35FSat (prop35Net θ' (prop35Counterexample m)) at hlast
    simp only [prop35FSat_apply, prop35Net_apply, prop35Counterexample_apply] at hlast
    have hge : prop35Theta (m + 1) ≤ θ' := by
      rw [prop35Theta_succ]
      linarith
    have hnonneg : 0 ≤ prop35Theta (m + 1) := by
      rw [prop35Theta_succ]
      linarith [prop35_inv_le_half m]
    by_contra hne
    have hgt : prop35Theta (m + 1) < θ' := lt_of_le_of_ne hge (Ne.symm hne)
    let u : ℝ := max (prop35Theta (m + 1)) (θ' - ε / 2)
    have hu_ge : prop35Theta (m + 1) ≤ u := le_max_left _ _
    have hu_lt : u < θ' := max_lt hgt (by linarith)
    have hu_ball : dist u θ' < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (prop35Theta (m + 1)) (θ' - ε / 2)], by linarith⟩
    have hle : prop35Objective θ' ≤ prop35Objective u :=
      hmin hu_ball (prop35_mem_crFeasibleSet_of_ge hu_ge)
    simp only [prop35Objective_eq, abs_of_nonneg (hnonneg.trans hge),
      abs_of_nonneg (hnonneg.trans hu_ge)] at hle
    linarith

/-- The parameter iterates `prop35Theta k` converge to `1 / 2` as `k → ∞`. -/
theorem prop35_theta_tendsto_half :
    Filter.Tendsto prop35Theta Filter.atTop (nhds (1 / 2)) := by
  have h1 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h0 := (Filter.tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine h0.congr fun k => ?_
    push_cast
    ring
  have h2 :
      Filter.Tendsto (fun k : ℕ => 1 / 2 - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.sub h1
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  simp [prop35Theta, Nat.ne_of_gt hk]

private theorem mem_prop35_repairFeasibleSet_iff {θ : ℝ} :
    θ ∈ repairFeasibleSet prop35RepairProblem ↔ 1 ≤ θ := by
  rw [mem_repairFeasibleSet_iff]
  constructor
  · intro h
    have hx_mem : (fun _ : Fin 1 => (1 : ℝ)) ∈ prop35Property.inputSet := by
      change (1 : ℝ) ∈ Set.Icc 0 1
      norm_num
    have hx := h (fun _ => 1) hx_mem
    change 0 ≤ prop35FSat (prop35Net θ (fun _ => 1)) at hx
    simp only [prop35FSat_apply, prop35Net_apply] at hx
    linarith
  · intro hθ x hx
    change x 0 ∈ Set.Icc (0 : ℝ) 1 at hx
    change 0 ≤ prop35FSat (prop35Net θ x)
    simp only [prop35FSat_apply, prop35Net_apply]
    linarith [hx.2]

/-- The limit point `1 / 2` of `prop35Theta` is infeasible for `prop35RepairProblem`. -/
theorem prop35_half_not_feasible :
    (1 / 2 : ℝ) ∉ repairFeasibleSet prop35RepairProblem := by
  rw [mem_prop35_repairFeasibleSet_iff]
  norm_num

/-- The repair problem `prop35RepairProblem` has a unique global minimiser at `θ = 1`. -/
theorem prop35_unique_global_min (θ : ℝ) :
    IsRepairGlobalMin prop35RepairProblem θ ↔ θ = 1 := by
  rw [isRepairGlobalMin_iff, mem_prop35_repairFeasibleSet_iff]
  constructor
  · rintro ⟨hθ, hmin⟩
    have h1_mem : (1 : ℝ) ∈ repairFeasibleSet prop35RepairProblem :=
      mem_prop35_repairFeasibleSet_iff.2 le_rfl
    have hle := hmin h1_mem
    change prop35Objective θ ≤ prop35Objective 1 at hle
    simp only [prop35Objective_eq, abs_of_nonneg (by linarith : (0 : ℝ) ≤ θ), abs_one] at hle
    linarith
  · rintro rfl
    refine ⟨le_rfl, fun θ' hθ' => ?_⟩
    have hθ'_ge : 1 ≤ θ' := mem_prop35_repairFeasibleSet_iff.1 hθ'
    change prop35Objective 1 ≤ prop35Objective θ'
    simp only [prop35Objective_eq, abs_one, abs_of_nonneg (by linarith : (0 : ℝ) ≤ θ')]
    exact hθ'_ge

end Papers.arxiv_2301_11342
