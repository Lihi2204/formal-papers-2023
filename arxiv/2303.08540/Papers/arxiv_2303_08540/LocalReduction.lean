module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Zagorowska, Paola Falugi, Edward
   O'Dwyer, Eric C. Kerrigan, "Automatic scenario generation for efficient solution of robust
   optimal control problems", arXiv:2303.08540 (v3), https://arxiv.org/abs/2303.08540, DOI:
   https://doi.org/10.1002/rnc.7038. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.LocalReduction
public import Papers.arxiv_2303_08540.ProblemFormulation

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Local Reduction Methods, Maximization Decomposition, and Convergence

This module formalizes Sections 3.1–3.4.1 of Marta Zagorowska, Paola Falugi, Edward O'Dwyer, and
Eric C. Kerrigan, *Automatic scenario generation for efficient solution of robust optimal control
problems*, International Journal of Robust and Nonlinear Control (`arXiv:2303.08540v3`, DOI
`10.1002/rnc.7038`), under standard Lean axioms:

- Exact local reduction & finite termination (Algorithm 1): `IsExactLocalReductionSeq`,
  `IsExactLocalReductionSeq.toIsLocalReductionSeq`, `isOptimal_of_gMax_nonpos`,
  `IsExactLocalReductionSeq.ncard_lt_succ_of_pos`,
  `IsExactLocalReductionSeq.ncard_succ_eq_iff_gMax_nonpos`,
  `IsExactLocalReductionSeq.isOptimal_of_ncard_eq_step`,
  `IsExactLocalReductionSeq.isOptimal_toSemiInfiniteProgram_of_ncard_eq_step`.
- Parallel maximization decomposition (Algorithm 2): `maxObjectiveViolation`,
  `maxStageConstraintViolation`, `gMax_eq_decomposed_max`,
  `exists_isWorstCaseScenario_from_decomposed`, `IsC1Problem.exists_decomposed_maximizers`.
- Convergence & envelope boundedness: `isOptimal_toCompactSIP_iff_lifted`, `thm_convergence`,
  `IsExactLocalReductionSeq.thm_convergence`, `thm_convergence_approx`, `rem_boundedG`.
- Counterexample for omitting $k = 0$ in Algorithm 2 (`alg2_omitting_k0_counterexample`) and
  benchmark domain/scenario definitions (`benchFqr`, `benchF`, `benchScPos`, `benchScNeg`).
-/

public section

namespace Papers.arxiv_2303_08540

open Filter PaperLib Set
open scoped BigOperators Topology

namespace RobustControlProblem

variable {N n_x n_u n_w n_d n_q n_r n_g : ℕ}

/-! ### 1. Exact Local Reduction Algorithm and Finite Termination (Sections 3.1–3.2) -/

section ExactLocalReduction

/-- Exact local-reduction sequence `(H, θ, sc)` for `P` over `F`: finite `H 0 ⊆ P.uncertaintySet`,
each `θ j` solves the `H j`-relaxed compact SIP, each `sc (j + 1)` is a worst-case scenario for
`θ j`, `H (j + 1) = H j` when `P.gMax (θ j) P.uncertaintySet ≤ 0`, and
`H (j + 1) = insert (sc (j + 1)) (H j)` when `0 < P.gMax (θ j) P.uncertaintySet`. -/
structure IsExactLocalReductionSeq (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (F : Set (AugmentedParam N n_q n_r)) (H : ℕ → Set (Scenario N n_w n_d))
    (θ : ℕ → AugmentedParam N n_q n_r) (sc : ℕ → Scenario N n_w n_d) : Prop where
  H_zero_finite : (H 0).Finite
  H_zero_subset : H 0 ⊆ P.uncertaintySet
  θ_opt : ∀ j, (P.toCompactSIP F P.uncertaintySet).IsOptimalOn (H j) (θ j)
  sc_worst : ∀ j, P.IsWorstCaseScenario (θ j) (sc (j + 1))
  H_step_of_nonpos : ∀ j, P.gMax (θ j) P.uncertaintySet ≤ 0 → H (j + 1) = H j
  H_step_of_pos : ∀ j, 0 < P.gMax (θ j) P.uncertaintySet → H (j + 1) = insert (sc (j + 1)) (H j)

variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}
  {F : Set (AugmentedParam N n_q n_r)} {H : ℕ → Set (Scenario N n_w n_d)}
  {θ : ℕ → AugmentedParam N n_q n_r} {sc : ℕ → Scenario N n_w n_d}

/-- Every scenario set `H j` in an exact local-reduction sequence is finite. -/
theorem IsExactLocalReductionSeq.finite_H (h : P.IsExactLocalReductionSeq F H θ sc) :
    ∀ j, (H j).Finite
  | 0 => h.H_zero_finite
  | j + 1 => (le_or_gt (P.gMax (θ j) P.uncertaintySet) 0).elim
      (fun hle ↦ (h.H_step_of_nonpos j hle).symm ▸ h.finite_H j)
      (fun hpos ↦ (h.H_step_of_pos j hpos).symm ▸ (h.finite_H j).insert (sc (j + 1)))

/-- Every scenario set `H j` in an exact local-reduction sequence lies in `P.uncertaintySet`. -/
theorem IsExactLocalReductionSeq.H_subset (h : P.IsExactLocalReductionSeq F H θ sc) :
    ∀ j, H j ⊆ P.uncertaintySet
  | 0 => h.H_zero_subset
  | j + 1 => (le_or_gt (P.gMax (θ j) P.uncertaintySet) 0).elim
      (fun hle ↦ (h.H_step_of_nonpos j hle).symm ▸ h.H_subset j)
      (fun hpos ↦ (h.H_step_of_pos j hpos).symm ▸
        Set.insert_subset (isWorstCaseScenario_iff.1 (h.sc_worst j)).1 (h.H_subset j))

/-- Monotonicity `H j₁ ⊆ H j₂` (`j₁ ≤ j₂`) of scenario sets in an exact local-reduction sequence. -/
theorem IsExactLocalReductionSeq.H_mono (h : P.IsExactLocalReductionSeq F H θ sc) : Monotone H :=
  monotone_nat_of_le_succ fun j ↦ (le_or_gt (P.gMax (θ j) P.uncertaintySet) 0).elim
    (fun hle ↦ (h.H_step_of_nonpos j hle).symm ▸ Subset.rfl)
    (fun hpos ↦ (h.H_step_of_pos j hpos).symm ▸ Set.subset_insert _ _)

/-- Bridge from `IsExactLocalReductionSeq` to
`Optimization.SemiInfiniteProgram.IsLocalReductionSeq` on `P.toCompactSIP F P.uncertaintySet`. -/
theorem IsExactLocalReductionSeq.toIsLocalReductionSeq (h : P.IsExactLocalReductionSeq F H θ sc) :
    (P.toCompactSIP F P.uncertaintySet).IsLocalReductionSeq H θ sc where
  S_mono := h.H_mono
  S_subset j := by rw [toCompactSIP_indexSet]; exact h.H_subset j
  x_opt := h.θ_opt
  u_worst j := by
    rw [Optimization.SemiInfiniteProgram.isWorstCaseIndex_iff, toCompactSIP_indexSet]
    have hw := isWorstCaseScenario_iff.1 (h.sc_worst j)
    refine ⟨hw.1, isMaxOn_iff.2 fun sc' hsc' ↦ ?_⟩
    rw [toCompactSIP_constraint, toCompactSIP_constraint]; exact isMaxOn_iff.1 hw.2 sc' hsc'
  u_mem_of_pos j hpos := by
    rw [toCompactSIP_constraint, ← P.gMax_eq_of_isWorstCaseScenario (h.sc_worst j)] at hpos
    rw [h.H_step_of_pos j hpos]; exact Set.mem_insert _ _

/-- Finite termination certificate from `P.gMax θ₀ P.uncertaintySet ≤ 0`. -/
theorem isOptimal_of_gMax_nonpos (hC1 : P.IsC1Problem) (hU : P.IsCompactUncertainty)
    {S : Set (Scenario N n_w n_d)} {θ₀ : AugmentedParam N n_q n_r} (hS : S ⊆ P.uncertaintySet)
    (hopt : (P.toCompactSIP F P.uncertaintySet).IsOptimalOn S θ₀)
    (hle : P.gMax θ₀ P.uncertaintySet ≤ 0) :
    (P.toCompactSIP F P.uncertaintySet).IsOptimal θ₀ ∧ P.IsRobustSolution θ₀ := by
  have hrob := (hC1.isRobustSolution_iff_gMax_nonpos hU).2 hle
  have hS' : S ⊆ (P.toCompactSIP F P.uncertaintySet).indexSet := by
    rw [toCompactSIP_indexSet]; exact hS
  have hfeas : θ₀ ∈ (P.toCompactSIP F P.uncertaintySet).feasibleSet :=
    Optimization.SemiInfiniteProgram.mem_feasibleSet_iff.2
      ⟨(P.toCompactSIP F P.uncertaintySet).feasibleOn_subset_baseSet S
        (Optimization.SemiInfiniteProgram.isOptimalOn_iff.1 hopt).1, fun sc hsc ↦ by
        rw [toCompactSIP_indexSet] at hsc; rw [toCompactSIP_constraint]
        exact (isRobustSolution_iff.1 hrob) sc hsc⟩
  exact ⟨(P.toCompactSIP F P.uncertaintySet).isOptimal_of_isOptimalOn hS' hopt hfeas, hrob⟩

/-- Strict cardinality growth `(H (j + 1)).ncard = (H j).ncard + 1` whenever
`0 < P.gMax (θ j) P.uncertaintySet`. -/
theorem IsExactLocalReductionSeq.ncard_lt_succ_of_pos (h : P.IsExactLocalReductionSeq F H θ sc)
    {j : ℕ} (hpos : 0 < P.gMax (θ j) P.uncertaintySet) :
    sc (j + 1) ∉ H j ∧ (H (j + 1)).ncard = (H j).ncard + 1 ∧ (H j).ncard < (H (j + 1)).ncard := by
  have hpos_val : 0 < (P.toCompactSIP F P.uncertaintySet).constraint (θ j) (sc (j + 1)) := by
    rw [toCompactSIP_constraint, ← P.gMax_eq_of_isWorstCaseScenario (h.sc_worst j)]; exact hpos
  have hnot_mem := (h.toIsLocalReductionSeq.not_mem_and_ssubset_of_pos hpos_val).1
  have hcard : (H (j + 1)).ncard = (H j).ncard + 1 := by
    rw [h.H_step_of_pos j hpos, Set.ncard_insert_of_notMem hnot_mem (h.finite_H j)]
  exact ⟨hnot_mem, hcard, by omega⟩

/-- Cardinality stationarity `(H (j + 1)).ncard = (H j).ncard` is equivalent to
`P.gMax (θ j) P.uncertaintySet ≤ 0`. -/
theorem IsExactLocalReductionSeq.ncard_succ_eq_iff_gMax_nonpos
    (h : P.IsExactLocalReductionSeq F H θ sc) (j : ℕ) :
    (H (j + 1)).ncard = (H j).ncard ↔ P.gMax (θ j) P.uncertaintySet ≤ 0 :=
  ⟨fun heq ↦ by
      by_contra hnot; exact Nat.ne_of_gt (h.ncard_lt_succ_of_pos (lt_of_not_ge hnot)).2.2 heq,
    fun hle ↦ by rw [h.H_step_of_nonpos j hle]⟩

/-- Finite termination certificate from cardinality stationarity `(H (j + 1)).ncard = (H j).ncard`.
-/
theorem IsExactLocalReductionSeq.isOptimal_of_ncard_eq_step
    (h : P.IsExactLocalReductionSeq F H θ sc) {j : ℕ} (hcard : (H (j + 1)).ncard = (H j).ncard) :
    P.gMax (θ j) P.uncertaintySet ≤ 0 ∧ (P.toCompactSIP F P.uncertaintySet).IsOptimal (θ j) ∧
      P.IsRobustSolution (θ j) := by
  have hle := (h.ncard_succ_eq_iff_gMax_nonpos j).1 hcard
  have hval_le : (P.toCompactSIP F P.uncertaintySet).constraint (θ j) (sc (j + 1)) ≤ 0 := by
    rw [toCompactSIP_constraint, ← P.gMax_eq_of_isWorstCaseScenario (h.sc_worst j)]; exact hle
  have hsub : H j ⊆ (P.toCompactSIP F P.uncertaintySet).indexSet := by
    rw [toCompactSIP_indexSet]; exact h.H_subset j
  have hopt := (P.toCompactSIP F P.uncertaintySet).isOptimal_of_worstCase_nonpos hsub
    (h.θ_opt j) (h.toIsLocalReductionSeq.u_worst j) hval_le
  have hmem := Optimization.SemiInfiniteProgram.mem_feasibleSet_iff.1
    (Optimization.SemiInfiniteProgram.isOptimal_iff.1 hopt).1
  refine ⟨hle, hopt, isRobustSolution_iff.2 fun sc hsc ↦ ?_⟩
  have h1 := hmem.2 sc (by rw [toCompactSIP_indexSet]; exact hsc)
  rwa [toCompactSIP_constraint] at h1

/-- Unconstrained (`F = Set.univ`) finite termination certificate for `toSemiInfiniteProgram`. -/
theorem IsExactLocalReductionSeq.isOptimal_toSemiInfiniteProgram_of_ncard_eq_step
    (h : P.IsExactLocalReductionSeq Set.univ H θ sc) {j : ℕ}
    (hcard : (H (j + 1)).ncard = (H j).ncard) :
    P.gMax (θ j) P.uncertaintySet ≤ 0 ∧
      (P.toSemiInfiniteProgram P.uncertaintySet).IsOptimal (θ j) ∧ P.IsRobustSolution (θ j) := by
  obtain ⟨hle, hopt, hrob⟩ := h.isOptimal_of_ncard_eq_step hcard
  rw [← P.toSemiInfiniteProgram_eq_toCompactSIP_univ] at hopt; exact ⟨hle, hopt, hrob⟩

end ExactLocalReduction

/-! ### 2. Parallel Maximization Decomposition (Section 3.3, Algorithm 2) -/

section MaximizationDecomposition

variable (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)

/-- Supremum epigraph objective violation $\sup_{(\mathbf{w}, d) \in \mathbb{W}^N \times \mathbb{D}}
(J_N(\mathbf{z}(\mathbf{q}, r, \mathbf{w}, d), \mathbf{w}, d) - \gamma)$. -/
noncomputable def maxObjectiveViolation (θ : AugmentedParam N n_q n_r) : ℝ :=
  sSup ((fun sc ↦ P.horizonCost (P.rollout θ.qr sc) sc - θ.γ) '' P.uncertaintySet)

/-- Definitional unfolding of `RobustControlProblem.maxObjectiveViolation`. -/
theorem maxObjectiveViolation_def (θ : AugmentedParam N n_q n_r) :
    P.maxObjectiveViolation θ =
      sSup ((fun sc ↦ P.horizonCost (P.rollout θ.qr sc) sc - θ.γ) '' P.uncertaintySet) := by
  unfold maxObjectiveViolation; rfl

/-- Supremum stage constraint violation $\sup_{(\mathbf{w}, d) \in \mathbb{W}^N \times \mathbb{D}}
g_k(x_k, u_k, w_k, d)_h$ along `P.rollout θ.qr sc` for stage `k` and component `h`. -/
noncomputable def maxStageConstraintViolation (θ : AugmentedParam N n_q n_r) (k : Fin N)
    (h : Fin n_g) : ℝ :=
  sSup ((fun sc ↦ P.stageConstraint k ((P.rollout θ.qr sc).x k.castSucc) ((P.rollout θ.qr sc).u k)
    (sc.w k) sc.d h) '' P.uncertaintySet)

/-- Definitional unfolding of `RobustControlProblem.maxStageConstraintViolation`. -/
theorem maxStageConstraintViolation_def (θ : AugmentedParam N n_q n_r) (k : Fin N) (h : Fin n_g) :
    P.maxStageConstraintViolation θ k h =
      sSup ((fun sc ↦ P.stageConstraint k ((P.rollout θ.qr sc).x k.castSucc)
        ((P.rollout θ.qr sc).u k) (sc.w k) sc.d h) '' P.uncertaintySet) := by
  unfold maxStageConstraintViolation; rfl

end MaximizationDecomposition

section MaximizationDecompositionLemmas

variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

private lemma continuous_evalHorizonCost_sub (hC1 : P.IsC1Problem)
    (qr : PolicyParam N n_q n_r) (γ : ℝ) :
    Continuous (fun sc : Scenario N n_w n_d ↦ P.horizonCost (P.rollout qr sc) sc - γ) :=
  (hC1.contDiff_evalHorizonCost.continuous.comp
    ((WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.comp
      (continuous_const.prodMk continuous_id))).sub continuous_const

private lemma continuous_evalStageConstraint (hC1 : P.IsC1Problem) (k : Fin N) (h : Fin n_g) :
    Continuous (fun p : PolicyParam N n_q n_r × Scenario N n_w n_d ↦
      P.stageConstraint k ((P.rollout p.1 p.2).x k.castSucc) ((P.rollout p.1 p.2).u k)
        (p.2.w k) p.2.d h) :=
  ((contDiff_piLp_apply 2 (i := h)).comp (hC1.contDiff_stageConstraint_comp k
    ((contDiff_piLp_apply 2 (i := k.castSucc)).comp
      (SystemTraj.contDiff_x.comp hC1.contDiff_rollout))
    ((contDiff_piLp_apply 2 (i := k)).comp (SystemTraj.contDiff_u.comp hC1.contDiff_rollout))
    ((contDiff_piLp_apply 2 (i := k)).comp (Scenario.contDiff_w.comp contDiff_withLp_snd))
    (Scenario.contDiff_d.comp contDiff_withLp_snd))).continuous.comp
    (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous

/-- Exact maximization decomposition: under `P.IsC1Problem` and `P.IsCompactUncertainty`,
`P.gMax θ P.uncertaintySet` equals the fold-max over all `(k, h) : Fin N × Fin n_g` of
`P.maxStageConstraintViolation θ k h` starting from `P.maxObjectiveViolation θ`. -/
theorem gMax_eq_decomposed_max (hC1 : P.IsC1Problem) (hU : P.IsCompactUncertainty)
    (θ : AugmentedParam N n_q n_r) :
    P.gMax θ P.uncertaintySet = Finset.univ.fold max (P.maxObjectiveViolation θ)
      (fun kh : Fin N × Fin n_g ↦ P.maxStageConstraintViolation θ kh.1 kh.2) := by
  set rhs := Finset.univ.fold max (P.maxObjectiveViolation θ)
    (fun kh : Fin N × Fin n_g ↦ P.maxStageConstraintViolation θ kh.1 kh.2)
  have hneU := hU.nonempty_uncertaintySet; have hcompU := hU.isCompact_uncertaintySet
  have hbdd_agg : BddAbove ((fun sc ↦ P.aggConstraint (P.rollout θ.qr sc) sc θ.γ) ''
      P.uncertaintySet) := (hcompU.image (hC1.continuous_evalAggConstraint.comp
    (continuous_const.prodMk continuous_id))).bddAbove
  have hbdd_obj : BddAbove ((fun sc ↦ P.horizonCost (P.rollout θ.qr sc) sc - θ.γ) ''
      P.uncertaintySet) := (hcompU.image (continuous_evalHorizonCost_sub hC1 θ.qr θ.γ)).bddAbove
  have hbdd_sc : ∀ k h, BddAbove ((fun sc ↦ P.stageConstraint k ((P.rollout θ.qr sc).x k.castSucc)
      ((P.rollout θ.qr sc).u k) (sc.w k) sc.d h) '' P.uncertaintySet) := fun k h ↦
    (hcompU.image ((continuous_evalStageConstraint hC1 k h).comp
      (continuous_const.prodMk continuous_id))).bddAbove
  have hrhs_ge := (Finset.fold_max_le (b := P.maxObjectiveViolation θ)
    (f := fun kh : Fin N × Fin n_g ↦ P.maxStageConstraintViolation θ kh.1 kh.2)
    (s := Finset.univ) (c := rhs)).1 le_rfl
  refine le_antisymm ?_
    ((Finset.fold_max_le (c := P.gMax θ P.uncertaintySet)).2 ⟨?_, fun kh _ ↦ ?_⟩)
  · rw [P.gMax_eq_sSup]; refine csSup_le (hneU.image _) ?_; rintro _ ⟨sc, hsc, rfl⟩
    exact (P.aggConstraint_le_iff _ _ _ _).2
      ⟨(le_csSup hbdd_obj (mem_image_of_mem _ hsc)).trans hrhs_ge.1, fun k h ↦
        (le_csSup (hbdd_sc k h) (mem_image_of_mem _ hsc)).trans
          (hrhs_ge.2 (k, h) (Finset.mem_univ _))⟩
  · rw [P.maxObjectiveViolation_def, P.gMax_eq_sSup]
    refine csSup_le (hneU.image _) ?_; rintro _ ⟨sc, hsc, rfl⟩
    exact (P.horizonCost_sub_le_aggConstraint (P.rollout θ.qr sc) sc θ.γ).trans
      (le_csSup hbdd_agg (mem_image_of_mem _ hsc))
  · rw [P.maxStageConstraintViolation_def, P.gMax_eq_sSup]
    refine csSup_le (hneU.image _) ?_; rintro _ ⟨sc, hsc, rfl⟩
    exact (P.stageConstraint_le_aggConstraint (P.rollout θ.qr sc) sc θ.γ kh.1 kh.2).trans
      (le_csSup hbdd_agg (mem_image_of_mem _ hsc))

/-- Worst-case scenario recovery from decomposed subproblem maximizers over the `1 + N * n_g`
candidate pool. -/
theorem exists_isWorstCaseScenario_from_decomposed (θ : AugmentedParam N n_q n_r)
    (scObj : Scenario N n_w n_d)
    (hObj : scObj ∈ P.uncertaintySet ∧
      IsMaxOn (fun sc ↦ P.horizonCost (P.rollout θ.qr sc) sc - θ.γ) P.uncertaintySet scObj)
    (scCstr : Fin N → Fin n_g → Scenario N n_w n_d)
    (hCstr : ∀ (k : Fin N) (h : Fin n_g), scCstr k h ∈ P.uncertaintySet ∧
      IsMaxOn (fun sc ↦ P.stageConstraint k ((P.rollout θ.qr sc).x k.castSucc)
        ((P.rollout θ.qr sc).u k) (sc.w k) sc.d h) P.uncertaintySet (scCstr k h)) :
    ∃ sc_star, (sc_star = scObj ∨ ∃ k h, sc_star = scCstr k h) ∧
      P.IsWorstCaseScenario θ sc_star ∧
      P.aggConstraint (P.rollout θ.qr sc_star) sc_star θ.γ = P.gMax θ P.uncertaintySet := by
  let val : Option (Fin N × Fin n_g) → ℝ
    | none => P.horizonCost (P.rollout θ.qr scObj) scObj - θ.γ
    | some kh => P.stageConstraint kh.1 ((P.rollout θ.qr (scCstr kh.1 kh.2)).x kh.1.castSucc)
        ((P.rollout θ.qr (scCstr kh.1 kh.2)).u kh.1) ((scCstr kh.1 kh.2).w kh.1)
        (scCstr kh.1 kh.2).d kh.2
  let cand : Option (Fin N × Fin n_g) → Scenario N n_w n_d
    | none => scObj | some kh => scCstr kh.1 kh.2
  obtain ⟨idx, _, hidx_max⟩ := Finset.exists_max_image (s := (Finset.univ :
    Finset (Option (Fin N × Fin n_g)))) val ⟨none, Finset.mem_univ none⟩
  have hmem : cand idx ∈ P.uncertaintySet := by
    cases idx with | none => exact hObj.1 | some kh => exact (hCstr kh.1 kh.2).1
  have hval_le_agg : val idx ≤ P.aggConstraint (P.rollout θ.qr (cand idx)) (cand idx) θ.γ := by
    cases idx with
    | none => exact P.horizonCost_sub_le_aggConstraint (P.rollout θ.qr scObj) scObj θ.γ
    | some kh =>
      exact P.stageConstraint_le_aggConstraint (P.rollout θ.qr (scCstr kh.1 kh.2))
        (scCstr kh.1 kh.2) θ.γ kh.1 kh.2
  have hworst : P.IsWorstCaseScenario θ (cand idx) := isWorstCaseScenario_iff.2
    ⟨hmem, isMaxOn_iff.2 fun sc hsc ↦ (P.aggConstraint_le_iff _ _ _ _).2
      ⟨(isMaxOn_iff.1 hObj.2 sc hsc).trans
          ((hidx_max none (Finset.mem_univ none)).trans hval_le_agg), fun k h ↦
        (isMaxOn_iff.1 (hCstr k h).2 sc hsc).trans
          ((hidx_max (some (k, h)) (Finset.mem_univ _)).trans hval_le_agg)⟩⟩
  refine ⟨cand idx, ?_, hworst, (P.gMax_eq_of_isWorstCaseScenario hworst).symm⟩
  cases idx with | none => exact Or.inl rfl | some kh => exact Or.inr ⟨kh.1, kh.2, rfl⟩

/-- Under `P.IsC1Problem` and `P.IsCompactUncertainty`, each of the `1 + N * n_g` decomposed
maximization subproblems attains its maximum on `P.uncertaintySet`. -/
theorem IsC1Problem.exists_decomposed_maximizers (hC1 : P.IsC1Problem)
    (hU : P.IsCompactUncertainty) (θ : AugmentedParam N n_q n_r) :
    (∃ scObj ∈ P.uncertaintySet,
      IsMaxOn (fun sc ↦ P.horizonCost (P.rollout θ.qr sc) sc - θ.γ) P.uncertaintySet scObj) ∧
    (∀ (k : Fin N) (h : Fin n_g), ∃ scCstr ∈ P.uncertaintySet,
      IsMaxOn (fun sc ↦ P.stageConstraint k ((P.rollout θ.qr sc).x k.castSucc)
        ((P.rollout θ.qr sc).u k) (sc.w k) sc.d h) P.uncertaintySet scCstr) :=
  ⟨hU.isCompact_uncertaintySet.exists_isMaxOn hU.nonempty_uncertaintySet
    (continuous_evalHorizonCost_sub hC1 θ.qr θ.γ).continuousOn, fun k h ↦
    hU.isCompact_uncertaintySet.exists_isMaxOn hU.nonempty_uncertaintySet
      ((continuous_evalStageConstraint hC1 k h).comp
        (continuous_const.prodMk continuous_id)).continuousOn⟩

end MaximizationDecompositionLemmas

/-! ### 3. Convergence and Envelope Boundedness (Section 3.4.1) -/

section ConvergenceAndBoundedness

variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

private lemma mem_toCompactSIP_feasibleSet_iff (F : Set (AugmentedParam N n_q n_r))
    (H : Set (Scenario N n_w n_d)) (θ : AugmentedParam N n_q n_r) :
    θ ∈ (P.toCompactSIP F H).feasibleSet ↔
      θ ∈ F ∧ ∀ sc ∈ H, P.aggConstraint (P.rollout θ.qr sc) sc θ.γ ≤ 0 := by
  rw [Optimization.SemiInfiniteProgram.mem_feasibleSet_iff, toCompactSIP_baseSet,
    toCompactSIP_indexSet]; simp only [toCompactSIP_constraint]

private lemma toCompactSIP_compact_facts (hC1 : P.IsC1Problem) (hU : P.IsCompactUncertainty)
    {F : Set (AugmentedParam N n_q n_r)} (hF : IsCompact F) :
    IsCompact (P.toCompactSIP F P.uncertaintySet).baseSet ∧
    (P.toCompactSIP F P.uncertaintySet).indexSet.Nonempty ∧
    IsCompact (P.toCompactSIP F P.uncertaintySet).indexSet ∧
    ContinuousOn (fun p : AugmentedParam N n_q n_r × Scenario N n_w n_d ↦
        (P.toCompactSIP F P.uncertaintySet).constraint p.1 p.2)
      ((P.toCompactSIP F P.uncertaintySet).baseSet ×ˢ
        (P.toCompactSIP F P.uncertaintySet).indexSet) := by
  refine ⟨by rw [toCompactSIP_baseSet]; exact hF,
    by rw [toCompactSIP_indexSet]; exact hU.nonempty_uncertaintySet,
    by rw [toCompactSIP_indexSet]; exact hU.isCompact_uncertaintySet, ?_⟩
  simp only [toCompactSIP_constraint]; exact hC1.continuous_evalAggConstraint.continuousOn

private lemma isCompact_evalAggConstraint_equicontinuous (hC1 : P.IsC1Problem)
    (hU : P.IsCompactUncertainty) {F : Set (AugmentedParam N n_q n_r)} (hF : IsCompact F) :
    VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun sc θ ↦ (P.toCompactSIP F P.uncertaintySet).constraint θ sc)
      (P.toCompactSIP F P.uncertaintySet).indexSet
      (P.toCompactSIP F P.uncertaintySet).baseSet := by
  obtain ⟨hF', _, hU', hcont⟩ := toCompactSIP_compact_facts hC1 hU hF
  exact (P.toCompactSIP F P.uncertaintySet).isEquicontinuousFamilyOn_of_isCompact_prod hF' hU' hcont

private lemma continuousOn_toCompactSIP_obj (F : Set (AugmentedParam N n_q n_r))
    (H : Set (Scenario N n_w n_d)) :
    ContinuousOn (P.toCompactSIP F H).obj (P.toCompactSIP F H).baseSet := by
  rw [toCompactSIP_obj]; exact (AugmentedParam.contDiff_γ (n := 1)).continuous.continuousOn

/-- Bridge connecting optimality of `P.toCompactSIP F H` to lifted worst-case cost optimality on
`F_qr` when `F` projects into `F_qr` and contains the tight epigraph point for each feasible
`qr ∈ F_qr`. -/
theorem isOptimal_toCompactSIP_iff_lifted {F : Set (AugmentedParam N n_q n_r)}
    {F_qr : Set (PolicyParam N n_q n_r)} {H : Set (Scenario N n_w n_d)}
    {θ : AugmentedParam N n_q n_r} (hH : H.Nonempty)
    (hbdd : ∀ qr ∈ F_qr, (∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout qr sc) sc) →
      BddAbove ((fun sc ↦ P.horizonCost (P.rollout qr sc) sc) '' H))
    (hF_proj : ∀ θ' ∈ F, θ'.qr ∈ F_qr)
    (hF_epi : ∀ qr ∈ F_qr, (∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout qr sc) sc) →
      AugmentedParam.mk' qr (P.worstCaseCostOn H qr) ∈ F) :
    (P.toCompactSIP F H).IsOptimal θ ↔
      θ.qr ∈ F_qr ∧ (∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout θ.qr sc) sc) ∧
        θ.γ = P.worstCaseCostOn H θ.qr ∧ IsMinOn (P.worstCaseCostOn H)
          {qr ∈ F_qr | ∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout qr sc) sc} θ.qr := by
  have mk_feas : ∀ qr ∈ F_qr, (∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout qr sc) sc) →
      AugmentedParam.mk' qr (P.worstCaseCostOn H qr) ∈ (P.toCompactSIP F H).feasibleSet :=
    fun qr hqr hcstr ↦ (mem_toCompactSIP_feasibleSet_iff F H _).2
      ⟨hF_epi qr hqr hcstr, fun sc hsc ↦ (P.aggConstraint_nonpos_iff _ _ _).2
        ⟨by rw [P.worstCaseCostOn_def]; exact le_csSup (hbdd qr hqr hcstr) (mem_image_of_mem _ hsc),
          hcstr sc hsc⟩⟩
  rw [Optimization.SemiInfiniteProgram.isOptimal_iff]; constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hθF, hθH⟩ := (mem_toCompactSIP_feasibleSet_iff F H θ).1 hfeas
    have hpt := fun sc hsc ↦ (P.aggConstraint_nonpos_iff (P.rollout θ.qr sc) sc θ.γ).1 (hθH sc hsc)
    have hγ_eq : θ.γ = P.worstCaseCostOn H θ.qr := by
      have h1 := isMinOn_iff.1 hmin _ (mk_feas θ.qr (hF_proj θ hθF) fun sc hsc ↦ (hpt sc hsc).2)
      simp only [toCompactSIP_obj, AugmentedParam.γ_mk'] at h1
      rw [P.worstCaseCostOn_def] at h1 ⊢
      exact le_antisymm h1 (csSup_le (hH.image _) (forall_mem_image.2 fun sc hsc ↦ (hpt sc hsc).1))
    refine ⟨hF_proj θ hθF, fun sc hsc ↦ (hpt sc hsc).2, hγ_eq,
      isMinOn_iff.2 fun qr' ⟨hqr', hcstr'⟩ ↦ ?_⟩
    have h2 := isMinOn_iff.1 hmin _ (mk_feas qr' hqr' hcstr')
    simp only [toCompactSIP_obj, AugmentedParam.γ_mk'] at h2; exact hγ_eq ▸ h2
  · rintro ⟨hqr_mem, hcstr, hγ_eq, hmin_lift⟩
    have hfeas_θ : θ ∈ (P.toCompactSIP F H).feasibleSet := by
      have h := mk_feas θ.qr hqr_mem hcstr; rwa [← hγ_eq, AugmentedParam.mk'_qr_γ] at h
    refine ⟨hfeas_θ, isMinOn_iff.2 fun θ' hfeas' ↦ ?_⟩
    obtain ⟨hθ'F, hθ'H⟩ := (mem_toCompactSIP_feasibleSet_iff F H θ').1 hfeas'
    have hpt' := fun sc hsc ↦
      (P.aggConstraint_nonpos_iff (P.rollout θ'.qr sc) sc θ'.γ).1 (hθ'H sc hsc)
    have hle1 := isMinOn_iff.1 hmin_lift θ'.qr ⟨hF_proj θ' hθ'F, fun sc hsc ↦ (hpt' sc hsc).2⟩
    have hle2 : P.worstCaseCostOn H θ'.qr ≤ θ'.γ := by
      rw [P.worstCaseCostOn_def]
      exact csSup_le (hH.image _) (forall_mem_image.2 fun sc hsc ↦ (hpt' sc hsc).1)
    simp only [toCompactSIP_obj]; exact hγ_eq ▸ hle1.trans hle2

/-- Convergence of exact local reduction on compact `F` under `P.IsC1Problem` and
`P.IsCompactUncertainty`. -/
theorem thm_convergence (hC1 : P.IsC1Problem) (hU : P.IsCompactUncertainty)
    {F : Set (AugmentedParam N n_q n_r)} (hF : IsCompact F)
    {H : ℕ → Set (Scenario N n_w n_d)} {θ : ℕ → AugmentedParam N n_q n_r}
    {sc : ℕ → Scenario N n_w n_d}
    (hseq : (P.toCompactSIP F P.uncertaintySet).IsLocalReductionSeq H θ sc) :
    (∀ θ_star, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun j ↦ θ (φ j)) atTop (𝓝 θ_star) →
      (P.toCompactSIP F P.uncertaintySet).IsOptimal θ_star) ∧
    (∃ θ_star, (P.toCompactSIP F P.uncertaintySet).IsOptimal θ_star ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ θ (φ j)) atTop (𝓝 θ_star)) ∧
    (Monotone (fun j ↦ (θ j).γ) ∧
      ∀ θ_star, (P.toCompactSIP F P.uncertaintySet).IsOptimal θ_star →
        (∀ j, (θ j).γ ≤ θ_star.γ) ∧ Tendsto (fun j ↦ (θ j).γ) atTop (𝓝 θ_star.γ)) ∧
    Tendsto (fun j ↦ max 0 (P.gMax (θ j) P.uncertaintySet)) atTop (𝓝 0) ∧
    (∀ θ_star, (∀ y, (P.toCompactSIP F P.uncertaintySet).IsOptimal y → y = θ_star) →
      Tendsto θ atTop (𝓝 θ_star)) := by
  have hequi := isCompact_evalAggConstraint_equicontinuous hC1 hU hF
  have hf := continuousOn_toCompactSIP_obj (P := P) F P.uncertaintySet
  obtain ⟨hF', hU_ne, hU_comp, hcont_cstr⟩ := toCompactSIP_compact_facts hC1 hU hF
  have hmono : Monotone (fun j ↦ (θ j).γ) := by
    have hm := hseq.mono_obj; simp only [toCompactSIP_obj] at hm; exact hm
  refine ⟨fun _ _ hφ hlim ↦ (hseq.isOptimal_of_tendsto_of_isCompact_prod hF'
      hU_comp hf hcont_cstr hφ hlim).1, hseq.exists_clusterPt_isOptimal hF' hequi hf,
    ⟨hmono, fun _ hopt ↦ ⟨fun j ↦ by
        have hle := hseq.obj_le_of_mem_feasibleSet j
          (Optimization.SemiInfiniteProgram.isOptimal_iff.1 hopt).1
        simp only [toCompactSIP_obj] at hle; exact hle, by
        have ht := hseq.tendsto_obj hF' hequi hf hopt
        simp only [toCompactSIP_obj] at ht; exact ht⟩⟩,
    ?_, fun _ huniq ↦ hseq.tendsto_of_unique_isOptimal hF' hequi hf huniq⟩
  simpa only [maxViolation_toCompactSIP] using
    hseq.tendsto_max_zero_maxViolation hF' hU_ne hU_comp hcont_cstr

/-- Specialization of `thm_convergence` to any `IsExactLocalReductionSeq`. -/
theorem IsExactLocalReductionSeq.thm_convergence (hC1 : P.IsC1Problem)
    (hU : P.IsCompactUncertainty) {F : Set (AugmentedParam N n_q n_r)} (hF : IsCompact F)
    {H : ℕ → Set (Scenario N n_w n_d)} {θ : ℕ → AugmentedParam N n_q n_r}
    {sc : ℕ → Scenario N n_w n_d} (hseq : P.IsExactLocalReductionSeq F H θ sc) :
    (∀ θ_star, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun j ↦ θ (φ j)) atTop (𝓝 θ_star) →
      (P.toCompactSIP F P.uncertaintySet).IsOptimal θ_star) ∧
    (∃ θ_star, (P.toCompactSIP F P.uncertaintySet).IsOptimal θ_star ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ θ (φ j)) atTop (𝓝 θ_star)) ∧
    (Monotone (fun j ↦ (θ j).γ) ∧
      ∀ θ_star, (P.toCompactSIP F P.uncertaintySet).IsOptimal θ_star →
        (∀ j, (θ j).γ ≤ θ_star.γ) ∧ Tendsto (fun j ↦ (θ j).γ) atTop (𝓝 θ_star.γ)) ∧
    Tendsto (fun j ↦ max 0 (P.gMax (θ j) P.uncertaintySet)) atTop (𝓝 0) ∧
    (∀ θ_star, (∀ y, (P.toCompactSIP F P.uncertaintySet).IsOptimal y → y = θ_star) →
      Tendsto θ atTop (𝓝 θ_star)) :=
  P.thm_convergence hC1 hU hF hseq.toIsLocalReductionSeq

/-- Convergence of `(ε, δ)`-approximate Mitsos local reduction on compact `F`. -/
theorem thm_convergence_approx (hC1 : P.IsC1Problem) (hU : P.IsCompactUncertainty)
    {F : Set (AugmentedParam N n_q n_r)} (hF : IsCompact F)
    {H : ℕ → Set (Scenario N n_w n_d)} {θ : ℕ → AugmentedParam N n_q n_r}
    {sc : ℕ → Scenario N n_w n_d} {ε δ : ℕ → ℝ}
    (hseq : (P.toCompactSIP F P.uncertaintySet).IsApproxLocalReductionSeq H θ sc ε δ) :
    (∀ θ_star, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun j ↦ θ (φ j)) atTop (𝓝 θ_star) →
      (P.toCompactSIP F P.uncertaintySet).IsOptimal θ_star) ∧
    (∃ θ_star, (P.toCompactSIP F P.uncertaintySet).IsOptimal θ_star ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ θ (φ j)) atTop (𝓝 θ_star)) ∧
    (∀ θ_star, (P.toCompactSIP F P.uncertaintySet).IsOptimal θ_star →
      Tendsto (fun j ↦ (θ j).γ) atTop (𝓝 θ_star.γ)) ∧
    Tendsto (fun j ↦ max 0 (P.gMax (θ j) P.uncertaintySet)) atTop (𝓝 0) ∧
    (∀ θ_star, (∀ y, (P.toCompactSIP F P.uncertaintySet).IsOptimal y → y = θ_star) →
      Tendsto θ atTop (𝓝 θ_star)) := by
  have hequi := isCompact_evalAggConstraint_equicontinuous hC1 hU hF
  have hf := continuousOn_toCompactSIP_obj (P := P) F P.uncertaintySet
  obtain ⟨hF', hU_ne, hU_comp, hcont_cstr⟩ := toCompactSIP_compact_facts hC1 hU hF
  refine ⟨fun _ _ hφ hlim ↦ (hseq.isOptimal_of_tendsto_of_isCompact_prod hF'
      hU_comp hf hcont_cstr hφ hlim).1, hseq.exists_clusterPt_isOptimal hF' hequi hf,
    fun _ hopt ↦ by
      have ht := hseq.tendsto_obj hF' hequi hf hopt; simp only [toCompactSIP_obj] at ht; exact ht,
    ?_, fun _ huniq ↦ hseq.tendsto_of_unique_isOptimal hF' hequi hf huniq⟩
  simpa only [maxViolation_toCompactSIP] using
    hseq.tendsto_max_zero_maxViolation hF' hU_ne hU_comp hcont_cstr

/-- Continuity and uniform boundedness of `P.gMax · P.uncertaintySet` on `F` and pointwise uniform
boundedness of `aggConstraint` on `F ×ˢ P.uncertaintySet`. -/
theorem rem_boundedG (hC1 : P.IsC1Problem) (hU : P.IsCompactUncertainty)
    {F : Set (AugmentedParam N n_q n_r)} (hF_ne : F.Nonempty) (hF : IsCompact F) :
    ContinuousOn (fun θ ↦ P.gMax θ P.uncertaintySet) F ∧
    (∃ m M : ℝ, ∀ θ ∈ F, m ≤ P.gMax θ P.uncertaintySet ∧ P.gMax θ P.uncertaintySet ≤ M) ∧
    (∃ m M : ℝ, ∀ θ ∈ F, ∀ sc ∈ P.uncertaintySet,
      m ≤ P.aggConstraint (P.rollout θ.qr sc) sc θ.γ ∧
        P.aggConstraint (P.rollout θ.qr sc) sc θ.γ ≤ M) := by
  have hF_ne' : (P.toCompactSIP F P.uncertaintySet).baseSet.Nonempty := by
    rw [toCompactSIP_baseSet]; exact hF_ne
  obtain ⟨hF', hU_ne, hU_comp, hcont_cstr⟩ := toCompactSIP_compact_facts hC1 hU hF
  have hcont_gMax : ContinuousOn (fun θ ↦ P.gMax θ P.uncertaintySet) F := by
    have h := (P.toCompactSIP F P.uncertaintySet).continuousOn_maxViolation_of_isCompact
      hF' hU_ne hU_comp hcont_cstr
    rw [toCompactSIP_baseSet] at h
    exact (funext fun θ ↦ (P.maxViolation_toCompactSIP F P.uncertaintySet θ).symm) ▸ h
  obtain ⟨θ_min, _, hmin⟩ := hF.exists_isMinOn hF_ne hcont_gMax
  obtain ⟨θ_max, _, hmax⟩ := hF.exists_isMaxOn hF_ne hcont_gMax
  have hbnds := (P.toCompactSIP F P.uncertaintySet).exists_bounds_on_isCompact_prod
    hF_ne' hF' hU_ne hU_comp hcont_cstr
  simp only [toCompactSIP_baseSet, toCompactSIP_indexSet, toCompactSIP_constraint] at hbnds
  exact ⟨hcont_gMax, ⟨P.gMax θ_min P.uncertaintySet, P.gMax θ_max P.uncertaintySet,
      fun θ hθ ↦ ⟨isMinOn_iff.1 hmin θ hθ, isMaxOn_iff.1 hmax θ hθ⟩⟩, hbnds⟩

end ConvergenceAndBoundedness

end RobustControlProblem

/-! ### 4. Counterexample and Benchmark Definitions -/

section CounterexamplesAndBenchmarks

private lemma isCompact_vec1_Icc (a b : ℝ) : IsCompact {v : Vec 1 | v 0 ∈ Set.Icc a b} := by
  have himg : (@WithLp.toLp 2 (Fin 1 → ℝ)) '' (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b) =
      {v : Vec 1 | v 0 ∈ Set.Icc a b} := by
    ext v; exact ⟨by rintro ⟨f, hf, rfl⟩; exact hf 0 (mem_univ 0),
      fun hv ↦ ⟨v.ofLp, fun i _ ↦ by fin_cases i; exact hv, rfl⟩⟩
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous

private lemma vec1_zero_mem_Icc : (0 : Vec 1) ∈ {v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num

/-- Concrete two-stage ($N = 2$) $C^1$ robust control problem with $x_0 = 2$, $x_{k+1} = 0$,
$g_k(x_k, u_k, w_k, d) = x_k + w_k - 1$, and $w_k, d \in [-1, 1]$. -/
def omitK0Problem : RobustControlProblem 2 1 1 1 1 1 1 1 :=
  RobustControlProblem.ofMemorylessPolicy (WithLp.toLp 2 fun _ : Fin 1 ↦ (2 : ℝ))
    (fun _ _ _ _ _ ↦ 0) (fun _ _ q r ↦ q + r) (fun x _ _ ↦ (x 0) ^ 2) (fun _ _ _ _ _ ↦ 0)
    (fun _ x _ w _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 + w 0 - 1)
    {w | w 0 ∈ Set.Icc (-1 : ℝ) 1} {d | d 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `omitK0Problem`. -/
theorem omitK0Problem_def : omitK0Problem =
    RobustControlProblem.ofMemorylessPolicy (WithLp.toLp 2 fun _ : Fin 1 ↦ (2 : ℝ))
      (fun _ _ _ _ _ ↦ 0) (fun _ _ q r ↦ q + r) (fun x _ _ ↦ (x 0) ^ 2) (fun _ _ _ _ _ ↦ 0)
      (fun _ x _ w _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 + w 0 - 1)
      {w | w 0 ∈ Set.Icc (-1 : ℝ) 1} {d | d 0 ∈ Set.Icc (-1 : ℝ) 1} := by unfold omitK0Problem; rfl

/-- Counterexample for omitting $k = 0$ in the maximization decomposition: `omitK0Problem` is a
$C^1$ problem with compact nonempty uncertainty (`N = 2`), yet at `θ = (0, 0)` the restricted
maximum over the objective and stage `k = 1` is `≤ 0` while `gMax = 2 > 0`. -/
theorem alg2_omitting_k0_counterexample :
    omitK0Problem.IsC1Problem ∧ omitK0Problem.IsCompactUncertainty ∧
    let θ : AugmentedParam 2 1 1 := AugmentedParam.mk' 0 0
    max (omitK0Problem.maxObjectiveViolation θ) (omitK0Problem.maxStageConstraintViolation θ 1 0) ≤
      0 ∧
    max (omitK0Problem.maxObjectiveViolation θ) (omitK0Problem.maxStageConstraintViolation θ 1 0) <
      omitK0Problem.gMax θ omitK0Problem.uncertaintySet ∧
    omitK0Problem.gMax θ omitK0Problem.uncertaintySet = 2 ∧ ¬ omitK0Problem.IsRobustSolution θ := by
  have hC1 : omitK0Problem.IsC1Problem :=
    { contDiff_dynamics := fun _ ↦ contDiff_const, contDiff_stageCost := fun _ ↦ contDiff_const
      contDiff_policy := fun k ↦ ((contDiff_piLp_apply 2 (i := Fin.last k.1)).comp
        (contDiff_withLp_fst.comp contDiff_withLp_snd)).add
        (contDiff_withLp_snd.comp contDiff_withLp_snd)
      contDiff_terminalCost := ((contDiff_piLp_apply 2 (i := 0)).comp contDiff_withLp_fst).pow 2
      contDiff_stageConstraint := fun _ ↦ contDiff_piLp' 2 fun _ ↦
        (((contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp
            (contDiff_withLp_fst.comp contDiff_withLp_fst)).add
          ((contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp
            (contDiff_withLp_fst.comp contDiff_withLp_snd))).sub contDiff_const }
  have hU : omitK0Problem.IsCompactUncertainty :=
    ⟨⟨0, vec1_zero_mem_Icc⟩, isCompact_vec1_Icc (-1) 1,
      ⟨0, vec1_zero_mem_Icc⟩, isCompact_vec1_Icc (-1) 1⟩
  refine ⟨hC1, hU, ?_⟩; dsimp only
  let θ : AugmentedParam 2 1 1 := AugmentedParam.mk' 0 0
  have hx0 : ∀ sc, (omitK0Problem.rollout 0 sc).x 0 0 = 2 :=
    fun sc ↦ congrArg (fun v : Vec 1 ↦ v 0) (omitK0Problem.rollout_x_zero 0 sc)
  have hx1 : ∀ sc, (omitK0Problem.rollout 0 sc).x 1 0 = 0 :=
    fun sc ↦ congrArg (fun v : Vec 1 ↦ v 0) (omitK0Problem.rollout_x_succ 0 sc 0)
  have hx2 : ∀ sc, (omitK0Problem.rollout 0 sc).x 2 0 = 0 :=
    fun sc ↦ congrArg (fun v : Vec 1 ↦ v 0) (omitK0Problem.rollout_x_succ 0 sc 1)
  have hobj_val : ∀ sc, omitK0Problem.horizonCost (omitK0Problem.rollout θ.qr sc) sc - θ.γ = 0 :=
    fun sc ↦ by
      rw [RobustControlProblem.horizonCost_def]
      change ((omitK0Problem.rollout 0 sc).x (Fin.last 2) 0) ^ 2 + ∑ _ : Fin 2, (0 : ℝ) - 0 = 0
      rw [show Fin.last 2 = (2 : Fin 3) from rfl, hx2 sc]; norm_num
  have hobj_max : omitK0Problem.maxObjectiveViolation θ = 0 := by
    rw [RobustControlProblem.maxObjectiveViolation_def]
    refine le_antisymm (csSup_le (hU.nonempty_uncertaintySet.image _)
      (by rintro _ ⟨sc, _, rfl⟩; exact (hobj_val sc).le)) ?_
    obtain ⟨sc, hsc⟩ := hU.nonempty_uncertaintySet
    exact le_trans (hobj_val sc).symm.le
      (le_csSup ⟨0, by rintro _ ⟨s, _, rfl⟩; exact (hobj_val s).le⟩ (mem_image_of_mem _ hsc))
  have hc1_le : omitK0Problem.maxStageConstraintViolation θ 1 0 ≤ 0 := by
    rw [RobustControlProblem.maxStageConstraintViolation_def]
    refine csSup_le (hU.nonempty_uncertaintySet.image _) ?_; rintro _ ⟨sc, hsc, rfl⟩
    simp only [RobustControlProblem.mem_uncertaintySet_iff,
      RobustControlProblem.mem_distTrajSet_iff] at hsc
    change (omitK0Problem.rollout 0 sc).x 1 0 + sc.w 1 0 - 1 ≤ 0; linarith [hx1 sc, (hsc.1 1).2]
  have hc0_ub : ∀ sc ∈ omitK0Problem.uncertaintySet,
      omitK0Problem.stageConstraint 0 ((omitK0Problem.rollout θ.qr sc).x (0 : Fin 2).castSucc)
        ((omitK0Problem.rollout θ.qr sc).u 0) (sc.w 0) sc.d 0 ≤ 2 := fun sc hsc ↦ by
    simp only [RobustControlProblem.mem_uncertaintySet_iff,
      RobustControlProblem.mem_distTrajSet_iff] at hsc
    change (omitK0Problem.rollout 0 sc).x 0 0 + sc.w 0 0 - 1 ≤ 2; linarith [hx0 sc, (hsc.1 0).2]
  have hc0_eq : omitK0Problem.maxStageConstraintViolation θ 0 0 = 2 := by
    rw [RobustControlProblem.maxStageConstraintViolation_def]
    refine le_antisymm (csSup_le (hU.nonempty_uncertaintySet.image _)
      (by rintro _ ⟨sc, hsc, rfl⟩; exact hc0_ub sc hsc)) ?_
    let sc1 : Scenario 2 1 1 :=
      Scenario.mk' (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) 0
    have hsc1 : sc1 ∈ omitK0Problem.uncertaintySet := by
      simp only [RobustControlProblem.mem_uncertaintySet_iff,
        RobustControlProblem.mem_distTrajSet_iff]
      exact ⟨fun _ ↦ by change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num, vec1_zero_mem_Icc⟩
    refine le_trans ?_
      (le_csSup ⟨2, by rintro _ ⟨sc, hsc, rfl⟩; exact hc0_ub sc hsc⟩ (mem_image_of_mem _ hsc1))
    change (2 : ℝ) ≤ (omitK0Problem.rollout 0 sc1).x 0 0 + 1 - 1; linarith [hx0 sc1]
  have hgMax_eq : omitK0Problem.gMax θ omitK0Problem.uncertaintySet = 2 := by
    rw [omitK0Problem.gMax_eq_decomposed_max hC1 hU θ]
    refine le_antisymm ((Finset.fold_max_le (c := 2)).2 ⟨by linarith [hobj_max], fun ⟨k, h⟩ _ ↦ by
      fin_cases h; fin_cases k
      · exact hc0_eq.le
      · exact hc1_le.trans (by norm_num)⟩) ?_
    have hfold := (Finset.fold_max_le (b := omitK0Problem.maxObjectiveViolation θ)
      (f := fun kh : Fin 2 × Fin 1 ↦ omitK0Problem.maxStageConstraintViolation θ kh.1 kh.2)
      (s := Finset.univ) (c := Finset.univ.fold max (omitK0Problem.maxObjectiveViolation θ)
        (fun kh : Fin 2 × Fin 1 ↦ omitK0Problem.maxStageConstraintViolation θ kh.1 kh.2))).1 le_rfl
    linarith [hfold.2 (0, 0) (Finset.mem_univ (0, 0)), hc0_eq]
  refine ⟨max_le hobj_max.le hc1_le, by linarith [max_le hobj_max.le hc1_le], hgMax_eq, ?_⟩
  rw [hC1.isRobustSolution_iff_gMax_nonpos hU, hgMax_eq]; norm_num

/-- Compact convex policy-parameter ball `Metric.closedBall 0 1` for `twoStageBenchmark`. -/
noncomputable def benchFqr : Set (PolicyParam 2 1 1) := Metric.closedBall 0 1
/-- Definitional unfolding of `benchFqr`. -/
theorem benchFqr_def : benchFqr = Metric.closedBall (0 : PolicyParam 2 1 1) 1 := by
  unfold benchFqr; rfl

/-- Compact epigraph-augmented domain `closedBall 0 1 × [0, 20]` for `twoStageBenchmark`. -/
noncomputable def benchF : Set (AugmentedParam 2 1 1) :=
  {θ | θ.qr ∈ benchFqr ∧ θ.γ ∈ Set.Icc (0 : ℝ) 20}
/-- Definitional unfolding of `benchF`. -/
theorem benchF_def : benchF = {θ : AugmentedParam 2 1 1 | θ.qr ∈ benchFqr ∧
    θ.γ ∈ Set.Icc (0 : ℝ) 20} := by unfold benchF; rfl

/-- Upper extreme scenario `(w = (1, 1), d = 1)` for `twoStageBenchmark`. -/
def benchScPos : Scenario 2 1 1 :=
  Scenario.mk' (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
    (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
/-- Definitional unfolding of `benchScPos`. -/
theorem benchScPos_def : benchScPos =
    Scenario.mk' (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) := by unfold benchScPos; rfl

/-- Lower extreme scenario `(w = (-1, -1), d = -1)` for `twoStageBenchmark`. -/
def benchScNeg : Scenario 2 1 1 :=
  Scenario.mk' (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ))
    (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ))
/-- Definitional unfolding of `benchScNeg`. -/
theorem benchScNeg_def : benchScNeg =
    Scenario.mk' (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) := by unfold benchScNeg; rfl

end CounterexamplesAndBenchmarks

end Papers.arxiv_2303_08540
