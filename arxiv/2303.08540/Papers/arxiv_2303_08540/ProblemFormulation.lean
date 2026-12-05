module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Zagorowska, Paola Falugi, Edward
   O'Dwyer, Eric C. Kerrigan, "Automatic scenario generation for efficient solution of robust
   optimal control problems", arXiv:2303.08540 (v1), https://arxiv.org/abs/2303.08540, DOI:
   https://doi.org/10.1002/rnc.7038. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Basic
public import Papers.arxiv_2303_08540.Rollout

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Lifted, Epigraph, Semi-Infinite, and Max-Reformulated Control Equivalences

This module formalizes Sections 2.3.2 and 2.3.3 of Marta Zagorowska, Paola Falugi, Edward
O'Dwyer, and Eric C. Kerrigan, *Automatic scenario generation for efficient solution of robust
optimal control problems*, International Journal of Robust and Nonlinear Control
(`arXiv:2303.08540v1`, DOI `10.1002/rnc.7038`), in Lean with standard axioms:

- Lifted minimax formulation (`IsLiftedFeasible`, `liftedObjectiveOn`, `worstCaseCostOn`,
  `IsLiftedOptimal`), epigraph formulation (`IsEpigraphFeasible`, `IsEpigraphOptimal`),
  aggregated constraint $G(\mathbf{x}, \mathbf{u}, \mathbf{w}, d, \gamma)$ (`aggConstraint`),
  and semi-infinite program `toSemiInfiniteProgram` / `toCompactSIP`.
- Optimality equivalences connecting the lifted problem, the epigraph problem, the semi-infinite
  formulation (`thm_mainResult_epigraph_optimal_iff`, `thm_mainResult_sip_optimal_iff`,
  `thm_mainResult_optimal_iff`, `thm_mainResult_optimal_iff_of_isCompact`), and the
  max-reformulated problem (`IsMaxReformFeasible`, `IsMaxReformOptimal`,
  `maxReform_feasible_iff_sip_feasible`, `thm_mainResult_previsedMax_optimal_iff`,
  `thm_mainResult_previsedMax_optimal_iff_of_isCompact`).
- Supremum constraint violation `gMax`, worst-case scenarios `IsWorstCaseScenario`, existence
  under $C^1$ data and compact nonempty uncertainty (`IsC1Problem.exists_isWorstCaseScenario`),
  robust solutions `IsRobustSolution`, finite-scenario robustness `IsRobustToScenarios`, and the
  concrete two-stage non-vacuity witness `twoStageBenchmark`.
-/

public section

namespace Papers.arxiv_2303_08540

open PaperLib Set
open scoped BigOperators Topology

namespace RobustControlProblem

variable {N n_x n_u n_w n_d n_q n_r n_g : ℕ}

/-! ### 1. Lifted Minimax and Epigraph Formulations -/

section FormulationDefs
variable (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)

/-- Feasibility for the lifted robust optimal control problem $\mathcal{P}_N(\mathbb{H})$. -/
def IsLiftedFeasible (H : Set (Scenario N n_w n_d)) (qr : PolicyParam N n_q n_r)
    (trajFam : H → SystemTraj N n_x n_u) : Prop :=
  (∀ i : H, trajFam i = P.rollout qr i.1) ∧ (∀ i : H, P.AllStageConstraintsNonpos (trajFam i) i.1)

/-- Definitional unfolding of `RobustControlProblem.IsLiftedFeasible`. -/
theorem isLiftedFeasible_def (H : Set (Scenario N n_w n_d)) (qr : PolicyParam N n_q n_r)
    (trajFam : H → SystemTraj N n_x n_u) :
    P.IsLiftedFeasible H qr trajFam =
      ((∀ i : H, trajFam i = P.rollout qr i.1) ∧
        (∀ i : H, P.AllStageConstraintsNonpos (trajFam i) i.1)) := by
  unfold IsLiftedFeasible; rfl

/-- Supremum cost $\sup_{i \in H} J_N(\mathrm{trajFam}(i), i)$ of an indexed trajectory family.
-/
noncomputable def liftedObjectiveOn (H : Set (Scenario N n_w n_d))
    (trajFam : H → SystemTraj N n_x n_u) : ℝ :=
  sSup (Set.range fun i : H ↦ P.horizonCost (trajFam i) i.1)

/-- Definitional unfolding of `RobustControlProblem.liftedObjectiveOn`. -/
theorem liftedObjectiveOn_def (H : Set (Scenario N n_w n_d))
    (trajFam : H → SystemTraj N n_x n_u) :
    P.liftedObjectiveOn H trajFam =
      sSup (Set.range fun i : H ↦ P.horizonCost (trajFam i) i.1) := by
  unfold liftedObjectiveOn; rfl

/-- Worst-case rolled-out horizon cost $\sup_{sc \in H} J_N(\mathbf{z}(\mathbf{q}, r, sc), sc)$.
-/
noncomputable def worstCaseCostOn (H : Set (Scenario N n_w n_d))
    (qr : PolicyParam N n_q n_r) : ℝ :=
  sSup ((fun sc ↦ P.horizonCost (P.rollout qr sc) sc) '' H)

/-- Definitional unfolding of `RobustControlProblem.worstCaseCostOn`. -/
theorem worstCaseCostOn_def (H : Set (Scenario N n_w n_d)) (qr : PolicyParam N n_q n_r) :
    P.worstCaseCostOn H qr =
      sSup ((fun sc ↦ P.horizonCost (P.rollout qr sc) sc) '' H) := by
  unfold worstCaseCostOn; rfl

/-- Global optimality for the lifted robust optimal control problem $\mathcal{P}_N(\mathbb{H})$.
-/
def IsLiftedOptimal (H : Set (Scenario N n_w n_d)) (qr : PolicyParam N n_q n_r)
    (trajFam : H → SystemTraj N n_x n_u) : Prop :=
  P.IsLiftedFeasible H qr trajFam ∧
    ∀ (qr' : PolicyParam N n_q n_r) (trajFam' : H → SystemTraj N n_x n_u),
      P.IsLiftedFeasible H qr' trajFam' →
        P.liftedObjectiveOn H trajFam ≤ P.liftedObjectiveOn H trajFam'

/-- Definitional unfolding of `RobustControlProblem.IsLiftedOptimal`. -/
theorem isLiftedOptimal_def (H : Set (Scenario N n_w n_d)) (qr : PolicyParam N n_q n_r)
    (trajFam : H → SystemTraj N n_x n_u) :
    P.IsLiftedOptimal H qr trajFam =
      (P.IsLiftedFeasible H qr trajFam ∧
        ∀ (qr' : PolicyParam N n_q n_r) (trajFam' : H → SystemTraj N n_x n_u),
          P.IsLiftedFeasible H qr' trajFam' →
            P.liftedObjectiveOn H trajFam ≤ P.liftedObjectiveOn H trajFam') := by
  unfold IsLiftedOptimal; rfl

/-- Feasibility for the epigraph-lifted control problem introducing scalar upper bound $\gamma$.
-/
def IsEpigraphFeasible (H : Set (Scenario N n_w n_d)) (θ : AugmentedParam N n_q n_r)
    (trajFam : H → SystemTraj N n_x n_u) : Prop :=
  (∀ i : H, trajFam i = P.rollout θ.qr i.1) ∧
    (∀ i : H, P.AllStageConstraintsNonpos (trajFam i) i.1) ∧
    (∀ i : H, P.horizonCost (trajFam i) i.1 ≤ θ.γ)

/-- Definitional unfolding of `RobustControlProblem.IsEpigraphFeasible`. -/
theorem isEpigraphFeasible_def (H : Set (Scenario N n_w n_d)) (θ : AugmentedParam N n_q n_r)
    (trajFam : H → SystemTraj N n_x n_u) :
    P.IsEpigraphFeasible H θ trajFam =
      ((∀ i : H, trajFam i = P.rollout θ.qr i.1) ∧
        (∀ i : H, P.AllStageConstraintsNonpos (trajFam i) i.1) ∧
        (∀ i : H, P.horizonCost (trajFam i) i.1 ≤ θ.γ)) := by
  unfold IsEpigraphFeasible; rfl

/-- Global optimality for the epigraph-lifted control problem minimizing $\gamma$. -/
def IsEpigraphOptimal (H : Set (Scenario N n_w n_d)) (θ : AugmentedParam N n_q n_r)
    (trajFam : H → SystemTraj N n_x n_u) : Prop :=
  P.IsEpigraphFeasible H θ trajFam ∧
    ∀ (θ' : AugmentedParam N n_q n_r) (trajFam' : H → SystemTraj N n_x n_u),
      P.IsEpigraphFeasible H θ' trajFam' → θ.γ ≤ θ'.γ

/-- Definitional unfolding of `RobustControlProblem.IsEpigraphOptimal`. -/
theorem isEpigraphOptimal_def (H : Set (Scenario N n_w n_d)) (θ : AugmentedParam N n_q n_r)
    (trajFam : H → SystemTraj N n_x n_u) :
    P.IsEpigraphOptimal H θ trajFam =
      (P.IsEpigraphFeasible H θ trajFam ∧
        ∀ (θ' : AugmentedParam N n_q n_r) (trajFam' : H → SystemTraj N n_x n_u),
          P.IsEpigraphFeasible H θ' trajFam' → θ.γ ≤ θ'.γ) := by
  unfold IsEpigraphOptimal; rfl

end FormulationDefs

section FormulationLemmas
variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

/-- Characterization of `IsLiftedFeasible` in terms of set-builder membership `trajectorySet`. -/
theorem isLiftedFeasible_iff_mem_trajectorySet {H : Set (Scenario N n_w n_d)}
    {qr : PolicyParam N n_q n_r} {trajFam : H → SystemTraj N n_x n_u} :
    P.IsLiftedFeasible H qr trajFam ↔ (∀ i : H, trajFam i ∈ P.trajectorySet qr i.1) ∧
      (∀ i : H, P.AllStageConstraintsNonpos (trajFam i) i.1) := by
  rw [isLiftedFeasible_def]; simp

/-- Along rolled-out trajectories `trajFam i = P.rollout qr i.1`, `liftedObjectiveOn` coincides
with `worstCaseCostOn`. -/
theorem liftedObjectiveOn_eq_worstCaseCostOn {H : Set (Scenario N n_w n_d)}
    {qr : PolicyParam N n_q n_r} {trajFam : H → SystemTraj N n_x n_u}
    (htraj : ∀ i : H, trajFam i = P.rollout qr i.1) :
    P.liftedObjectiveOn H trajFam = P.worstCaseCostOn H qr := by
  have hrng : (Set.range fun i : H ↦ P.horizonCost (trajFam i) i.1) =
      (fun sc ↦ P.horizonCost (P.rollout qr sc) sc) '' H := by
    ext v; exact ⟨by rintro ⟨⟨sc, hsc⟩, rfl⟩; exact ⟨sc, hsc,
        congrArg (fun z ↦ P.horizonCost z sc) (htraj ⟨sc, hsc⟩).symm⟩,
      by rintro ⟨sc, hsc, rfl⟩; exact ⟨⟨sc, hsc⟩,
        congrArg (fun z ↦ P.horizonCost z sc) (htraj ⟨sc, hsc⟩)⟩⟩
  rw [liftedObjectiveOn_def, worstCaseCostOn_def, hrng]

/-- Characterization of `IsLiftedOptimal` directly via `worstCaseCostOn`. -/
theorem isLiftedOptimal_iff_worstCaseCostOn {H : Set (Scenario N n_w n_d)}
    {qr : PolicyParam N n_q n_r} {trajFam : H → SystemTraj N n_x n_u} :
    P.IsLiftedOptimal H qr trajFam ↔ P.IsLiftedFeasible H qr trajFam ∧
      ∀ qr' : PolicyParam N n_q n_r,
        (∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout qr' sc) sc) →
          P.worstCaseCostOn H qr ≤ P.worstCaseCostOn H qr' := by
  rw [isLiftedOptimal_def]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, fun qr' hcstr ↦ ?_⟩,
    fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, fun qr' trajFam' hfeas' ↦ ?_⟩⟩
  · have hfeas' : P.IsLiftedFeasible H qr' (fun i ↦ P.rollout qr' i.1) :=
      (isLiftedFeasible_def P H qr' _).mpr ⟨fun _ ↦ rfl, fun i ↦ hcstr i.1 i.2⟩
    have hf1 := (isLiftedFeasible_def P H qr trajFam).mp hfeas
    have hf2 := (isLiftedFeasible_def P H qr' _).mp hfeas'
    simpa [P.liftedObjectiveOn_eq_worstCaseCostOn hf1.1,
      P.liftedObjectiveOn_eq_worstCaseCostOn hf2.1] using hmin qr' _ hfeas'
  · have hf1 := (isLiftedFeasible_def P H qr trajFam).mp hfeas
    have hf2 := (isLiftedFeasible_def P H qr' trajFam').mp hfeas'
    rw [P.liftedObjectiveOn_eq_worstCaseCostOn hf1.1,
      P.liftedObjectiveOn_eq_worstCaseCostOn hf2.1]
    exact hmin qr' fun sc hsc ↦ hf2.1 ⟨sc, hsc⟩ ▸ hf2.2 ⟨sc, hsc⟩

end FormulationLemmas

/-! ### 2. Aggregated Constraint Function and Continuity -/

section AggConstraint
variable (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)

/-- Aggregated scalar constraint $G(\mathbf{x}, \mathbf{u}, \mathbf{w}, d, \gamma)$ folding `max`
over all stage constraint components $g_k(x_k, u_k, w_k, d)_h$ starting from
$J_N(\mathbf{x}, \mathbf{u}, \mathbf{w}, d) - \gamma$. -/
def aggConstraint (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) (γ : ℝ) : ℝ :=
  Finset.univ.fold max (P.horizonCost z sc - γ) fun kh : Fin N × Fin n_g ↦
    P.stageConstraint kh.1 (z.x kh.1.castSucc) (z.u kh.1) (sc.w kh.1) sc.d kh.2

/-- Definitional unfolding of `RobustControlProblem.aggConstraint`. -/
theorem aggConstraint_def (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) (γ : ℝ) :
    P.aggConstraint z sc γ = Finset.univ.fold max (P.horizonCost z sc - γ)
      fun kh : Fin N × Fin n_g ↦
        P.stageConstraint kh.1 (z.x kh.1.castSucc) (z.u kh.1) (sc.w kh.1) sc.d kh.2 := by
  unfold aggConstraint; rfl

/-- Upper-bound characterization of `aggConstraint` for all $N, n_g \in \mathbb{N}$. -/
theorem aggConstraint_le_iff (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) (γ c : ℝ) :
    P.aggConstraint z sc γ ≤ c ↔ P.horizonCost z sc - γ ≤ c ∧ ∀ (k : Fin N) (h : Fin n_g),
      P.stageConstraint k (z.x k.castSucc) (z.u k) (sc.w k) sc.d h ≤ c := by
  rw [aggConstraint_def, Finset.fold_max_le]
  refine and_congr_right fun _ ↦ ⟨fun hall k h ↦ hall (k, h) (Finset.mem_univ _), ?_⟩
  rintro hall ⟨k, h⟩ _; exact hall k h

/-- Unconditional nonpositivity equivalence for `aggConstraint` across all $N, n_g \in
\mathbb{N}$. -/
@[simp, grind =] theorem aggConstraint_nonpos_iff (z : SystemTraj N n_x n_u)
    (sc : Scenario N n_w n_d) (γ : ℝ) :
    P.aggConstraint z sc γ ≤ 0 ↔
      P.horizonCost z sc ≤ γ ∧ P.AllStageConstraintsNonpos z sc := by
  rw [P.aggConstraint_le_iff, sub_nonpos, allStageConstraintsNonpos_iff]

/-- The epigraph cost residual $J_N(\mathbf{z}, \mathbf{w}, d) - \gamma$ is bounded above by
`aggConstraint`. -/
theorem horizonCost_sub_le_aggConstraint (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d)
    (γ : ℝ) :
    P.horizonCost z sc - γ ≤ P.aggConstraint z sc γ :=
  ((P.aggConstraint_le_iff z sc γ (P.aggConstraint z sc γ)).1 le_rfl).1

/-- Each scalar stage constraint component $g_k(x_k, u_k, w_k, d)_h$ is bounded above by
`aggConstraint`. -/
theorem stageConstraint_le_aggConstraint (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d)
    (γ : ℝ) (k : Fin N) (h : Fin n_g) :
    P.stageConstraint k (z.x k.castSucc) (z.u k) (sc.w k) sc.d h ≤ P.aggConstraint z sc γ :=
  ((P.aggConstraint_le_iff z sc γ (P.aggConstraint z sc γ)).1 le_rfl).2 k h

/-- When `Fin N × Fin n_g` is nonempty ($N > 0$ and $n_g > 0$), `aggConstraint` equals
$\max\{\max_{k, h} g_k(x_k, u_k, w_k, d)_h,\, J_N(\mathbf{z}, \mathbf{w}, d) - \gamma\}$. -/
theorem aggConstraint_eq_max_sup' (hne : (Finset.univ : Finset (Fin N × Fin n_g)).Nonempty)
    (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) (γ : ℝ) :
    P.aggConstraint z sc γ = max (Finset.univ.sup' hne fun kh : Fin N × Fin n_g ↦
        P.stageConstraint kh.1 (z.x kh.1.castSucc) (z.u kh.1) (sc.w kh.1) sc.d kh.2)
      (P.horizonCost z sc - γ) := by
  apply le_antisymm
  · rw [P.aggConstraint_le_iff]; refine ⟨le_max_right _ _, fun k h ↦ ?_⟩
    exact (Finset.le_sup' (f := fun kh : Fin N × Fin n_g ↦
      P.stageConstraint kh.1 (z.x kh.1.castSucc) (z.u kh.1) (sc.w kh.1) sc.d kh.2)
      (Finset.mem_univ (k, h))).trans (le_max_left _ _)
  · exact max_le
      (Finset.sup'_le hne _ fun kh _ ↦ P.stageConstraint_le_aggConstraint z sc γ kh.1 kh.2)
      (P.horizonCost_sub_le_aggConstraint z sc γ)

/-- When `Fin N × Fin n_g` is empty ($N = 0$ or $n_g = 0$), `aggConstraint` reduces to
$J_N(\mathbf{z}, \mathbf{w}, d) - \gamma$. -/
theorem aggConstraint_eq_sub_of_isEmpty [IsEmpty (Fin N × Fin n_g)]
    (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d) (γ : ℝ) :
    P.aggConstraint z sc γ = P.horizonCost z sc - γ := by
  simp [aggConstraint_def]

end AggConstraint

private lemma continuous_finset_fold_max {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {b : X → ℝ} {f : ι → X → ℝ} (hb : Continuous b)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.fold max (b x) (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    have heq : (fun x ↦ (insert a s).fold max (b x) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (s.fold max (b x) (fun i ↦ f i x)) :=
      funext fun _ ↦ Finset.fold_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under `P.IsC1Problem`, `(z, sc, γ) ↦ P.aggConstraint z sc γ` is jointly continuous. -/
theorem IsC1Problem.continuous_aggConstraint
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem) :
    Continuous (fun p : SystemTraj N n_x n_u × Scenario N n_w n_d × ℝ ↦
      P.aggConstraint p.1 p.2.1 p.2.2) := by
  let toPair : SystemTraj N n_x n_u × Scenario N n_w n_d × ℝ →
      WithLp 2 (SystemTraj N n_x n_u × Scenario N n_w n_d) :=
    fun p ↦ WithLp.toLp 2 (p.1, p.2.1)
  have htoPair : Continuous toPair := (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hJ := (hC1.contDiff_horizonCost.continuous.comp htoPair).sub
    (continuous_snd.comp continuous_snd)
  refine continuous_finset_fold_max Finset.univ hJ fun kh _ ↦ ?_
  exact ((contDiff_piLp_apply 2 (i := kh.2)).comp
    (hC1.contDiff_stageConstraint_comp kh.1
      ((contDiff_piLp_apply 2 (i := kh.1.castSucc)).comp
        (SystemTraj.contDiff_x.comp contDiff_withLp_fst))
      ((contDiff_piLp_apply 2 (i := kh.1)).comp
        (SystemTraj.contDiff_u.comp contDiff_withLp_fst))
      ((contDiff_piLp_apply 2 (i := kh.1)).comp
        (Scenario.contDiff_w.comp contDiff_withLp_snd))
      (Scenario.contDiff_d.comp contDiff_withLp_snd))).continuous.comp htoPair

/-- Under `P.IsC1Problem`, `(θ, sc) ↦ P.aggConstraint (P.rollout θ.qr sc) sc θ.γ` is continuous.
-/
theorem IsC1Problem.continuous_evalAggConstraint
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem) :
    Continuous (fun p : AugmentedParam N n_q n_r × Scenario N n_w n_d ↦
      P.aggConstraint (P.rollout p.1.qr p.2) p.2 p.1.γ) := by
  have hqr : Continuous (fun p : AugmentedParam N n_q n_r × Scenario N n_w n_d ↦ p.1.qr) :=
    (AugmentedParam.contDiff_qr (n := 1)).continuous.comp continuous_fst
  have hγ : Continuous (fun p : AugmentedParam N n_q n_r × Scenario N n_w n_d ↦ p.1.γ) :=
    (AugmentedParam.contDiff_γ (n := 1)).continuous.comp continuous_fst
  exact hC1.continuous_aggConstraint.comp
    ((hC1.continuous_rollout.comp (hqr.prodMk continuous_snd)).prodMk (continuous_snd.prodMk hγ))

/-! ### 3. Semi-Infinite Program Bridge and Main Optimality Equivalences -/

section SIPDefs
variable (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)

/-- Canonical semi-infinite program associated with $\mathcal{P}_N(\mathbb{H})$ on `Set.univ`
and index set $H$. -/
def toSemiInfiniteProgram (H : Set (Scenario N n_w n_d)) :
    Optimization.SemiInfiniteProgram (AugmentedParam N n_q n_r) (Scenario N n_w n_d) :=
  { baseSet := Set.univ, indexSet := H, obj := AugmentedParam.γ,
    constraint := fun θ sc ↦ P.aggConstraint (P.rollout θ.qr sc) sc θ.γ }

/-- Definitional unfolding of `RobustControlProblem.toSemiInfiniteProgram`. -/
theorem toSemiInfiniteProgram_def (H : Set (Scenario N n_w n_d)) :
    P.toSemiInfiniteProgram H =
      { baseSet := Set.univ, indexSet := H, obj := AugmentedParam.γ,
        constraint := fun θ sc ↦ P.aggConstraint (P.rollout θ.qr sc) sc θ.γ } := by
  unfold toSemiInfiniteProgram; rfl

@[simp, grind =] theorem toSemiInfiniteProgram_baseSet (H : Set (Scenario N n_w n_d)) :
    (P.toSemiInfiniteProgram H).baseSet = Set.univ := by
  unfold toSemiInfiniteProgram; rfl

@[simp, grind =] theorem toSemiInfiniteProgram_indexSet (H : Set (Scenario N n_w n_d)) :
    (P.toSemiInfiniteProgram H).indexSet = H := by
  unfold toSemiInfiniteProgram; rfl

@[simp, grind =] theorem toSemiInfiniteProgram_obj (H : Set (Scenario N n_w n_d)) :
    (P.toSemiInfiniteProgram H).obj = AugmentedParam.γ := by
  unfold toSemiInfiniteProgram; rfl

@[simp, grind =] theorem toSemiInfiniteProgram_constraint (H : Set (Scenario N n_w n_d))
    (θ : AugmentedParam N n_q n_r) (sc : Scenario N n_w n_d) :
    (P.toSemiInfiniteProgram H).constraint θ sc =
      P.aggConstraint (P.rollout θ.qr sc) sc θ.γ := by
  unfold toSemiInfiniteProgram; rfl

/-- Domain-restricted semi-infinite program restricting decision parameters $\theta$ to $F$. -/
def toCompactSIP (F : Set (AugmentedParam N n_q n_r)) (H : Set (Scenario N n_w n_d)) :
    Optimization.SemiInfiniteProgram (AugmentedParam N n_q n_r) (Scenario N n_w n_d) :=
  { baseSet := F, indexSet := H, obj := AugmentedParam.γ,
    constraint := fun θ sc ↦ P.aggConstraint (P.rollout θ.qr sc) sc θ.γ }

/-- Definitional unfolding of `RobustControlProblem.toCompactSIP`. -/
theorem toCompactSIP_def (F : Set (AugmentedParam N n_q n_r)) (H : Set (Scenario N n_w n_d)) :
    P.toCompactSIP F H =
      { baseSet := F, indexSet := H, obj := AugmentedParam.γ,
        constraint := fun θ sc ↦ P.aggConstraint (P.rollout θ.qr sc) sc θ.γ } := by
  unfold toCompactSIP; rfl

@[simp, grind =] theorem toCompactSIP_baseSet (F : Set (AugmentedParam N n_q n_r))
    (H : Set (Scenario N n_w n_d)) :
    (P.toCompactSIP F H).baseSet = F := by
  unfold toCompactSIP; rfl

@[simp, grind =] theorem toCompactSIP_indexSet (F : Set (AugmentedParam N n_q n_r))
    (H : Set (Scenario N n_w n_d)) :
    (P.toCompactSIP F H).indexSet = H := by
  unfold toCompactSIP; rfl

@[simp, grind =] theorem toCompactSIP_obj (F : Set (AugmentedParam N n_q n_r))
    (H : Set (Scenario N n_w n_d)) :
    (P.toCompactSIP F H).obj = AugmentedParam.γ := by
  unfold toCompactSIP; rfl

@[simp, grind =] theorem toCompactSIP_constraint (F : Set (AugmentedParam N n_q n_r))
    (H : Set (Scenario N n_w n_d)) (θ : AugmentedParam N n_q n_r) (sc : Scenario N n_w n_d) :
    (P.toCompactSIP F H).constraint θ sc = P.aggConstraint (P.rollout θ.qr sc) sc θ.γ := by
  unfold toCompactSIP; rfl

/-- `toSemiInfiniteProgram H` coincides with `toCompactSIP Set.univ H`. -/
theorem toSemiInfiniteProgram_eq_toCompactSIP_univ (H : Set (Scenario N n_w n_d)) :
    P.toSemiInfiniteProgram H = P.toCompactSIP Set.univ H := by
  unfold toSemiInfiniteProgram toCompactSIP; rfl

end SIPDefs

section MainEquivalence
variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

/-- Pointwise characterization of feasibility in `P.toSemiInfiniteProgram H`. -/
theorem isFeasible_toSemiInfiniteProgram_iff {H : Set (Scenario N n_w n_d)}
    {θ : AugmentedParam N n_q n_r} :
    (P.toSemiInfiniteProgram H).IsFeasible θ ↔
      ∀ sc ∈ H, P.horizonCost (P.rollout θ.qr sc) sc ≤ θ.γ ∧
        P.AllStageConstraintsNonpos (P.rollout θ.qr sc) sc := by
  rw [Optimization.SemiInfiniteProgram.isFeasible_iff,
    Optimization.SemiInfiniteProgram.mem_feasibleSet_iff]; simp

/-- Equivalence between epigraph feasibility (`IsEpigraphFeasible`) and feasibility in
`P.toSemiInfiniteProgram H` together with trajectory rollout matching. -/
theorem epigraph_feasible_iff_sip_feasible {H : Set (Scenario N n_w n_d)}
    {θ : AugmentedParam N n_q n_r} {trajFam : H → SystemTraj N n_x n_u} :
    P.IsEpigraphFeasible H θ trajFam ↔ (∀ i : H, trajFam i = P.rollout θ.qr i.1) ∧
      (P.toSemiInfiniteProgram H).IsFeasible θ := by
  rw [isEpigraphFeasible_def, isFeasible_toSemiInfiniteProgram_iff]
  refine ⟨fun ⟨htraj, hcstr, hcost⟩ ↦ ⟨htraj, fun sc hsc ↦ ?_⟩, fun ⟨htraj, hfeas⟩ ↦
    ⟨htraj, fun i ↦ htraj i ▸ (hfeas i.1 i.2).2, fun i ↦ htraj i ▸ (hfeas i.1 i.2).1⟩⟩
  have h1 := hcost ⟨sc, hsc⟩; have h2 := hcstr ⟨sc, hsc⟩
  rw [htraj ⟨sc, hsc⟩] at h1 h2; exact ⟨h1, h2⟩

/-- Equivalence between lifted feasibility (`IsLiftedFeasible`) and semi-infinite feasibility at
$\gamma = P.\mathrm{worstCaseCostOn}\ H\ qr$ when rolled-out horizon costs are bounded above on
$H$. -/
theorem lifted_feasible_iff_sip_feasible {H : Set (Scenario N n_w n_d)}
    {qr : PolicyParam N n_q n_r} {trajFam : H → SystemTraj N n_x n_u}
    (hbdd : BddAbove ((fun sc ↦ P.horizonCost (P.rollout qr sc) sc) '' H)) :
    P.IsLiftedFeasible H qr trajFam ↔ (∀ i : H, trajFam i = P.rollout qr i.1) ∧
      (P.toSemiInfiniteProgram H).IsFeasible
        (AugmentedParam.mk' qr (P.worstCaseCostOn H qr)) := by
  rw [isLiftedFeasible_def, isFeasible_toSemiInfiniteProgram_iff]
  simp only [AugmentedParam.qr_mk', AugmentedParam.γ_mk']
  refine ⟨fun ⟨htraj, hcstr⟩ ↦ ⟨htraj, fun sc hsc ↦ ⟨?_, htraj ⟨sc, hsc⟩ ▸ hcstr ⟨sc, hsc⟩⟩⟩,
    fun ⟨htraj, hfeas⟩ ↦ ⟨htraj, fun i ↦ htraj i ▸ (hfeas i.1 i.2).2⟩⟩
  exact le_csSup hbdd (mem_image_of_mem (fun s ↦ P.horizonCost (P.rollout qr s) s) hsc)

/-- Unconditional optimality equivalence between `IsEpigraphOptimal` and
`P.toSemiInfiniteProgram H` for arbitrary (possibly uncountable) scenario sets $H$. -/
theorem thm_mainResult_epigraph_optimal_iff {H : Set (Scenario N n_w n_d)}
    {θ : AugmentedParam N n_q n_r} {trajFam : H → SystemTraj N n_x n_u} :
    P.IsEpigraphOptimal H θ trajFam ↔ (∀ i : H, trajFam i = P.rollout θ.qr i.1) ∧
      (P.toSemiInfiniteProgram H).IsOptimal θ := by
  rw [isEpigraphOptimal_def, epigraph_feasible_iff_sip_feasible,
    Optimization.SemiInfiniteProgram.isOptimal_iff,
    ← Optimization.SemiInfiniteProgram.isFeasible_iff]
  refine ⟨fun ⟨⟨htraj, hfeas⟩, hmin⟩ ↦ ⟨htraj, hfeas, isMinOn_iff.2 fun θ' hfeas' ↦
      hmin θ' _ (epigraph_feasible_iff_sip_feasible.2
        ⟨fun _ ↦ rfl, Optimization.SemiInfiniteProgram.isFeasible_iff.2 hfeas'⟩)⟩,
    fun ⟨htraj, hfeas, hmin⟩ ↦ ⟨⟨htraj, hfeas⟩, fun θ' _ hepi' ↦
      isMinOn_iff.1 hmin θ'
        (Optimization.SemiInfiniteProgram.isFeasible_iff.1
          (epigraph_feasible_iff_sip_feasible.1 hepi').2)⟩⟩

/-- Full optimality characterization of `P.toSemiInfiniteProgram H` over nonempty $H$ when
rolled-out horizon costs are bounded above on $H$ for stage-feasible policy parameters. -/
theorem thm_mainResult_sip_optimal_iff {H : Set (Scenario N n_w n_d)}
    {θ : AugmentedParam N n_q n_r} (hH : H.Nonempty)
    (hbdd : ∀ qr : PolicyParam N n_q n_r,
      (∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout qr sc) sc) →
        BddAbove ((fun sc ↦ P.horizonCost (P.rollout qr sc) sc) '' H)) :
    (P.toSemiInfiniteProgram H).IsOptimal θ ↔
      P.IsLiftedOptimal H θ.qr (fun i : H ↦ P.rollout θ.qr i.1) ∧
        θ.γ = P.worstCaseCostOn H θ.qr := by
  have mk_feas : ∀ qr : PolicyParam N n_q n_r,
      (∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout qr sc) sc) →
        (P.toSemiInfiniteProgram H).IsFeasible
          (AugmentedParam.mk' qr (P.worstCaseCostOn H qr)) :=
    fun qr hc ↦ ((P.lifted_feasible_iff_sip_feasible (trajFam := fun i ↦ P.rollout qr i.1)
      (hbdd qr hc)).1 ((isLiftedFeasible_def P H qr _).mpr ⟨fun _ ↦ rfl, fun i ↦ hc i.1 i.2⟩)).2
  rw [Optimization.SemiInfiniteProgram.isOptimal_iff,
    ← Optimization.SemiInfiniteProgram.isFeasible_iff, isLiftedOptimal_iff_worstCaseCostOn,
    isLiftedFeasible_def]
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hpt := isFeasible_toSemiInfiniteProgram_iff.1 hfeas
    have hcstr : ∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout θ.qr sc) sc :=
      fun sc hsc ↦ (hpt sc hsc).2
    have hsSup_le : P.worstCaseCostOn H θ.qr ≤ θ.γ :=
      csSup_le (hH.image _) (forall_mem_image.2 fun sc hsc ↦ (hpt sc hsc).1)
    have htf := Optimization.SemiInfiniteProgram.isFeasible_iff.1 (mk_feas θ.qr hcstr)
    have hγ_eq : θ.γ = P.worstCaseCostOn H θ.qr :=
      le_antisymm (isMinOn_iff.1 hmin _ htf) hsSup_le
    refine ⟨⟨⟨fun _ ↦ rfl, fun i ↦ hcstr i.1 i.2⟩, fun qr' hcstr' ↦ ?_⟩, hγ_eq⟩
    exact hγ_eq ▸ isMinOn_iff.1 hmin _
      (Optimization.SemiInfiniteProgram.isFeasible_iff.1 (mk_feas qr' hcstr'))
  · rintro ⟨⟨⟨_, hcstr_i⟩, hmin_lift⟩, hγ_eq⟩
    have hfeas_tight := mk_feas θ.qr (fun sc hsc ↦ hcstr_i ⟨sc, hsc⟩)
    rw [← hγ_eq, AugmentedParam.mk'_qr_γ] at hfeas_tight
    refine ⟨hfeas_tight, isMinOn_iff.2 fun θ' hfeas' ↦ ?_⟩
    have hpt' := isFeasible_toSemiInfiniteProgram_iff.1
      (Optimization.SemiInfiniteProgram.isFeasible_iff.2 hfeas')
    have hle1 := hmin_lift θ'.qr fun sc hsc ↦ (hpt' sc hsc).2
    have hle2 : P.worstCaseCostOn H θ'.qr ≤ θ'.γ :=
      csSup_le (hH.image _) (forall_mem_image.2 fun sc hsc ↦ (hpt' sc hsc).1)
    change θ.γ ≤ θ'.γ; exact hγ_eq ▸ hle1.trans hle2

/-- Equivalence chain connecting `IsLiftedOptimal`, `IsEpigraphOptimal`, and
`(P.toSemiInfiniteProgram H).IsOptimal` at
$\theta = ((\mathbf{q}, r), P.\mathrm{worstCaseCostOn}\ H\ (\mathbf{q}, r))$. -/
theorem thm_mainResult_optimal_iff {H : Set (Scenario N n_w n_d)}
    {qr : PolicyParam N n_q n_r} {trajFam : H → SystemTraj N n_x n_u} (hH : H.Nonempty)
    (hbdd : ∀ qr' : PolicyParam N n_q n_r,
      (∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout qr' sc) sc) →
        BddAbove ((fun sc ↦ P.horizonCost (P.rollout qr' sc) sc) '' H)) :
    (P.IsLiftedOptimal H qr trajFam ↔
      P.IsEpigraphOptimal H (AugmentedParam.mk' qr (P.worstCaseCostOn H qr)) trajFam) ∧
    (P.IsEpigraphOptimal H (AugmentedParam.mk' qr (P.worstCaseCostOn H qr)) trajFam ↔
      (∀ i : H, trajFam i = P.rollout qr i.1) ∧
        (P.toSemiInfiniteProgram H).IsOptimal
          (AugmentedParam.mk' qr (P.worstCaseCostOn H qr))) := by
  have hepi_sip := P.thm_mainResult_epigraph_optimal_iff
    (H := H) (θ := AugmentedParam.mk' qr (P.worstCaseCostOn H qr)) (trajFam := trajFam)
  simp only [AugmentedParam.qr_mk'] at hepi_sip
  refine ⟨?_, hepi_sip⟩
  rw [hepi_sip, P.thm_mainResult_sip_optimal_iff hH hbdd]
  simp only [AugmentedParam.qr_mk', AugmentedParam.γ_mk', and_true]
  rw [isLiftedOptimal_iff_worstCaseCostOn, isLiftedOptimal_iff_worstCaseCostOn,
    isLiftedFeasible_def, isLiftedFeasible_def]
  exact ⟨fun ⟨⟨htraj, hcstr⟩, hmin⟩ ↦ ⟨htraj, ⟨fun _ ↦ rfl, fun i ↦ htraj i ▸ hcstr i⟩, hmin⟩,
    fun ⟨htraj, ⟨_, hcstr⟩, hmin⟩ ↦ ⟨⟨htraj, fun i ↦ (htraj i).symm ▸ hcstr i⟩, hmin⟩⟩

/-- Compact-scenario specialization of the lifted-to-semi-infinite optimality equivalence under
`P.IsC1Problem` and nonempty compact $H$. -/
theorem thm_mainResult_optimal_iff_of_isCompact (hC1 : P.IsC1Problem)
    {H : Set (Scenario N n_w n_d)} (hH_ne : H.Nonempty) (hH_comp : IsCompact H)
    {qr : PolicyParam N n_q n_r} {trajFam : H → SystemTraj N n_x n_u} :
    P.IsLiftedOptimal H qr trajFam ↔
      (∀ i : H, trajFam i = P.rollout qr i.1) ∧
        (P.toSemiInfiniteProgram H).IsOptimal
          (AugmentedParam.mk' qr (P.worstCaseCostOn H qr)) := by
  have hbdd : ∀ qr' : PolicyParam N n_q n_r,
      (∀ sc ∈ H, P.AllStageConstraintsNonpos (P.rollout qr' sc) sc) →
        BddAbove ((fun sc ↦ P.horizonCost (P.rollout qr' sc) sc) '' H) := fun qr' _ ↦ by
    have hcont : Continuous (fun sc : Scenario N n_w n_d ↦
        P.horizonCost (P.rollout qr' sc) sc) :=
      hC1.contDiff_evalHorizonCost.continuous.comp
        ((WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.comp
          (continuous_const.prodMk continuous_id))
    exact (hH_comp.image hcont).bddAbove
  have h := P.thm_mainResult_optimal_iff (qr := qr) (trajFam := trajFam) hH_ne hbdd
  exact h.1.trans h.2

end MainEquivalence

/-! ### 4. Supremum Constraint Violation, Max-Reformulated Program, and Robust Solutions -/

section RobustDefs
variable (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)

/-- Supremum constraint violation $G_{\max}(\mathbf{q}, r, \gamma, \mathbb{H})$ over $H$. -/
noncomputable def gMax (θ : AugmentedParam N n_q n_r) (H : Set (Scenario N n_w n_d)) : ℝ :=
  (P.toSemiInfiniteProgram H).maxViolation θ

/-- Definitional unfolding of `RobustControlProblem.gMax`. -/
theorem gMax_def (θ : AugmentedParam N n_q n_r) (H : Set (Scenario N n_w n_d)) :
    P.gMax θ H = (P.toSemiInfiniteProgram H).maxViolation θ := by
  unfold gMax; rfl

/-- Explicit `sSup` expression for `gMax`. -/
theorem gMax_eq_sSup (θ : AugmentedParam N n_q n_r) (H : Set (Scenario N n_w n_d)) :
    P.gMax θ H = sSup ((fun sc ↦ P.aggConstraint (P.rollout θ.qr sc) sc θ.γ) '' H) := by
  rw [gMax_def, Optimization.SemiInfiniteProgram.maxViolation_eq_sSup,
    toSemiInfiniteProgram_indexSet]
  simp only [toSemiInfiniteProgram_constraint]

@[simp] theorem maxViolation_toCompactSIP (F : Set (AugmentedParam N n_q n_r))
    (H : Set (Scenario N n_w n_d)) (θ : AugmentedParam N n_q n_r) :
    (P.toCompactSIP F H).maxViolation θ = P.gMax θ H := by
  rw [gMax_eq_sSup, Optimization.SemiInfiniteProgram.maxViolation_eq_sSup,
    toCompactSIP_indexSet]
  simp only [toCompactSIP_constraint]

@[simp] theorem maxViolationOn_toSemiInfiniteProgram (H S : Set (Scenario N n_w n_d))
    (θ : AugmentedParam N n_q n_r) :
    (P.toSemiInfiniteProgram H).maxViolationOn S θ = P.gMax θ S := by
  rw [gMax_eq_sSup, Optimization.SemiInfiniteProgram.maxViolationOn_def]
  simp only [toSemiInfiniteProgram_constraint]

/-- Feasibility for the max-reformulated robust optimal control problem:
$G_{\max}(\mathbf{q}, r, \gamma, \mathbb{H}) \le 0$. -/
def IsMaxReformFeasible (H : Set (Scenario N n_w n_d))
    (θ : AugmentedParam N n_q n_r) : Prop :=
  P.gMax θ H ≤ 0

/-- Definitional unfolding of `RobustControlProblem.IsMaxReformFeasible`. -/
theorem isMaxReformFeasible_def (H : Set (Scenario N n_w n_d))
    (θ : AugmentedParam N n_q n_r) :
    P.IsMaxReformFeasible H θ = (P.gMax θ H ≤ 0) := by
  unfold IsMaxReformFeasible; rfl

@[simp, grind =] theorem isMaxReformFeasible_iff {H : Set (Scenario N n_w n_d)}
    {θ : AugmentedParam N n_q n_r} :
    P.IsMaxReformFeasible H θ ↔ P.gMax θ H ≤ 0 := by
  rw [isMaxReformFeasible_def]

/-- Global optimality for the max-reformulated robust optimal control problem minimizing $\gamma$
subject to $G_{\max}(\mathbf{q}, r, \gamma, \mathbb{H}) \le 0$. -/
def IsMaxReformOptimal (H : Set (Scenario N n_w n_d))
    (θ : AugmentedParam N n_q n_r) : Prop :=
  P.IsMaxReformFeasible H θ ∧
    ∀ θ' : AugmentedParam N n_q n_r, P.IsMaxReformFeasible H θ' → θ.γ ≤ θ'.γ

/-- Definitional unfolding of `RobustControlProblem.IsMaxReformOptimal`. -/
theorem isMaxReformOptimal_def (H : Set (Scenario N n_w n_d))
    (θ : AugmentedParam N n_q n_r) :
    P.IsMaxReformOptimal H θ =
      (P.IsMaxReformFeasible H θ ∧
        ∀ θ' : AugmentedParam N n_q n_r, P.IsMaxReformFeasible H θ' → θ.γ ≤ θ'.γ) := by
  unfold IsMaxReformOptimal; rfl

/-- Worst-case scenario predicate over $\mathbb{W}^N \times \mathbb{D}$. -/
def IsWorstCaseScenario (θ : AugmentedParam N n_q n_r) (sc : Scenario N n_w n_d) : Prop :=
  (P.toSemiInfiniteProgram P.uncertaintySet).IsWorstCaseIndex θ sc

/-- Definitional unfolding of `RobustControlProblem.IsWorstCaseScenario`. -/
theorem isWorstCaseScenario_def (θ : AugmentedParam N n_q n_r) (sc : Scenario N n_w n_d) :
    P.IsWorstCaseScenario θ sc =
      (P.toSemiInfiniteProgram P.uncertaintySet).IsWorstCaseIndex θ sc := by
  unfold IsWorstCaseScenario; rfl

/-- Robust solution predicate over $\mathbb{W}^N \times \mathbb{D}$. -/
def IsRobustSolution (θ : AugmentedParam N n_q n_r) : Prop :=
  (P.toSemiInfiniteProgram P.uncertaintySet).IsFeasible θ

/-- Definitional unfolding of `RobustControlProblem.IsRobustSolution`. -/
theorem isRobustSolution_def (θ : AugmentedParam N n_q n_r) :
    P.IsRobustSolution θ = (P.toSemiInfiniteProgram P.uncertaintySet).IsFeasible θ := by
  unfold IsRobustSolution; rfl

/-- Finite-scenario robustness predicate for $s$ scenarios (`H.Finite ∧ H.ncard = s` and
feasible). -/
def IsRobustToScenarios (θ : AugmentedParam N n_q n_r) (H : Set (Scenario N n_w n_d)) (s : ℕ) :
    Prop :=
  H.Finite ∧ H.ncard = s ∧ (P.toSemiInfiniteProgram H).IsFeasible θ

/-- Definitional unfolding of `RobustControlProblem.IsRobustToScenarios`. -/
theorem isRobustToScenarios_def (θ : AugmentedParam N n_q n_r) (H : Set (Scenario N n_w n_d))
    (s : ℕ) :
    P.IsRobustToScenarios θ H s =
      (H.Finite ∧ H.ncard = s ∧ (P.toSemiInfiniteProgram H).IsFeasible θ) := by
  unfold IsRobustToScenarios; rfl

end RobustDefs

section MaxReformEquivalence
variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

/-- Equivalence between feasibility in the max-reformulated problem
($G_{\max}(\theta, \mathbb{H}) \le 0$) and feasibility in `P.toSemiInfiniteProgram H` when $H$
is nonempty and the aggregated constraint image is bounded above on $H$. -/
theorem maxReform_feasible_iff_sip_feasible {H : Set (Scenario N n_w n_d)}
    {θ : AugmentedParam N n_q n_r} (hH : H.Nonempty)
    (hbdd : BddAbove ((fun sc ↦ P.aggConstraint (P.rollout θ.qr sc) sc θ.γ) '' H)) :
    P.IsMaxReformFeasible H θ ↔ (P.toSemiInfiniteProgram H).IsFeasible θ := by
  rw [isMaxReformFeasible_def, gMax_def,
    (P.toSemiInfiniteProgram H).isFeasible_iff_maxViolation_nonpos hH hbdd]
  simp only [toSemiInfiniteProgram_baseSet, mem_univ, true_and]

/-- Optimality equivalence between the semi-infinite formulation and the max-reformulated
problem minimizing $\gamma$ subject to $G_{\max}(\theta, \mathbb{H}) \le 0$. -/
theorem thm_mainResult_previsedMax_optimal_iff {H : Set (Scenario N n_w n_d)}
    {θ : AugmentedParam N n_q n_r} (hH : H.Nonempty)
    (hbdd : ∀ θ' : AugmentedParam N n_q n_r,
      BddAbove ((fun sc ↦ P.aggConstraint (P.rollout θ'.qr sc) sc θ'.γ) '' H)) :
    (P.toSemiInfiniteProgram H).IsOptimal θ ↔ P.IsMaxReformOptimal H θ := by
  rw [Optimization.SemiInfiniteProgram.isOptimal_iff,
    ← Optimization.SemiInfiniteProgram.isFeasible_iff, isMaxReformOptimal_def,
    P.maxReform_feasible_iff_sip_feasible hH (hbdd θ)]
  refine and_congr_right fun _ ↦
    ⟨fun hmin θ' hfeas' ↦ ?_, fun hmin ↦ isMinOn_iff.2 fun θ' hfeas' ↦ ?_⟩
  · exact isMinOn_iff.1 hmin θ'
      (Optimization.SemiInfiniteProgram.isFeasible_iff.1
        ((P.maxReform_feasible_iff_sip_feasible hH (hbdd θ')).1 hfeas'))
  · exact hmin θ'
      ((P.maxReform_feasible_iff_sip_feasible hH (hbdd θ')).2
        (Optimization.SemiInfiniteProgram.isFeasible_iff.2 hfeas'))

/-- Compact-scenario optimality equivalence connecting the lifted robust control problem
directly to the max-reformulated problem under `P.IsC1Problem` and nonempty compact $H$. -/
theorem thm_mainResult_previsedMax_optimal_iff_of_isCompact (hC1 : P.IsC1Problem)
    {H : Set (Scenario N n_w n_d)} (hH_ne : H.Nonempty) (hH_comp : IsCompact H)
    {qr : PolicyParam N n_q n_r} {trajFam : H → SystemTraj N n_x n_u} :
    P.IsLiftedOptimal H qr trajFam ↔
      (∀ i : H, trajFam i = P.rollout qr i.1) ∧
        P.IsMaxReformOptimal H (AugmentedParam.mk' qr (P.worstCaseCostOn H qr)) := by
  have hbdd : ∀ θ' : AugmentedParam N n_q n_r,
      BddAbove ((fun sc ↦ P.aggConstraint (P.rollout θ'.qr sc) sc θ'.γ) '' H) := fun θ' ↦ by
    have hcont : Continuous (fun sc : Scenario N n_w n_d ↦
        (P.toSemiInfiniteProgram H).constraint θ' sc) :=
      hC1.continuous_evalAggConstraint.comp (continuous_const.prodMk continuous_id)
    exact (P.toSemiInfiniteProgram H).bddAbove_constraint_of_isCompact hH_comp hcont.continuousOn
  rw [P.thm_mainResult_optimal_iff_of_isCompact hC1 hH_ne hH_comp,
    P.thm_mainResult_previsedMax_optimal_iff hH_ne hbdd]

end MaxReformEquivalence

section RobustLemmas
variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}

@[simp, grind =] theorem isWorstCaseScenario_iff {θ : AugmentedParam N n_q n_r}
    {sc : Scenario N n_w n_d} :
    P.IsWorstCaseScenario θ sc ↔ sc ∈ P.uncertaintySet ∧
      IsMaxOn (fun sc' ↦ P.aggConstraint (P.rollout θ.qr sc') sc' θ.γ) P.uncertaintySet sc := by
  rw [isWorstCaseScenario_def, Optimization.SemiInfiniteProgram.isWorstCaseIndex_iff,
    toSemiInfiniteProgram_indexSet]
  have hcon : (P.toSemiInfiniteProgram P.uncertaintySet).constraint θ =
      fun sc' ↦ P.aggConstraint (P.rollout θ.qr sc') sc' θ.γ :=
    funext fun sc' ↦ P.toSemiInfiniteProgram_constraint _ θ sc'
  rw [hcon]

/-- At any worst-case scenario `sc` for $\theta$, `gMax θ P.uncertaintySet` equals
`P.aggConstraint (P.rollout θ.qr sc) sc θ.γ`. -/
theorem gMax_eq_of_isWorstCaseScenario {θ : AugmentedParam N n_q n_r} {sc : Scenario N n_w n_d}
    (hw : P.IsWorstCaseScenario θ sc) :
    P.gMax θ P.uncertaintySet = P.aggConstraint (P.rollout θ.qr sc) sc θ.γ := by
  rw [gMax_def, Optimization.SemiInfiniteProgram.maxViolation_eq_of_isWorstCaseIndex
    ((isWorstCaseScenario_def P θ sc).mp hw), toSemiInfiniteProgram_constraint]

/-- Under $C^1$ problem data and compact nonempty uncertainty sets, a worst-case scenario exists
for every augmented parameter $\theta$. -/
theorem IsC1Problem.exists_isWorstCaseScenario (hC1 : P.IsC1Problem)
    (hU : P.IsCompactUncertainty) (θ : AugmentedParam N n_q n_r) :
    ∃ sc, P.IsWorstCaseScenario θ sc := by
  have hcont : Continuous (fun sc : Scenario N n_w n_d ↦
      (P.toSemiInfiniteProgram P.uncertaintySet).constraint θ sc) :=
    hC1.continuous_evalAggConstraint.comp (continuous_const.prodMk continuous_id)
  simpa only [isWorstCaseScenario_def] using
    (P.toSemiInfiniteProgram P.uncertaintySet).exists_isWorstCaseIndex
      hU.nonempty_uncertaintySet hU.isCompact_uncertaintySet hcont.continuousOn

@[simp, grind =] theorem isRobustSolution_iff {θ : AugmentedParam N n_q n_r} :
    P.IsRobustSolution θ ↔
      ∀ sc ∈ P.uncertaintySet, P.aggConstraint (P.rollout θ.qr sc) sc θ.γ ≤ 0 := by
  rw [isRobustSolution_def, Optimization.SemiInfiniteProgram.isFeasible_iff,
    Optimization.SemiInfiniteProgram.mem_feasibleSet_iff]
  simp only [toSemiInfiniteProgram_baseSet, mem_univ, true_and, toSemiInfiniteProgram_indexSet,
    toSemiInfiniteProgram_constraint]

/-- Pointwise cost-and-constraint characterization of `IsRobustSolution`. -/
theorem isRobustSolution_iff_constraints {θ : AugmentedParam N n_q n_r} :
    P.IsRobustSolution θ ↔ ∀ sc ∈ P.uncertaintySet,
      P.horizonCost (P.rollout θ.qr sc) sc ≤ θ.γ ∧
        P.AllStageConstraintsNonpos (P.rollout θ.qr sc) sc := by
  rw [isRobustSolution_def]; exact P.isFeasible_toSemiInfiniteProgram_iff

/-- Under $C^1$ problem data and compact nonempty uncertainty sets, $\theta$ is a robust
solution if and only if $G_{\max}(\theta, \mathbb{W}^N \times \mathbb{D}) \le 0$. -/
theorem IsC1Problem.isRobustSolution_iff_gMax_nonpos (hC1 : P.IsC1Problem)
    (hU : P.IsCompactUncertainty) {θ : AugmentedParam N n_q n_r} :
    P.IsRobustSolution θ ↔ P.gMax θ P.uncertaintySet ≤ 0 := by
  have hcont : Continuous (fun sc : Scenario N n_w n_d ↦
      (P.toSemiInfiniteProgram P.uncertaintySet).constraint θ sc) :=
    hC1.continuous_evalAggConstraint.comp (continuous_const.prodMk continuous_id)
  have hbdd := (P.toSemiInfiniteProgram P.uncertaintySet).bddAbove_constraint_of_isCompact
    hU.isCompact_uncertaintySet hcont.continuousOn
  rw [isRobustSolution_def, gMax_def,
    (P.toSemiInfiniteProgram P.uncertaintySet).isFeasible_iff_maxViolation_nonpos
      hU.nonempty_uncertaintySet hbdd]
  simp only [toSemiInfiniteProgram_baseSet, mem_univ, true_and]

@[simp, grind =] theorem isRobustToScenarios_iff {θ : AugmentedParam N n_q n_r}
    {H : Set (Scenario N n_w n_d)} {s : ℕ} :
    P.IsRobustToScenarios θ H s ↔
      H.Finite ∧ H.ncard = s ∧ ∀ sc ∈ H, P.aggConstraint (P.rollout θ.qr sc) sc θ.γ ≤ 0 := by
  rw [isRobustToScenarios_def, Optimization.SemiInfiniteProgram.isFeasible_iff,
    Optimization.SemiInfiniteProgram.mem_feasibleSet_iff]
  simp only [toSemiInfiniteProgram_baseSet, mem_univ, true_and, toSemiInfiniteProgram_indexSet,
    toSemiInfiniteProgram_constraint]

/-- When $s > 0$, `IsRobustToScenarios θ H s` is equivalent to `H.Finite ∧ H.ncard = s` together
with $G_{\max}(\theta, H) \le 0$. -/
theorem isRobustToScenarios_iff_gMax_nonpos {θ : AugmentedParam N n_q n_r}
    {H : Set (Scenario N n_w n_d)} {s : ℕ} (hs : 0 < s) :
    P.IsRobustToScenarios θ H s ↔ H.Finite ∧ H.ncard = s ∧ P.gMax θ H ≤ 0 := by
  rw [isRobustToScenarios_def, gMax_def]
  refine and_congr_right fun hfin ↦ and_congr_right fun hcard ↦ ?_
  have hH_ne : H.Nonempty := Set.nonempty_of_ncard_ne_zero (hcard ▸ hs.ne')
  rw [(P.toSemiInfiniteProgram H).isFeasible_iff_maxViolation_nonpos hH_ne
    (hfin.image _).bddAbove]
  simp only [toSemiInfiniteProgram_baseSet, mem_univ, true_and]

end RobustLemmas

end RobustControlProblem

/-! ### 5. Concrete Two-Stage Non-Vacuity Benchmark (`N = 2`) -/

section Benchmark
private def vec1 (a : ℝ) : Vec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ a

/-- Concrete two-stage ($N = 2$) robust optimal control benchmark with additive stage disturbance
$w_k \in [-1, 1]$, constant uncertainty $d \in [-1, 1]$, affine feedback $u_k = q_k + r$,
quadratic terminal cost $x_2^2$, stage cost $u_k^2$, and state constraint $x_k - 3 \le 0$. -/
def twoStageBenchmark : RobustControlProblem 2 1 1 1 1 1 1 1 :=
  RobustControlProblem.ofMemorylessPolicy 0 (fun _ x u w d ↦ x + u + w + d)
    (fun _ _ q r ↦ q + r) (fun x _ _ ↦ (x 0) ^ 2) (fun _ _ u _ _ ↦ (u 0) ^ 2)
    (fun _ x _ _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 - 3)
    {w | w 0 ∈ Set.Icc (-1 : ℝ) 1} {d | d 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `twoStageBenchmark`. -/
theorem twoStageBenchmark_def : twoStageBenchmark =
    RobustControlProblem.ofMemorylessPolicy 0 (fun _ x u w d ↦ x + u + w + d)
      (fun _ _ q r ↦ q + r) (fun x _ _ ↦ (x 0) ^ 2) (fun _ _ u _ _ ↦ (u 0) ^ 2)
      (fun _ x _ _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 - 3)
      {w | w 0 ∈ Set.Icc (-1 : ℝ) 1} {d | d 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  unfold twoStageBenchmark; rfl

/-- `twoStageBenchmark` satisfies `IsC1Problem`. -/
theorem twoStageBenchmark_isC1Problem : twoStageBenchmark.IsC1Problem where
  contDiff_dynamics _ :=
    (((contDiff_withLp_fst.comp contDiff_withLp_fst).add
      (contDiff_withLp_snd.comp contDiff_withLp_fst)).add
      (contDiff_withLp_fst.comp contDiff_withLp_snd)).add
      (contDiff_withLp_snd.comp contDiff_withLp_snd)
  contDiff_policy k :=
    ((contDiff_piLp_apply 2 (i := Fin.last k.1)).comp
      (contDiff_withLp_fst.comp contDiff_withLp_snd)).add
      (contDiff_withLp_snd.comp contDiff_withLp_snd)
  contDiff_terminalCost := ((contDiff_piLp_apply 2 (i := 0)).comp contDiff_withLp_fst).pow 2
  contDiff_stageCost _ :=
    ((contDiff_piLp_apply 2 (i := 0)).comp (contDiff_withLp_snd.comp contDiff_withLp_fst)).pow 2
  contDiff_stageConstraint _ := contDiff_piLp' 2 fun _ ↦
    ((contDiff_piLp_apply 2 (i := 0)).comp
      (contDiff_withLp_fst.comp contDiff_withLp_fst)).sub contDiff_const

/-- `twoStageBenchmark` satisfies `IsCompactUncertainty`. -/
theorem twoStageBenchmark_isCompactUncertainty : twoStageBenchmark.IsCompactUncertainty := by
  have hcomp1 : IsCompact {v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
    have himg : (@WithLp.toLp 2 (Fin 1 → ℝ)) '' (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) =
        {v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
      ext v; exact ⟨by rintro ⟨f, hf, rfl⟩; exact hf 0 (mem_univ 0),
        fun hv ↦ ⟨v.ofLp, fun i _ ↦ by fin_cases i; exact hv, rfl⟩⟩
    rw [← himg]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous
  have hne1 : ({v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1}).Nonempty := ⟨vec1 0, by simp [vec1]⟩
  exact ⟨hne1, hcomp1, hne1, hcomp1⟩

/-- Concrete robust solution witness $\theta = (0, 0, 16)$ and worst-case scenario existence for
`twoStageBenchmark`. -/
theorem twoStageBenchmark_isRobustSolution_and_exists_worstCase :
    twoStageBenchmark.IsRobustSolution (AugmentedParam.mk' 0 16) ∧
      ∃ sc, twoStageBenchmark.IsWorstCaseScenario (AugmentedParam.mk' 0 16) sc := by
  refine ⟨?_, twoStageBenchmark_isC1Problem.exists_isWorstCaseScenario
    twoStageBenchmark_isCompactUncertainty (AugmentedParam.mk' 0 16)⟩
  rw [RobustControlProblem.isRobustSolution_iff_constraints]
  intro sc hsc
  rw [RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff] at hsc
  obtain ⟨hw, hd⟩ := hsc
  have hw0 : sc.w 0 0 ∈ Set.Icc (-1 : ℝ) 1 := hw 0
  have hw1 : sc.w 1 0 ∈ Set.Icc (-1 : ℝ) 1 := hw 1
  let z := twoStageBenchmark.rollout 0 sc
  have hx0 : z.x 0 = 0 := twoStageBenchmark.rollout_x_zero 0 sc
  have hu : ∀ k : Fin 2, z.u k = 0 := fun k ↦ PiLp.ext fun j ↦ by
    have h := congrArg (fun v : Vec 1 ↦ v j) (twoStageBenchmark.rollout_u_apply 0 sc k)
    change z.u k j = (0 : PolicyParam 2 1 1).q k j + (0 : PolicyParam 2 1 1).r j at h
    rw [h]; simp
  have hx1 : z.x 1 = sc.w 0 + sc.d := by
    have h := twoStageBenchmark.rollout_x_succ 0 sc 0
    change z.x 1 = z.x 0 + z.u 0 + sc.w 0 + sc.d at h
    rw [hx0, hu 0, zero_add, zero_add] at h; exact h
  have hx2 : z.x 2 = sc.w 0 + sc.d + sc.w 1 + sc.d := by
    have h := twoStageBenchmark.rollout_x_succ 0 sc 1
    change z.x 2 = z.x 1 + z.u 1 + sc.w 1 + sc.d at h
    rw [hx1, hu 1, add_zero] at h; exact h
  have hx1_val : z.x 1 0 = sc.w 0 0 + sc.d 0 := by rw [hx1]; rfl
  have hx2_val : z.x 2 0 = sc.w 0 0 + sc.d 0 + sc.w 1 0 + sc.d 0 := by rw [hx2]; rfl
  refine ⟨?_, RobustControlProblem.allStageConstraintsNonpos_iff.mpr fun k h ↦ ?_⟩
  · simp only [AugmentedParam.qr_mk', AugmentedParam.γ_mk', RobustControlProblem.horizonCost_def]
    change (z.x (Fin.last 2) 0) ^ 2 + ∑ k : Fin 2, (z.u k 0) ^ 2 ≤ 16
    rw [Fin.sum_univ_two, show Fin.last 2 = (2 : Fin 3) from rfl, hx2_val, hu 0, hu 1,
      show ((0 : Vec 1) 0 : ℝ) = 0 from rfl]
    nlinarith [hw0.1, hw0.2, hw1.1, hw1.2, hd.1, hd.2]
  · fin_cases h; fin_cases k
    · change z.x 0 0 - 3 ≤ 0; rw [hx0]; change (0 : ℝ) - 3 ≤ 0; norm_num
    · change z.x 1 0 - 3 ≤ 0; rw [hx1_val]; linarith [hw0.2, hd.2]

end Benchmark

end Papers.arxiv_2303_08540
