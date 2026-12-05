module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Nikitina, Sergejs Rogovs,
   Matthias Gerdts, "Piecewise linear value function approximations in nonlinear dynamic
   scheduling problems with VTOLs", arXiv:2303.03351, https://arxiv.org/abs/2303.03351. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.DynamicProgramming.DiscreteBellman
public import PaperLib.Optimization.DynamicProgramming.EvolutionaryEikonal
public import PaperLib.Optimization.Scheduling.TimeWindow

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Optimal Control and Hamilton–Jacobi–Bellman Theory (`arXiv:2303.03351`, Section 2)

Formalization of Section 2 of *Piecewise linear value function approximations in nonlinear dynamic
scheduling problems with VTOLs* by Viktoriya Nikitina, Sergejs Rogovs, and Matthias Gerdts
(`arXiv:2303.03351`, `2023-03-06`), built over the reusable dynamic programming and scheduling
modules `PaperLib.Optimization.DynamicProgramming.*` and
`PaperLib.Optimization.Scheduling.TimeWindow`:

1. **Continuous-time infinite-horizon optimal control (`ctsOCPObjective`, `ctsOCPValueFun`,
   `IsFeedbackLawAt`)**: discounted integral objective on `EuclideanSpace ℝ (Fin n_x)` with
   control set `U ⊆ EuclideanSpace ℝ (Fin n_u)`, Dynamic Programming Principle
   (`ctsOCPValueFun_dpp`), classical $C^1$ HJB PDE (`ctsOCPValueFun_hjb` and
   `ctsOCPValueFun_hjb_of_isCompact`), viscosity subsolution and supersolution characterizations
   (`ctsOCPValueFun_isViscositySubsol`, `ctsOCPValueFun_isViscositySupersol`), and smooth
   feedback verification (`feedbackLaw_optimal_of_smooth_hjb`).
2. **Discrete-time optimal control and Bellman contraction (`discreteOCPObjective`,
   `discreteOCPValueFun`, `discreteBellmanFun`, `discreteBellmanOp`, `discreteBellmanIter`)**:
   discounted series objective with `0 ≤ β < 1`, Bellman contraction
   (`discreteBellmanOp_contracting`), discrete HJB fixed-point equation
   (`discreteOCPValueFun_eq_bellman`), geometric convergence of value iteration
   (`tendsto_discreteBellmanIter`), non-uniqueness at `β = 1` (`beta_one_bellman_nonunique`),
   and non-autonomous time augmentation in continuous time on
   `WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ)` (`ctsTimeAugTraj_iff`, `ctsTimeAugValueFun_eq`)
   and discrete time on `EuclideanSpace ℝ (Fin n_x) × ℝ` (`discreteTimeAugRollout_snd`,
   `discreteTimeAugRollout_fst`, `discreteTimeAugValueFun_eq`).
3. **Relation between continuous and discrete OCPs (`eulerDynamics`, `eulerStageCost`,
   `eulerDiscount`)**: equidistant grid `Scheduling.gridTime 0 h n` (`h > 0`), exact
   discounted series identity (`euler_discounted_series_eq`, `euler_discreteOCPObjective_eq`),
   explicit Euler finite-difference quotient (`eulerDynamics_finDiff`), and discount factor
   bounds (`eulerDiscount_mem_Ioc`, `eulerDiscount_lt_one`).
4. **Non-vacuity witness (`optimalControlHJB_witness`)**: joint instantiation of the continuous
   and discrete frameworks on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)` with
   explicit non-constant value function, non-constant optimal feedback law, optimal trajectory,
   and Euler-discretized contraction.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_03351`:

- `ctsOCPObjective`, `ctsOCPObjective_def`, `ctsOCPObjective_apply`, `ctsOCPValueFun`,
  `ctsOCPValueFun_def`, `ctsOCPValueFun_apply`, `ctsOCPValueFun_eq_sInf`, `IsFeedbackLawAt`,
  `isFeedbackLawAt_def`, `isFeedbackLawAt_iff`, `ctsOCPValueFun_dpp`, `ctsOCPValueFun_hjb`,
  `ctsOCPValueFun_hjb_of_isCompact`, `ctsOCPValueFun_isViscositySubsol`,
  `ctsOCPValueFun_isViscositySupersol`, `ctsOCPValueFun_isViscositySupersol_of_isCompact`,
  `feedbackLaw_optimal_of_smooth_hjb`.
- `discreteOCPObjective`, `discreteOCPObjective_def`, `discreteOCPObjective_apply`,
  `discreteOCPValueFun`, `discreteOCPValueFun_def`, `discreteOCPValueFun_apply`,
  `discreteOCPValueFun_eq_discreteValueFun`, `discreteBellmanFun`, `discreteBellmanFun_def`,
  `discreteBellmanFun_apply`, `discreteBellmanFun_eq_bellmanFun`, `discreteBellmanOp`,
  `discreteBellmanOp_def`, `discreteBellmanOp_apply`, `discreteBellmanIter`,
  `discreteBellmanIter_def`, `discreteBellmanIter_zero`, `discreteBellmanIter_succ`,
  `discreteBellmanIter_succ_apply`, `discreteBellmanOp_contracting`,
  `discreteOCPValueFun_eq_bellman`, `discreteOCPValueFun_mem_lp`,
  `tendsto_discreteBellmanIter`, `beta_one_bellman_nonunique`.
- `ctsTimeAugTraj_iff`, `ctsTimeAugValueFun_eq`, `discreteTimeAugRollout_snd`,
  `discreteTimeAugRollout_fst`, `discreteTimeAugValueFun_eq`.
- `eulerDynamics`, `eulerDynamics_def`, `eulerDynamics_apply`, `eulerStageCost`,
  `eulerStageCost_def`, `eulerStageCost_apply`, `eulerDiscount`, `eulerDiscount_def`,
  `eulerDiscount_apply`, `euler_discounted_series_eq`, `euler_discreteOCPObjective_eq`,
  `eulerDynamics_finDiff`, `eulerDiscount_mem_Ioc`, `eulerDiscount_lt_one`.
- `optimalControlHJB_witness`.

## Source correspondence

In `manuscript.tex`:
- `\label{sec:opt_con_HJB}`: Section 2 module in `Papers.arxiv_2303_03351`.
- `\label{subsec:HJB_cont}`: continuous optimal control section.
- `\label{prob:opt_con_cts}`: `ctsOCPObjective`, `Dynamics.IsAdmissibleCtsCtrl`,
  `Dynamics.IsFiniteAdmissibleCtsCtrl`.
- `\label{def_val_fct_cts}`: `ctsOCPValueFun`, `ctsOCPValueFun_eq_sInf`, `ctsOCPValueFun_dpp`.
- `\label{eq:HJB_cts}`: `ctsOCPValueFun_hjb`, `ctsOCPValueFun_hjb_of_isCompact`,
  `ctsOCPValueFun_isViscositySubsol`, `ctsOCPValueFun_isViscositySupersol`,
  `IsFeedbackLawAt`, `feedbackLaw_optimal_of_smooth_hjb`.
- `\label{subsec:HJB_discr}`: discrete optimal control section.
- `\label{prob:opt_con_discr}`: `discreteOCPObjective`.
- `\label{def:val_fct_discr}`: `discreteOCPValueFun`,
  `discreteOCPValueFun_eq_discreteValueFun`.
- `\label{eq:HJB_discr}`: `discreteBellmanFun`, `discreteBellmanOp`,
  `discreteBellmanOp_contracting`, `discreteOCPValueFun_eq_bellman`,
  `beta_one_bellman_nonunique`.
- `\label{iter_HJB_discr}`: `discreteBellmanIter`, `discreteBellmanIter_succ_apply`,
  `tendsto_discreteBellmanIter`.
- `\label{rem:trafo}`: `ctsTimeAugTraj_iff`, `ctsTimeAugValueFun_eq`,
  `discreteTimeAugRollout_snd`, `discreteTimeAugRollout_fst`, `discreteTimeAugValueFun_eq`.
- `\label{subsec:relation_con_discr}`: `eulerDynamics`, `eulerStageCost`, `eulerDiscount`,
  `euler_discounted_series_eq`, `euler_discreteOCPObjective_eq`, `eulerDynamics_finDiff`,
  `eulerDiscount_mem_Ioc`, `eulerDiscount_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03351

open Filter MeasureTheory PaperLib Set Topology
open scoped Gradient InnerProductSpace NNReal

/-! ### Continuous-time optimal control and HJB equation -/

section ContinuousOCP

/-- Discounted infinite-horizon continuous-time optimal control objective
`∫ t in Ioi 0, Real.exp (-lam * t) * C (x t) (u t)` on `EuclideanSpace ℝ (Fin n_x)` with
controls in `EuclideanSpace ℝ (Fin n_u)`. -/
noncomputable def ctsOCPObjective {n_x n_u : ℕ}
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (lam : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  Dynamics.ctsCost C lam x u

/-- Definitional identity for `ctsOCPObjective`. -/
theorem ctsOCPObjective_def {n_x n_u : ℕ}
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ) (lam : ℝ) :
    ctsOCPObjective C lam = Dynamics.ctsCost C lam := rfl

/-- Pointwise evaluation of `ctsOCPObjective`. -/
@[simp, grind =]
lemma ctsOCPObjective_apply {n_x n_u : ℕ}
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (lam : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) :
    ctsOCPObjective C lam x u = Dynamics.ctsCost C lam x u := rfl

/-- Optimal value function of the continuous-time infinite-horizon optimal control problem on
`EuclideanSpace ℝ (Fin n_x)` with control constraint `U ⊆ EuclideanSpace ℝ (Fin n_u)`. -/
noncomputable def ctsOCPValueFun {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) : ℝ :=
  Dynamics.ctsValueFun F C (fun _ ↦ U) lam x₀

/-- Definitional identity for `ctsOCPValueFun`. -/
theorem ctsOCPValueFun_def {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (lam : ℝ) :
    ctsOCPValueFun F C U lam = Dynamics.ctsValueFun F C (fun _ ↦ U) lam := rfl

/-- Pointwise evaluation of `ctsOCPValueFun`. -/
@[simp, grind =]
lemma ctsOCPValueFun_apply {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    ctsOCPValueFun F C U lam x₀ = Dynamics.ctsValueFun F C (fun _ ↦ U) lam x₀ := rfl

/-- Explicit infimum representation of `ctsOCPValueFun` over finite-admissible
trajectory-control pairs. -/
theorem ctsOCPValueFun_eq_sInf {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    ctsOCPValueFun F C U lam x₀ =
      sInf { v | ∃ x u, Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
        v = ctsOCPObjective C lam x u } := by
  rw [ctsOCPValueFun_apply, Dynamics.ctsValueFun_apply]
  rfl

/-- Pointwise optimal feedback law predicate: `u_law ∈ U` minimizes the Hamiltonian expression
`u ↦ ⟪∇ V x, F x u⟫_ℝ + C x u` over `U`. -/
def IsFeedbackLawAt {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u)))
    (V : EuclideanSpace ℝ (Fin n_x) → ℝ)
    (x : EuclideanSpace ℝ (Fin n_x))
    (u_law : EuclideanSpace ℝ (Fin n_u)) : Prop :=
  u_law ∈ U ∧ IsMinOn (fun u ↦ ⟪∇ V x, F x u⟫_ℝ + C x u) U u_law

/-- Definitional unfolding of `IsFeedbackLawAt`. -/
theorem isFeedbackLawAt_def {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (V : EuclideanSpace ℝ (Fin n_x) → ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (u_law : EuclideanSpace ℝ (Fin n_u)) :
    IsFeedbackLawAt F C U V x u_law =
      (u_law ∈ U ∧ IsMinOn (fun u ↦ ⟪∇ V x, F x u⟫_ℝ + C x u) U u_law) := rfl

/-- Characterization of `IsFeedbackLawAt`. -/
@[simp, grind =]
lemma isFeedbackLawAt_iff {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {V : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {x : EuclideanSpace ℝ (Fin n_x)} {u_law : EuclideanSpace ℝ (Fin n_u)} :
    IsFeedbackLawAt F C U V x u_law ↔
      u_law ∈ U ∧ IsMinOn (fun u ↦ ⟪∇ V x, F x u⟫_ℝ + C x u) U u_law := Iff.rfl

private lemma localEquicont_of_isCompact_continuousOn {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} (hU : U.Nonempty) (hU_cpt : IsCompact U)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ U))
    (hC_cont : ContinuousOn (Function.uncurry C) (Set.univ ×ˢ U))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    ∀ η > 0, ∃ r > 0, ∀ y, ‖y - x₀‖ < r → ∀ w ∈ U,
      ∃ w₀ ∈ U, ‖F y w - F x₀ w₀‖ ≤ η ∧ |C y w - C x₀ w₀| ≤ η := by
  intro η hη
  have hloc : ∀ w₀ : ↥U, ∃ ρ > 0,
      ∀ (y : EuclideanSpace ℝ (Fin n_x)) (w : EuclideanSpace ℝ (Fin n_u)),
      ‖y - x₀‖ < ρ → w ∈ U → ‖w - w₀.1‖ < ρ →
      ‖F y w - F x₀ w₀.1‖ ≤ η ∧ |C y w - C x₀ w₀.1| ≤ η := by
    intro w₀
    obtain ⟨δ₁, hδ₁, hFδ⟩ := Metric.continuousWithinAt_iff.mp
      (hF_cont (x₀, w₀.1) ⟨Set.mem_univ _, w₀.2⟩) η hη
    obtain ⟨δ₂, hδ₂, hCδ⟩ := Metric.continuousWithinAt_iff.mp
      (hC_cont (x₀, w₀.1) ⟨Set.mem_univ _, w₀.2⟩) η hη
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y w hy hw hww₀ ↦ ?_⟩
    have hdist : dist (y, w) (x₀, w₀.1) < min δ₁ δ₂ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_eq_norm] using hy, by simpa [dist_eq_norm] using hww₀⟩
    refine ⟨?_, ?_⟩
    · rw [← dist_eq_norm]
      exact (hFδ ⟨Set.mem_univ y, hw⟩ (hdist.trans_le (min_le_left _ _))).le
    · rw [← Real.dist_eq]
      exact (hCδ ⟨Set.mem_univ y, hw⟩ (hdist.trans_le (min_le_right _ _))).le
  choose ρ hρ_pos hρ_spec using hloc
  obtain ⟨S₀, hS₀⟩ := hU_cpt.elim_finite_subcover (fun w₀ : ↥U ↦ Metric.ball w₀.1 (ρ w₀))
    (fun _ ↦ Metric.isOpen_ball)
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hρ_pos ⟨w, hw⟩)⟩)
  have hS₀_ne : S₀.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty.mp hE] at hS₀
    obtain ⟨u₀, hu₀⟩ := hU
    simpa using hS₀ hu₀
  refine ⟨S₀.inf' hS₀_ne ρ, (Finset.lt_inf'_iff hS₀_ne).mpr fun w₀ _ ↦ hρ_pos w₀,
    fun y hy w hw ↦ ?_⟩
  obtain ⟨w₀, hw₀S, hw_ball⟩ := Set.mem_iUnion₂.mp (hS₀ hw)
  have hy_ρ : ‖y - x₀‖ < ρ w₀ := hy.trans_le (Finset.inf'_le ρ hw₀S)
  have hww₀ : ‖w - w₀.1‖ < ρ w₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
  exact ⟨w₀.1, w₀.2, hρ_spec w₀ y w hy_ρ hw hww₀⟩

private lemma localBounds_of_isCompact_continuousOn {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} (hU : U.Nonempty) (hU_cpt : IsCompact U)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ U))
    (hC_cont : ContinuousOn (Function.uncurry C) (Set.univ ×ˢ U))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    (∃ r₀ > 0, ∃ M_F : ℝ, ∀ y, ‖y - x₀‖ < r₀ → ∀ w ∈ U, ‖F y w‖ ≤ M_F) ∧
    (∃ M_C : ℝ, ∀ w ∈ U, |C x₀ w| ≤ M_C) ∧
    (∀ η > 0, ∃ r > 0, ∀ y, ‖y - x₀‖ < r → ∀ w ∈ U,
      ∃ w₀ ∈ U, ‖F y w - F x₀ w₀‖ ≤ η ∧ |C y w - C x₀ w₀| ≤ η) := by
  have hFC := localEquicont_of_isCompact_continuousOn hU hU_cpt hF_cont hC_cont x₀
  have hF0 : ContinuousOn (fun w ↦ ‖F x₀ w‖) U :=
    (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun w hw ↦ ⟨Set.mem_univ _, hw⟩).norm
  have hC0 : ContinuousOn (fun w ↦ ‖C x₀ w‖) U :=
    (hC_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun w hw ↦ ⟨Set.mem_univ _, hw⟩).norm
  obtain ⟨wF, -, hwF⟩ := hU_cpt.exists_isMaxOn hU hF0
  obtain ⟨wC, -, hwC⟩ := hU_cpt.exists_isMaxOn hU hC0
  obtain ⟨r₀, hr₀, hr₀_spec⟩ := hFC 1 zero_lt_one
  refine ⟨⟨r₀, hr₀, ‖F x₀ wF‖ + 1, fun y hy w hw ↦ ?_⟩,
    ⟨|C x₀ wC|, fun w hw ↦ by simpa [Real.norm_eq_abs] using hwC hw⟩, hFC⟩
  obtain ⟨w₀, hw₀, hFw, _⟩ := hr₀_spec y hy w hw
  have htri : ‖F y w‖ ≤ ‖F y w - F x₀ w₀‖ + ‖F x₀ w₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (F y w - F x₀ w₀) (F x₀ w₀)
  exact htri.trans ((add_le_add hFw (hwF hw₀)).trans_eq (add_comm _ _))

/-- **Dynamic Programming Principle** for the continuous-time optimal control problem: for `τ ≥ 0`,
if a finite-admissible trajectory exists from `x₀` and the achievable cost set is bounded below,
then `ctsOCPValueFun` satisfies the horizon-`τ` Bellman optimality relation. -/
theorem ctsOCPValueFun_dpp {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {lam τ : ℝ} (hτ : 0 ≤ τ)
    {x₀ : EuclideanSpace ℝ (Fin n_x)}
    (hne : ∃ x u, Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u)
    (hb : BddBelow { v | ∃ x u,
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
        v = ctsOCPObjective C lam x u }) :
    ctsOCPValueFun F C U lam x₀ =
      sInf { v | ∃ x u,
        Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
          v = (∫ t in Set.Ioo (0 : ℝ) τ, Real.exp (-lam * t) * C (x t) (u t)) +
            Real.exp (-lam * τ) * ctsOCPValueFun F C U lam (x τ) } := by
  simp only [ctsOCPValueFun_apply]
  exact Dynamics.ctsValueFun_dpp hτ hne hb

/-- **Classical $C^1$ HJB equation** for `ctsOCPValueFun`: if `ctsOCPValueFun`
has gradient `g` at `x₀` under local trajectory extension, boundedness, and continuity hypotheses,
then `lam * V x₀ + sSup { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } = 0`. -/
theorem ctsOCPValueFun_hjb {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {lam : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} (hne_ctrl : U.Nonempty)
    (hext : ∀ u₀ ∈ U, ∃ (x : ℝ → EuclideanSpace ℝ (Fin n_x))
      (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (δ : ℝ), 0 < δ ∧
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
      (∀ t ∈ Set.Icc 0 δ, u t = u₀) ∧
      ContinuousAt (fun y ↦ F y u₀) x₀ ∧ ContinuousAt (fun y ↦ C y u₀) x₀)
    (hb : BddBelow { v | ∃ x u,
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
        v = ctsOCPObjective C lam x u })
    (hF_bd : ∃ r₀ > 0, ∃ M_F : ℝ, ∀ y, ‖y - x₀‖ < r₀ → ∀ w ∈ U, ‖F y w‖ ≤ M_F)
    (hC_bd : ∃ M_C : ℝ, ∀ w ∈ U, |C x₀ w| ≤ M_C)
    (hFC_cont : ∀ η > 0, ∃ r > 0, ∀ y, ‖y - x₀‖ < r → ∀ w ∈ U,
      ∃ w₀ ∈ U, ‖F y w - F x₀ w₀‖ ≤ η ∧ |C y w - C x₀ w₀| ≤ η)
    {g : EuclideanSpace ℝ (Fin n_x)}
    (hgrad : HasGradientAt (ctsOCPValueFun F C U lam) g x₀) :
    lam * ctsOCPValueFun F C U lam x₀ +
      sSup { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } = 0 := by
  rw [ctsOCPValueFun_apply]
  exact Dynamics.hjb_of_hasGradientAt_ctsValueFun hne_ctrl hext hb hF_bd hC_bd hFC_cont hgrad

/-- **Classical $C^1$ HJB equation on compact control sets**: when `U ⊆ EuclideanSpace ℝ (Fin n_u)`
is nonempty and compact and `F`, `C` are jointly continuous on `Set.univ ×ˢ U`, local boundedness
and equicontinuity follow automatically from finite-dimensional properness. -/
theorem ctsOCPValueFun_hjb_of_isCompact {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {lam : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} (hne_ctrl : U.Nonempty) (hU_cpt : IsCompact U)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ U))
    (hC_cont : ContinuousOn (Function.uncurry C) (Set.univ ×ˢ U))
    (hext : ∀ u₀ ∈ U, ∃ (x : ℝ → EuclideanSpace ℝ (Fin n_x))
      (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (δ : ℝ), 0 < δ ∧
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
      (∀ t ∈ Set.Icc 0 δ, u t = u₀))
    (hb : BddBelow { v | ∃ x u,
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
        v = ctsOCPObjective C lam x u })
    {g : EuclideanSpace ℝ (Fin n_x)}
    (hgrad : HasGradientAt (ctsOCPValueFun F C U lam) g x₀) :
    lam * ctsOCPValueFun F C U lam x₀ +
      sSup { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } = 0 := by
  obtain ⟨hF_bd, hC_bd, hFC_cont⟩ :=
    localBounds_of_isCompact_continuousOn hne_ctrl hU_cpt hF_cont hC_cont x₀
  refine ctsOCPValueFun_hjb hne_ctrl (fun u₀ hu₀ ↦ ?_) hb hF_bd hC_bd hFC_cont hgrad
  obtain ⟨x, u, δ, hδ, hfin, huc⟩ := hext u₀ hu₀
  have hFy : ContinuousAt (fun y ↦ F y u₀) x₀ :=
    (hF_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun y ↦ ⟨Set.mem_univ y, hu₀⟩).continuousAt
  have hCy : ContinuousAt (fun y ↦ C y u₀) x₀ :=
    (hC_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun y ↦ ⟨Set.mem_univ y, hu₀⟩).continuousAt
  exact ⟨x, u, δ, hδ, hfin, huc, hFy, hCy⟩

/-- **Viscosity HJB subsolution property** of `ctsOCPValueFun`: whenever a differentiable test
function `φ` with gradient `g` at `x₀ ∈ Ω` touches `ctsOCPValueFun` from above on an open set `Ω`,
`lam * V x₀ + sSup { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } ≤ 0`. -/
theorem ctsOCPValueFun_isViscositySubsol {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {lam : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n_x))} (hΩ : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {φ : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {g : EuclideanSpace ℝ (Fin n_x)}
    (htouch : TauCeti.PDE.TouchesFromAboveOn Ω (ctsOCPValueFun F C U lam) φ x₀)
    (hφ : HasGradientAt φ g x₀) (hne_ctrl : U.Nonempty)
    (hext : ∀ u₀ ∈ U, ∃ (x : ℝ → EuclideanSpace ℝ (Fin n_x))
      (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (δ : ℝ), 0 < δ ∧
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
      (∀ t ∈ Set.Icc 0 δ, u t = u₀) ∧
      ContinuousAt (fun y ↦ F y u₀) x₀ ∧ ContinuousAt (fun y ↦ C y u₀) x₀)
    (hb : BddBelow { v | ∃ x' u',
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x' u' ∧
        v = ctsOCPObjective C lam x' u' }) :
    lam * ctsOCPValueFun F C U lam x₀ +
      sSup { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } ≤ 0 := by
  obtain ⟨u₀, hu₀⟩ := hne_ctrl
  have hne : { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u }.Nonempty := ⟨_, u₀, hu₀, rfl⟩
  have hsup : sSup { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } ≤
      -(lam * ctsOCPValueFun F C U lam x₀) := by
    refine csSup_le hne fun _ ⟨w, hw, hr⟩ ↦ ?_
    obtain ⟨x, u, δ, hδ, hfin, huc, hFc, hCc⟩ := hext w hw
    have hsub := Dynamics.isViscosityHJSubsol_ctsValueFun hΩ
      (by simpa only [ctsOCPValueFun_def] using htouch) hφ hδ hfin huc hFc hCc hb
    rw [ctsOCPValueFun_apply]
    linarith [hr]
  linarith

/-- **Viscosity HJB supersolution property** of `ctsOCPValueFun`: whenever a differentiable test
function `φ` with gradient `g` at `x₀ ∈ Ω` touches `ctsOCPValueFun` from below on an open set `Ω`,
`0 ≤ lam * V x₀ + sSup { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u }`. -/
theorem ctsOCPValueFun_isViscositySupersol {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {lam : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n_x))} (hΩ : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {φ : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {g : EuclideanSpace ℝ (Fin n_x)}
    (htouch : TauCeti.PDE.TouchesFromBelowOn Ω (ctsOCPValueFun F C U lam) φ x₀)
    (hφ : HasGradientAt φ g x₀)
    (hne : ∃ x u, Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u)
    (hb : BddBelow { v | ∃ x u,
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
        v = ctsOCPObjective C lam x u })
    (hF_bd : ∃ r₀ > 0, ∃ M_F : ℝ, ∀ y, ‖y - x₀‖ < r₀ → ∀ w ∈ U, ‖F y w‖ ≤ M_F)
    (hC_bd : ∃ M_C : ℝ, ∀ w ∈ U, |C x₀ w| ≤ M_C)
    (hFC_cont : ∀ η > 0, ∃ r > 0, ∀ y, ‖y - x₀‖ < r → ∀ w ∈ U,
      ∃ w₀ ∈ U, ‖F y w - F x₀ w₀‖ ≤ η ∧ |C y w - C x₀ w₀| ≤ η) :
    0 ≤ lam * ctsOCPValueFun F C U lam x₀ +
      sSup { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } := by
  rw [ctsOCPValueFun_apply]
  exact Dynamics.isViscosityHJSupersol_ctsValueFun hΩ
    (by simpa only [ctsOCPValueFun_def] using htouch) hφ hne hb hF_bd hC_bd hFC_cont

/-- **Viscosity HJB supersolution property on compact control sets**: specialization of
`ctsOCPValueFun_isViscositySupersol` deriving local bounds and equicontinuity from
compactness of `U` and joint continuity of `F` and `C`. -/
theorem ctsOCPValueFun_isViscositySupersol_of_isCompact {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {lam : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n_x))} (hΩ : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {φ : EuclideanSpace ℝ (Fin n_x) → ℝ}
    {g : EuclideanSpace ℝ (Fin n_x)}
    (htouch : TauCeti.PDE.TouchesFromBelowOn Ω (ctsOCPValueFun F C U lam) φ x₀)
    (hφ : HasGradientAt φ g x₀) (hne_ctrl : U.Nonempty) (hU_cpt : IsCompact U)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ U))
    (hC_cont : ContinuousOn (Function.uncurry C) (Set.univ ×ˢ U))
    (hne : ∃ x u, Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u)
    (hb : BddBelow { v | ∃ x u,
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u ∧
        v = ctsOCPObjective C lam x u }) :
    0 ≤ lam * ctsOCPValueFun F C U lam x₀ +
      sSup { r | ∃ u ∈ U, r = -⟪g, F x₀ u⟫_ℝ - C x₀ u } := by
  obtain ⟨hF_bd, hC_bd, hFC_cont⟩ :=
    localBounds_of_isCompact_continuousOn hne_ctrl hU_cpt hF_cont hC_cont x₀
  exact ctsOCPValueFun_isViscositySupersol hΩ htouch hφ hne hb hF_bd hC_bd hFC_cont

/-- **Smooth feedback verification theorem**: if `W` is $C^1$-smooth and solves the HJB PDE on
`EuclideanSpace ℝ (Fin n_x)`, and `u_law` is an argmin feedback law (`IsFeedbackLawAt F C U W`),
then any transversal finite-admissible trajectory `(x_star, u_star)` generated by `u_law` attains
`Dynamics.ctsCost C lam x_star u_star = W x₀` and minimizes `ctsOCPObjective` over all transversal
finite-admissible competitors `(x, u)`. -/
theorem feedbackLaw_optimal_of_smooth_hjb {n_x n_u : ℕ}
    {F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {lam : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {W : EuclideanSpace ℝ (Fin n_x) → ℝ} (hW : ContDiff ℝ 1 W)
    (u_law : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u))
    (hfb : ∀ y, IsFeedbackLawAt F C U W y (u_law y))
    (hHJB : ∀ y, lam * W y + sSup { r | ∃ u ∈ U, r = -⟪∇ W y, F y u⟫_ℝ - C y u } = 0)
    {x_star : ℝ → EuclideanSpace ℝ (Fin n_x)} {u_star : ℝ → EuclideanSpace ℝ (Fin n_u)}
    (hstar : Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x_star u_star)
    (hstar_law : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), u_star t = u_law (x_star t))
    (hstar_trans : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * W (x_star T)) atTop (𝓝 0))
    {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)}
    (hcomp : Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) lam x₀ x u)
    (hcomp_trans : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * W (x T)) atTop (𝓝 0)) :
    Dynamics.ctsCost C lam x_star u_star = W x₀ ∧
      ctsOCPObjective C lam x_star u_star ≤ ctsOCPObjective C lam x u := by
  have hW_grad : ∀ y, HasGradientAt W (∇ W y) y :=
    fun y ↦ ((hW.differentiable one_ne_zero).differentiableAt (x := y)).hasGradientAt
  have hgW : Continuous (∇ W) := hW.continuous_gradient one_ne_zero
  have hbdd : ∀ y, BddAbove { r | ∃ u ∈ U, r = -⟪∇ W y, F y u⟫_ℝ - C y u } := fun y ↦ by
    refine ⟨-(⟪∇ W y, F y (u_law y)⟫_ℝ + C y (u_law y)), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hmin := (isFeedbackLawAt_iff.mp (hfb y)).2 hw
    change ⟪∇ W y, F y (u_law y)⟫_ℝ + C y (u_law y) ≤ ⟪∇ W y, F y w⟫_ℝ + C y w at hmin
    linarith
  have hHJB_ineq : ∀ y, ∀ w ∈ U, 0 ≤ C y w + ⟪∇ W y, F y w⟫_ℝ - lam * W y := fun y w hw ↦ by
    have hle := le_csSup (hbdd y) ⟨w, hw, rfl⟩
    have heq := hHJB y
    linarith
  have hstar_eq : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      C (x_star t) (u_star t) + ⟪∇ W (x_star t), F (x_star t) (u_star t)⟫_ℝ -
        lam * W (x_star t) = 0 := by
    filter_upwards [hstar_law] with t ht
    rw [ht]
    set y := x_star t
    have hy_ne : { r | ∃ u ∈ U, r = -⟪∇ W y, F y u⟫_ℝ - C y u }.Nonempty :=
      ⟨_, u_law y, (isFeedbackLawAt_iff.mp (hfb y)).1, rfl⟩
    have hsSup_eq : sSup { r | ∃ u ∈ U, r = -⟪∇ W y, F y u⟫_ℝ - C y u } =
        -(⟪∇ W y, F y (u_law y)⟫_ℝ + C y (u_law y)) := by
      refine le_antisymm (csSup_le hy_ne fun _ ⟨w, hw, hr⟩ ↦ ?_) ?_
      · have hmin := (isFeedbackLawAt_iff.mp (hfb y)).2 hw
        change ⟪∇ W y, F y (u_law y)⟫_ℝ + C y (u_law y) ≤ ⟪∇ W y, F y w⟫_ℝ + C y w at hmin
        rw [hr]
        linarith
      · exact le_csSup (hbdd y) ⟨u_law y, (isFeedbackLawAt_iff.mp (hfb y)).1, by ring⟩
    have heq := hHJB y
    rw [hsSup_eq] at heq
    linarith
  simpa only [ctsOCPObjective_apply] using
    Dynamics.isMin_ctsCost_of_hjb_feedback hW_grad hgW hHJB_ineq hstar hstar_eq hstar_trans hcomp
      hcomp_trans

end ContinuousOCP

/-! ### Discrete-time optimal control and time augmentation -/

section DiscreteOCP

private lemma stateRollout_subtype_eq {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (hu : ∀ n, u n ∈ U) (n : ℕ) :
    Dynamics.stateRollout (fun _ x (v : ↥U) ↦ f x v.1) x₀ (fun k ↦ ⟨u k, hu k⟩) n =
      Dynamics.stateRollout (fun _ ↦ f) x₀ u n := by
  induction n with
  | zero => simp [Dynamics.stateRollout_zero]
  | succ n ih => simp [Dynamics.stateRollout_succ, ih]

private lemma stateRollout_subtype_val_eq {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (v : ℕ → ↥U) (n : ℕ) :
    Dynamics.stateRollout (fun _ x (w : ↥U) ↦ f x w.1) x₀ v n =
      Dynamics.stateRollout (fun _ ↦ f) x₀ (fun k ↦ (v k).1) n := by
  induction n with
  | zero => simp [Dynamics.stateRollout_zero]
  | succ n ih => simp [Dynamics.stateRollout_succ, ih]

/-- Infinite-horizon discrete-time discounted cost objective
`∑' n, β ^ n * c (x n) (u n)` along `Dynamics.stateRollout (fun _ ↦ f) x₀ u`. -/
noncomputable def discreteOCPObjective {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  Dynamics.discountedCost f c β x₀ u

/-- Definitional identity for `discreteOCPObjective`. -/
theorem discreteOCPObjective_def {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    discreteOCPObjective f c β x₀ = Dynamics.discountedCost f c β x₀ := rfl

/-- Pointwise evaluation of `discreteOCPObjective`. -/
@[simp, grind =]
lemma discreteOCPObjective_apply {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (β : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    discreteOCPObjective f c β x₀ u = Dynamics.discountedCost f c β x₀ u := rfl

/-- Optimal value function of the discrete-time infinite-horizon optimal control problem with
control constraint `U ⊆ EuclideanSpace ℝ (Fin n_u)`. -/
noncomputable def discreteOCPValueFun {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) : ℝ :=
  sInf { v | ∃ u : ℕ → EuclideanSpace ℝ (Fin n_u),
    (∀ n, u n ∈ U) ∧ v = discreteOCPObjective f c β x₀ u }

/-- Definitional identity for `discreteOCPValueFun`. -/
theorem discreteOCPValueFun_def {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) :
    discreteOCPValueFun f c U β = fun x₀ ↦ sInf { v | ∃ u : ℕ → EuclideanSpace ℝ (Fin n_u),
      (∀ n, u n ∈ U) ∧ v = discreteOCPObjective f c β x₀ u } := rfl

/-- Pointwise evaluation of `discreteOCPValueFun`. -/
@[simp, grind =]
lemma discreteOCPValueFun_apply {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    discreteOCPValueFun f c U β x₀ = sInf { v | ∃ u : ℕ → EuclideanSpace ℝ (Fin n_u),
      (∀ n, u n ∈ U) ∧ v = discreteOCPObjective f c β x₀ u } := rfl

/-- Equivalence between `discreteOCPValueFun` and `Dynamics.discreteValueFun`
restricted to the control subtype `↥U`. -/
theorem discreteOCPValueFun_eq_discreteValueFun {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    discreteOCPValueFun f c U β x₀ =
      Dynamics.discreteValueFun (fun x (v : ↥U) ↦ f x v.1)
        (fun x (v : ↥U) ↦ c x v.1) β x₀ := by
  rw [discreteOCPValueFun_apply, Dynamics.discreteValueFun_apply]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, discreteOCPObjective_apply, Dynamics.discountedCost_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun n ↦ ⟨u n, hu n⟩, ?_⟩
    exact tsum_congr fun n ↦ by rw [stateRollout_subtype_eq f U x₀ u hu n]
  · rintro ⟨v, rfl⟩
    refine ⟨fun n ↦ (v n).1, fun n ↦ (v n).2, ?_⟩
    exact tsum_congr fun n ↦ by rw [stateRollout_subtype_val_eq f U x₀ v n]

/-- One-step discrete Bellman optimality functional
`sInf { v | ∃ u ∈ U, v = c x u + β * V (f x u) }`. -/
noncomputable def discreteBellmanFun {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ)
    (V : EuclideanSpace ℝ (Fin n_x) → ℝ) (x : EuclideanSpace ℝ (Fin n_x)) : ℝ :=
  sInf { v | ∃ u ∈ U, v = c x u + β * V (f x u) }

/-- Curried definitional identity for `discreteBellmanFun`. -/
theorem discreteBellmanFun_def {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) (V : EuclideanSpace ℝ (Fin n_x) → ℝ) :
    discreteBellmanFun f c U β V =
      fun x ↦ sInf { v | ∃ u ∈ U, v = c x u + β * V (f x u) } := rfl

/-- Pointwise evaluation of `discreteBellmanFun`. -/
@[simp, grind =]
lemma discreteBellmanFun_apply {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ)
    (V : EuclideanSpace ℝ (Fin n_x) → ℝ) (x : EuclideanSpace ℝ (Fin n_x)) :
    discreteBellmanFun f c U β V x =
      sInf { v | ∃ u ∈ U, v = c x u + β * V (f x u) } := rfl

/-- Equivalence between `discreteBellmanFun` and `Dynamics.bellmanFun` on the
control subtype `↥U`. -/
theorem discreteBellmanFun_eq_bellmanFun {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ)
    (V : EuclideanSpace ℝ (Fin n_x) → ℝ) (x : EuclideanSpace ℝ (Fin n_x)) :
    discreteBellmanFun f c U β V x =
      Dynamics.bellmanFun (fun y (v : ↥U) ↦ f y v.1) (fun y (v : ↥U) ↦ c y v.1) β V x := by
  rw [discreteBellmanFun_apply, Dynamics.bellmanFun_apply]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, hr⟩ ↦ ⟨⟨u, hu⟩, hr⟩, fun ⟨v, hv⟩ ↦ ⟨v.1, v.2, hv⟩⟩

/-- Discrete Bellman optimality operator on `lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤`
associated to nonempty control set `U` and uniformly bounded stage cost `c`. -/
noncomputable def discreteBellmanOp {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) (hU : U.Nonempty)
    (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (V : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤) :
    lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
  @Dynamics.discreteBellmanOp (EuclideanSpace ℝ (Fin n_x)) ↥U hU.to_subtype
    (fun x u ↦ f x u.1) (fun x u ↦ c x u.1) β
    (let ⟨M, hM⟩ := hc; ⟨M, fun x u ↦ hM x u.1 u.2⟩) V

/-- Underlying-function definitional identity for `discreteBellmanOp`. -/
theorem discreteBellmanOp_def {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) (hU : U.Nonempty)
    (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (V : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤) :
    (discreteBellmanOp f c U β hU hc V : EuclideanSpace ℝ (Fin n_x) → ℝ) =
      discreteBellmanFun f c U β ⇑V := by
  funext x
  change (@Dynamics.discreteBellmanOp (EuclideanSpace ℝ (Fin n_x)) ↥U hU.to_subtype
    (fun y u ↦ f y u.1) (fun y u ↦ c y u.1) β
    (let ⟨M, hM⟩ := hc; ⟨M, fun y u ↦ hM y u.1 u.2⟩) V) x = _
  rw [@Dynamics.discreteBellmanOp_apply (EuclideanSpace ℝ (Fin n_x)) ↥U hU.to_subtype,
    discreteBellmanFun_eq_bellmanFun]

/-- Pointwise evaluation of `discreteBellmanOp`. -/
@[simp, grind =]
lemma discreteBellmanOp_apply {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) (hU : U.Nonempty)
    (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (V : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤)
    (x : EuclideanSpace ℝ (Fin n_x)) :
    discreteBellmanOp f c U β hU hc V x = discreteBellmanFun f c U β ⇑V x :=
  congrFun (discreteBellmanOp_def f c U β hU hc V) x

/-- Fixed-point value iteration sequence `V_h^m = (discreteBellmanOp)^[m] V₀` starting from an
initial bounded guess `V₀ : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤`. -/
noncomputable def discreteBellmanIter {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) (hU : U.Nonempty)
    (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (V₀ : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤) (m : ℕ) :
    lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
  (discreteBellmanOp f c U β hU hc)^[m] V₀

/-- Definitional identity for `discreteBellmanIter`. -/
theorem discreteBellmanIter_def {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) (hU : U.Nonempty)
    (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (V₀ : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤) (m : ℕ) :
    discreteBellmanIter f c U β hU hc V₀ m =
      (discreteBellmanOp f c U β hU hc)^[m] V₀ := rfl

/-- Initial iterate `discreteBellmanIter ... V₀ 0 = V₀`. -/
@[simp, grind =]
lemma discreteBellmanIter_zero {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) (hU : U.Nonempty)
    (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (V₀ : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤) :
    discreteBellmanIter f c U β hU hc V₀ 0 = V₀ := rfl

/-- One-step value iteration update `V_h^{m+1} = discreteBellmanOp V_h^m`. -/
@[simp, grind =]
lemma discreteBellmanIter_succ {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) (hU : U.Nonempty)
    (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (V₀ : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤) (m : ℕ) :
    discreteBellmanIter f c U β hU hc V₀ (m + 1) =
      discreteBellmanOp f c U β hU hc (discreteBellmanIter f c U β hU hc V₀ m) := by
  rw [discreteBellmanIter_def, discreteBellmanIter_def, Function.iterate_succ_apply']

/-- Pointwise fixed-point iteration recurrence
`V_h^{m+1}(x) = sInf { v | ∃ u ∈ U, v = c x u + β * V_h^m (f x u) }`. -/
theorem discreteBellmanIter_succ_apply {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ) (hU : U.Nonempty)
    (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (V₀ : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n_x)) :
    discreteBellmanIter f c U β hU hc V₀ (m + 1) x =
      sInf { v | ∃ u ∈ U, v = c x u + β * discreteBellmanIter f c U β hU hc V₀ m (f x u) } := by
  rw [discreteBellmanIter_succ, discreteBellmanOp_apply, discreteBellmanFun_apply]

/-- **Bellman contraction theorem**: for `0 ≤ β < 1`, nonempty `U`, and uniformly bounded stage
cost `c`, `discreteBellmanOp` is a `⟨β, hβ0⟩`-contraction on
`lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤`. -/
theorem discreteBellmanOp_contracting {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hU : U.Nonempty) (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M) :
    ContractingWith ⟨β, hβ0⟩ (discreteBellmanOp f c U β hU hc) := by
  have hsub :
      discreteBellmanOp f c U β hU hc =
        @Dynamics.discreteBellmanOp (EuclideanSpace ℝ (Fin n_x)) ↥U hU.to_subtype
          (fun x u ↦ f x u.1) (fun x u ↦ c x u.1) β
          (let ⟨M, hM⟩ := hc; ⟨M, fun x u ↦ hM x u.1 u.2⟩) := rfl
  rw [hsub]
  exact @Dynamics.contractingWith_discreteBellmanOp (EuclideanSpace ℝ (Fin n_x)) ↥U hU.to_subtype
    (fun x u ↦ f x u.1) (fun x u ↦ c x u.1) β hβ0 hβ1
    (let ⟨M, hM⟩ := hc; ⟨M, fun x u ↦ hM x u.1 u.2⟩)

/-- **Discrete HJB fixed-point equation**: under `0 ≤ β < 1`, nonempty `U`, and uniformly bounded
stage costs, `discreteOCPValueFun` solves
`V_h x = sInf { v | ∃ u ∈ U, v = c x u + β * V_h (f x u) }` at every state `x`. -/
theorem discreteOCPValueFun_eq_bellman {n_x n_u : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hU : U.Nonempty) (hc : ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (x : EuclideanSpace ℝ (Fin n_x)) :
    discreteOCPValueFun f c U β x =
      sInf { v | ∃ u ∈ U, v = c x u + β * discreteOCPValueFun f c U β (f x u) } := by
  rw [← discreteBellmanFun_apply, discreteBellmanFun_eq_bellmanFun]
  have h1 : discreteOCPValueFun f c U β =
      Dynamics.discreteValueFun (fun y (v : ↥U) ↦ f y v.1)
        (fun y (v : ↥U) ↦ c y v.1) β := by
    funext y
    exact discreteOCPValueFun_eq_discreteValueFun f c U β y
  rw [h1]
  exact @Dynamics.discreteValueFun_eq_bellmanFun (EuclideanSpace ℝ (Fin n_x)) ↥U hU.to_subtype
    (fun y (v : ↥U) ↦ f y v.1) (fun y (v : ↥U) ↦ c y v.1) β M hβ0 hβ1
    (fun y v ↦ hc y v.1 v.2) x

/-- Boundedness (`Memℓp ... ⊤`) of `discreteOCPValueFun` when `0 ≤ β < 1`,
`U` is nonempty, and stage costs are uniformly bounded. -/
theorem discreteOCPValueFun_mem_lp {n_x n_u : ℕ}
    {f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n_u))} {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hU : U.Nonempty) (hc : ∀ x, ∀ u ∈ U, |c x u| ≤ M) :
    Memℓp (discreteOCPValueFun f c U β) ⊤ := by
  have h1 : discreteOCPValueFun f c U β =
      Dynamics.discreteValueFun (fun y (v : ↥U) ↦ f y v.1)
        (fun y (v : ↥U) ↦ c y v.1) β :=
    funext (discreteOCPValueFun_eq_discreteValueFun f c U β)
  rw [h1]
  exact @Dynamics.discreteValueFun_mem_lp (EuclideanSpace ℝ (Fin n_x)) ↥U hU.to_subtype
    (fun y (v : ↥U) ↦ f y v.1) (fun y (v : ↥U) ↦ c y v.1) β M hβ0 hβ1
    (fun y v ↦ hc y v.1 v.2)

/-- **Geometric convergence of discrete Bellman value iteration**: for `0 ≤ β < 1`, nonempty `U`,
and uniformly bounded stage cost `c`, `discreteBellmanIter f c U β hU hc V₀ m` converges in
`lp (fun _ ↦ ℝ) ⊤` at geometric rate `β ^ m * dist V₀ V_star` to the unique fixed point `V_star`
agreeing pointwise with `discreteOCPValueFun f c U β`. -/
theorem tendsto_discreteBellmanIter {n_x n_u : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hU : U.Nonempty) (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M)
    (V₀ : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤) :
    ∃ V_star : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤,
      (∀ x, V_star x = discreteOCPValueFun f c U β x) ∧
      (∀ m : ℕ, dist (discreteBellmanIter f c U β hU hc V₀ m) V_star ≤ β ^ m * dist V₀ V_star) ∧
      Tendsto (fun m : ℕ ↦ discreteBellmanIter f c U β hU hc V₀ m) atTop (𝓝 V_star) := by
  obtain ⟨M, hM⟩ := hc
  let V_star : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤ :=
    ⟨discreteOCPValueFun f c U β, discreteOCPValueFun_mem_lp hβ0 hβ1 hU hM⟩
  have hfix : discreteBellmanOp f c U β hU ⟨M, hM⟩ V_star = V_star := by
    ext x
    rw [discreteBellmanOp_apply, discreteBellmanFun_apply]
    exact (discreteOCPValueFun_eq_bellman hβ0 hβ1 hU hM x).symm
  have hcw := discreteBellmanOp_contracting f c U hβ0 hβ1 hU ⟨M, hM⟩
  have hdist : ∀ m : ℕ,
      dist (discreteBellmanIter f c U β hU ⟨M, hM⟩ V₀ m) V_star ≤ β ^ m * dist V₀ V_star := by
    intro m
    rw [discreteBellmanIter_def]
    exact @Dynamics.dist_discreteBellmanOp_iterate_fixedPt_le (EuclideanSpace ℝ (Fin n_x)) ↥U
      hU.to_subtype (fun x u ↦ f x u.1) (fun x u ↦ c x u.1) β hβ0
      ⟨M, fun x u ↦ hM x u.1 u.2⟩ V_star hfix V₀ m
  have htend : Tendsto (fun m : ℕ ↦ discreteBellmanIter f c U β hU ⟨M, hM⟩ V₀ m)
      atTop (𝓝 V_star) := by
    simp_rw [discreteBellmanIter_def]
    rw [ContractingWith.fixedPoint_unique hcw hfix]
    exact ContractingWith.tendsto_iterate_fixedPoint hcw V₀
  exact ⟨V_star, fun _ ↦ rfl, hdist, htend⟩

/-- **Non-uniqueness at `β = 1`**: for stationary dynamics `f x _ = x`, zero cost `c _ _ = 0`,
and any nonempty control set `U`, both `0` and `1` are distinct fixed points of both
`discreteBellmanFun` and `discreteBellmanOp`. -/
theorem beta_one_bellman_nonunique {n_x n_u : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (hU : U.Nonempty) :
    let f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
        EuclideanSpace ℝ (Fin n_x) := fun x _ ↦ x
    let c : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ := fun _ _ ↦ 0
    (let V₀ : EuclideanSpace ℝ (Fin n_x) → ℝ := fun _ ↦ 0
     let V₁ : EuclideanSpace ℝ (Fin n_x) → ℝ := fun _ ↦ 1
     discreteBellmanFun f c U 1 V₀ = V₀ ∧ discreteBellmanFun f c U 1 V₁ = V₁ ∧ V₀ ≠ V₁) ∧
    (∀ hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |c x u| ≤ M,
      ∃ W₀ W₁ : lp (fun _ : EuclideanSpace ℝ (Fin n_x) ↦ ℝ) ⊤,
        discreteBellmanOp f c U 1 hU hc W₀ = W₀ ∧
        discreteBellmanOp f c U 1 hU hc W₁ = W₁ ∧ W₀ ≠ W₁) := by
  intro f c
  have hfun := @Dynamics.not_unique_bellmanFun_fixedPt_beta_one
    (EuclideanSpace ℝ (Fin n_x)) ↥U inferInstance hU.to_subtype
  have hop := @Dynamics.not_unique_discreteBellmanOp_fixedPt_beta_one
    (EuclideanSpace ℝ (Fin n_x)) ↥U inferInstance hU.to_subtype
  refine ⟨?_, fun hc ↦ ?_⟩
  · dsimp only
    refine ⟨?_, ?_, hfun.2.2⟩
    · funext x
      rw [discreteBellmanFun_eq_bellmanFun]
      exact congrFun hfun.1 x
    · funext x
      rw [discreteBellmanFun_eq_bellmanFun]
      exact congrFun hfun.2.1 x
  · obtain ⟨W₀, W₁, hW₀, hW₁, hne⟩ := hop (let ⟨M, hM⟩ := hc; ⟨M, fun x u ↦ hM x u.1 u.2⟩)
    exact ⟨W₀, W₁, hW₀, hW₁, hne⟩

/-! ### Non-autonomous time augmentation -/

/-- **Continuous-time non-autonomous augmentation**: admissibility of `(x, u)` for non-autonomous
`F : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)`
starting at `(0, x₀)` is equivalent to admissibility of `(x t, t)` on
`WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ)` under `Dynamics.augmentedCtsField F`. -/
theorem ctsTimeAugTraj_iff {n_x n_u : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (ctrlSet : ℝ → EuclideanSpace ℝ (Fin n_x) → Set (EuclideanSpace ℝ (Fin n_u)))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (x : ℝ → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) :
    Dynamics.IsAdmissibleCtsCtrl (Dynamics.augmentedCtsField F)
        (Dynamics.augmentedCtsCtrlSet ctrlSet)
        (WithLp.toLp 2 (x₀, (0 : ℝ))) (fun t ↦ WithLp.toLp 2 (x t, t)) u ↔
      x 0 = x₀ ∧ ContinuousOn x (Set.Ici 0) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ici 0), u t ∈ ctrlSet t (x t)) ∧
        ∀ t : ℝ, 0 ≤ t →
          IntervalIntegrable (fun s ↦ F s (x s) (u s)) volume 0 t ∧
            x t = x₀ + ∫ s in (0 : ℝ)..t, F s (x s) (u s) := by
  simpa only [zero_add] using
    Dynamics.augmentedCtsTraj_iff F ctrlSet x₀ 0 x u

/-- **Continuous-time augmented value function equivalence**: the autonomous value function on
`WithLp 2 (EuclideanSpace ℝ (Fin n_x) × ℝ)` at `(x₀, t₀)` coincides with the non-autonomous
continuous value function `Dynamics.nonautonomousCtsValueFun` at `(t₀, x₀)`. -/
theorem ctsTimeAugValueFun_eq {n_x n_u : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (C : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (ctrlSet : ℝ → EuclideanSpace ℝ (Fin n_x) → Set (EuclideanSpace ℝ (Fin n_u)))
    (lam t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    Dynamics.ctsValueFun (Dynamics.augmentedCtsField F) (Dynamics.augmentedCtsCost C)
        (Dynamics.augmentedCtsCtrlSet ctrlSet) lam (WithLp.toLp 2 (x₀, t₀)) =
      Dynamics.nonautonomousCtsValueFun F C ctrlSet lam t₀ x₀ :=
  Dynamics.augmentedCtsValueFun_eq F C ctrlSet lam t₀ x₀

/-- Time coordinate along the discrete-time augmented rollout on
`EuclideanSpace ℝ (Fin n_x) × ℝ` equals `Scheduling.gridTime t₀ h n`. -/
theorem discreteTimeAugRollout_snd {n_x n_u : ℕ} (h : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (t₀ : ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (n : ℕ) :
    (Dynamics.stateRollout (fun _ ↦ Dynamics.augmentedStep h f) (x₀, t₀) u n).2 =
      Scheduling.gridTime t₀ h n := by
  rw [Dynamics.augmentedRollout_snd, Scheduling.gridTime_def]

/-- State coordinate along the discrete-time augmented rollout on
`EuclideanSpace ℝ (Fin n_x) × ℝ` recovers the sampled non-autonomous rollout along
`Scheduling.gridTime t₀ h`. -/
theorem discreteTimeAugRollout_fst {n_x n_u : ℕ} (h : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (t₀ : ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (n : ℕ) :
    (Dynamics.stateRollout (fun _ ↦ Dynamics.augmentedStep h f) (x₀, t₀) u n).1 =
      Dynamics.stateRollout (fun k ↦ f (Scheduling.gridTime t₀ h k)) x₀ u n := by
  rw [Dynamics.augmentedRollout_fst]
  simp_rw [Scheduling.gridTime_def]

/-- **Discrete-time augmented value function equivalence**: the autonomous discrete value function
on `EuclideanSpace ℝ (Fin n_x) × ℝ` under `Dynamics.augmentedStep h` and `Dynamics.augmentedCost`
equals the sampled non-autonomous discrete value function along `Scheduling.gridTime t₀ h`. -/
theorem discreteTimeAugValueFun_eq {n_x n_u : ℕ} (h : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
      EuclideanSpace ℝ (Fin n_x))
    (c : ℝ → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (β : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (t₀ : ℝ) :
    Dynamics.discreteValueFun
        (Dynamics.augmentedStep h (fun t x (u : ↥U) ↦ f t x u.1))
        (Dynamics.augmentedCost (fun t x (u : ↥U) ↦ c t x u.1)) β (x₀, t₀) =
      Dynamics.nonautonomousDiscreteValueFun
        (fun k x (u : ↥U) ↦ f (Scheduling.gridTime t₀ h k) x u.1)
        (fun k x (u : ↥U) ↦ c (Scheduling.gridTime t₀ h k) x u.1) β x₀ := by
  rw [Dynamics.augmentedDiscreteValueFun_eq]
  simp_rw [Scheduling.gridTime_def]

end DiscreteOCP

/-! ### Relation between continuous and discrete OCPs -/

section RelationContinuousDiscrete

/-- Explicit Euler state-transition map `f(x, u) = x + h • F(x, u)` for step size `h`. -/
def eulerDynamics {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_x) :=
  x + h • F x u

/-- Curried definitional identity for `eulerDynamics`. -/
theorem eulerDynamics_def {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : ℝ) :
    eulerDynamics F h = fun x u ↦ x + h • F x u := rfl

/-- Pointwise evaluation of `eulerDynamics`. -/
@[simp, grind =]
lemma eulerDynamics_apply {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    eulerDynamics F h x u = x + h • F x u := rfl

/-- Discretized running stage cost `c(x, u) = h * C(x, u)` for step size `h`. -/
def eulerStageCost {n_x n_u : ℕ}
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  h * C x u

/-- Curried definitional identity for `eulerStageCost`. -/
theorem eulerStageCost_def {n_x n_u : ℕ}
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ) (h : ℝ) :
    eulerStageCost C h = fun x u ↦ h * C x u := rfl

/-- Pointwise evaluation of `eulerStageCost`. -/
@[simp, grind =]
lemma eulerStageCost_apply {n_x n_u : ℕ}
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    eulerStageCost C h x u = h * C x u := rfl

/-- Discrete discount factor `β = Real.exp (-lam * h)` corresponding to continuous discount rate
`lam` and step size `h`. -/
noncomputable def eulerDiscount (lam h : ℝ) : ℝ :=
  Real.exp (-lam * h)

/-- Definitional identity for `eulerDiscount`. -/
theorem eulerDiscount_def (lam h : ℝ) :
    eulerDiscount lam h = Real.exp (-lam * h) := rfl

/-- Pointwise evaluation of `eulerDiscount`. -/
@[simp, grind =]
lemma eulerDiscount_apply (lam h : ℝ) :
    eulerDiscount lam h = Real.exp (-lam * h) := rfl

/-- **Exact discounted quadrature identity** on the equidistant grid `Scheduling.gridTime 0 h n`:
`h * ∑' n, exp (-lam * t_n) * C (x n) (u n) = ∑' n, β ^ n * c (x n) (u n)` with
`β = eulerDiscount lam h` and `c = eulerStageCost C h`. -/
theorem euler_discounted_series_eq {n_x n_u : ℕ}
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (lam h : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n_x))
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    h * ∑' n : ℕ, Real.exp (-lam * Scheduling.gridTime 0 h n) * C (x n) (u n) =
      ∑' n : ℕ, (eulerDiscount lam h) ^ n * eulerStageCost C h (x n) (u n) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Scheduling.gridTime_def, zero_add, eulerDiscount_apply, eulerStageCost_apply,
    ← Real.exp_nat_mul]
  have hexp : -lam * ((n : ℝ) * h) = (n : ℝ) * (-lam * h) := by ring
  rw [hexp]
  ring

/-- Recovery of `discreteOCPObjective` from the equidistant Euler quadrature sum
along `Dynamics.stateRollout (fun _ ↦ eulerDynamics F h) x₀ u`. -/
theorem euler_discreteOCPObjective_eq {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (C : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ)
    (lam h : ℝ) (x₀ : EuclideanSpace ℝ (Fin n_x)) (u : ℕ → EuclideanSpace ℝ (Fin n_u)) :
    h * ∑' n : ℕ, Real.exp (-lam * Scheduling.gridTime 0 h n) *
        C (Dynamics.stateRollout (fun _ ↦ eulerDynamics F h) x₀ u n) (u n) =
      discreteOCPObjective (eulerDynamics F h) (eulerStageCost C h) (eulerDiscount lam h)
        x₀ u := by
  rw [euler_discounted_series_eq C lam h _ u, discreteOCPObjective_apply,
    Dynamics.discountedCost_apply]

/-- **Euler finite-difference quotient**: for `h ≠ 0`, `h⁻¹ • (eulerDynamics F h x u - x) = F x u`.
-/
theorem eulerDynamics_finDiff {n_x n_u : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    {h : ℝ} (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) :
    h⁻¹ • (eulerDynamics F h x u - x) = F x u := by
  rw [eulerDynamics_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh, one_smul]

/-- **Discount range**: for `lam ≥ 0` and `h > 0`, `0 < eulerDiscount lam h ≤ 1`. -/
theorem eulerDiscount_mem_Ioc {lam h : ℝ} (hlam : 0 ≤ lam) (hh : 0 < h) :
    0 < eulerDiscount lam h ∧ eulerDiscount lam h ≤ 1 := by
  rw [eulerDiscount_apply]
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  nlinarith

/-- **Strict contraction discount**: for `lam > 0` and `h > 0`, `eulerDiscount lam h < 1`. -/
theorem eulerDiscount_lt_one {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h) :
    eulerDiscount lam h < 1 := by
  rw [eulerDiscount_apply, Real.exp_lt_one_iff]
  nlinarith

end RelationContinuousDiscrete

/-! ### Non-vacuity witness (`optimalControlHJB_witness`) -/

section Witness

private lemma witness_quad_bd (r : ℝ) (hr : 0 ≤ r) :
    r / (1 + r) ^ 2 ≤ 1 / 4 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (r - 1)]

private lemma witness_hasGradientAt_W (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2))
      ((2 / (1 + ‖x‖ ^ 2) ^ 2) • x) x := by
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    have hg₀ := TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2)) 2 0 x
    exact hg₀.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hφ : HasDerivAt (fun r : ℝ ↦ r / (1 + r)) (1 / (1 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) := by
    have hq := (hasDerivAt_id (‖x‖ ^ 2)).div ((hasDerivAt_id (‖x‖ ^ 2)).const_add 1) hden
    refine hq.congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hden]
    ring
  have hcomp := hφ.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) hg
  rw [smul_smul, show (1 / (1 + ‖x‖ ^ 2) ^ 2) * 2 = 2 / (1 + ‖x‖ ^ 2) ^ 2 by ring] at hcomp
  exact hcomp

private lemma witness_contDiff_W :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.toContinuousLinearMap
  have hsq : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =
        fun y ↦ (p 0 y) ^ 2 + (p 1 y) ^ 2 := by
      ext y
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [p, sq]
    rw [heq]
    exact ((p 0).contDiff.pow 2).add ((p 1).contDiff.pow 2)
  exact hsq.div (contDiff_const.add hsq) fun y ↦ by positivity

private lemma witness_inner_b (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, WithLp.toLp 2 ![1, 0]⟫_ℝ = x 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma witness_uLaw_norm_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 ![-x 0 / (1 + ‖x‖ ^ 2) ^ 2]‖ ≤ 1 := by
  have hnorm : ‖WithLp.toLp 2 ![-x 0 / (1 + ‖x‖ ^ 2) ^ 2]‖ = |x 0| / (1 + ‖x‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Matrix.cons_val_zero, Real.norm_eq_abs, abs_div, abs_neg, abs_pow,
      abs_of_pos (by positivity : 0 < 1 + ‖x‖ ^ 2)]
    exact Real.sqrt_sq (by positivity)
  rw [hnorm, div_le_one (by positivity)]
  have hx0 : |x 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have h1 : ‖x‖ ≤ (1 + ‖x‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have h2 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  nlinarith [norm_nonneg x]

private lemma witness_cost_nonneg_le_three (x : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    0 ≤ (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 +
        (x 0 / (1 + ‖x‖ ^ 2) ^ 2) ^ 2 + (u 0) ^ 2) ∧
      (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 +
        (x 0 / (1 + ‖x‖ ^ 2) ^ 2) ^ 2 + (u 0) ^ 2) ≤ 3 := by
  have h1 : 0 ≤ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by positivity
  have h1' : ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2 : 0 ≤ 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 := by positivity
  have h2' : 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 ≤ 1 / 2 := by
    rw [mul_div_assoc]
    linarith [witness_quad_bd (‖x‖ ^ 2) (sq_nonneg _)]
  have h3 : 0 ≤ (x 0 / (1 + ‖x‖ ^ 2) ^ 2) ^ 2 := sq_nonneg _
  have h3' : (x 0 / (1 + ‖x‖ ^ 2) ^ 2) ^ 2 ≤ 1 / 4 := by
    have hx0 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hsq0 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := calc
      (x 0) ^ 2 = |x 0| ^ 2 := (sq_abs _).symm
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx0 2
    have hq : (x 0 / (1 + ‖x‖ ^ 2) ^ 2) ^ 2 ≤ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 4 := by
      rw [div_pow, show ((1 + ‖x‖ ^ 2) ^ 2) ^ 2 = (1 + ‖x‖ ^ 2) ^ 4 by ring]
      exact div_le_div_of_nonneg_right hsq0 (by positivity)
    have h4 : (1 + ‖x‖ ^ 2) ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ 4 :=
      pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖] : 1 ≤ 1 + ‖x‖ ^ 2) (by norm_num : 2 ≤ 4)
    have h5 : ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 4 ≤ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h4
    exact hq.trans (h5.trans (witness_quad_bd (‖x‖ ^ 2) (sq_nonneg _)))
  have h4 : 0 ≤ (u 0) ^ 2 := sq_nonneg _
  have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hu0_norm : |u 0| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
  have hu0 : |u 0| ≤ 1 := hu0_norm.trans hu1
  have h4' : (u 0) ^ 2 ≤ 1 := calc
    (u 0) ^ 2 = |u 0| ^ 2 := (sq_abs _).symm
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu0 2
    _ = 1 := one_pow 2
  exact ⟨by linarith, by linarith⟩

/-- **Concrete joint non-vacuity witness** instantiating Sections 2.1–2.3 simultaneously on
`EuclideanSpace ℝ (Fin 2)` (state space) and `EuclideanSpace ℝ (Fin 1)` (control space) with
compact control set `U = Metric.closedBall 0 1`, non-constant value function
`W x = ‖x‖^2 / (1 + ‖x‖^2)`, non-constant feedback law
`u_law x = WithLp.toLp 2 ![-x 0 / (1 + ‖x‖^2)^2]`, optimal trajectory
`x_star t = exp (-t) • WithLp.toLp 2 ![0, 1]`, and Euler discretization at step `h = Real.log 2`
giving discount factor `β = 1 / 2`. -/
theorem optimalControlHJB_witness :
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ -x + (u 0) • b
    let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)
    let C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x u ↦
      W x + 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2 + (x 0 / (1 + ‖x‖ ^ 2) ^ 2) ^ 2 + (u 0) ^ 2
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let u_law : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![-x 0 / (1 + ‖x‖ ^ 2) ^ 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • x₀
    let u_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let h : ℝ := Real.log 2
    W 0 = 0 ∧ W x₀ = 1 / 2 ∧
    u_law 0 = 0 ∧ u_law b ≠ 0 ∧
    (∀ y, 1 * W y + sSup { r | ∃ u ∈ U, r = -⟪∇ W y, F y u⟫_ℝ - C y u } = 0) ∧
    (∀ y, IsFeedbackLawAt F C U W y (u_law y)) ∧
    Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) 1 x₀ x_star u_star ∧
    ctsOCPObjective C 1 x_star u_star = 1 / 2 ∧
    ctsOCPValueFun F C U 1 x₀ = 1 / 2 ∧
    (∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) 1 x₀ x u →
      ctsOCPObjective C 1 x_star u_star ≤ ctsOCPObjective C 1 x u) ∧
    0 < h ∧ eulerDiscount 1 h = 1 / 2 ∧
    (∃ (hU : U.Nonempty) (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |eulerStageCost C h x u| ≤ M),
      ContractingWith (1 / 2 : ℝ≥0)
        (discreteBellmanOp (eulerDynamics F h) (eulerStageCost C h) U (eulerDiscount 1 h) hU hc)) ∧
    (∀ x, discreteOCPValueFun (eulerDynamics F h) (eulerStageCost C h) U (eulerDiscount 1 h) x =
      sInf { v | ∃ u ∈ U, v = eulerStageCost C h x u +
        eulerDiscount 1 h * discreteOCPValueFun (eulerDynamics F h) (eulerStageCost C h)
          U (eulerDiscount 1 h) (eulerDynamics F h x u) }) ∧
    (∀ (hU : U.Nonempty) (hc : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |eulerStageCost C h x u| ≤ M)
      (V₀ : lp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ℝ) ⊤),
      ∃ V_star : lp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ℝ) ⊤,
        (∀ x, V_star x = discreteOCPValueFun (eulerDynamics F h) (eulerStageCost C h) U
          (eulerDiscount 1 h) x) ∧
        Tendsto (fun m ↦ discreteBellmanIter (eulerDynamics F h) (eulerStageCost C h) U
          (eulerDiscount 1 h) hU hc V₀ m) atTop (𝓝 V_star)) ∧
    h⁻¹ • (eulerDynamics F h x₀ 0 - x₀) = F x₀ 0 := by
  intro b F W C U u_law x₀ x_star u_star h
  have hW0 : W 0 = 0 := by simp [W]
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₀, Fin.sum_univ_two]
  have hWx₀ : W x₀ = 1 / 2 := by
    dsimp only [W]
    rw [hx₀_norm]
    norm_num
  have huLaw0 : u_law 0 = 0 := by
    ext i
    fin_cases i
    simp [u_law]
  have huLawb : u_law b ≠ 0 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    have hb_norm : ‖b‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [b, Fin.sum_univ_two]
    simp only [u_law, b, hb_norm, PiLp.zero_apply] at h0
    norm_num at h0
  have hHam_eq : ∀ y u,
      ⟪∇ W y, F y u⟫_ℝ + C y u = W y + (u 0 - (-y 0 / (1 + ‖y‖ ^ 2) ^ 2)) ^ 2 := by
    intro y u
    have hgy : ∇ W y = (2 / (1 + ‖y‖ ^ 2) ^ 2) • y := (witness_hasGradientAt_W y).gradient
    rw [hgy]
    dsimp only [F, C]
    rw [inner_add_right, real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_smul_right, witness_inner_b]
    ring
  have huLaw_mem : ∀ y, u_law y ∈ U := fun y ↦ by
    simpa [U, Metric.mem_closedBall, dist_zero_right, u_law] using witness_uLaw_norm_le y
  have hfb : ∀ y, IsFeedbackLawAt F C U W y (u_law y) := fun y ↦ by
    refine ⟨huLaw_mem y, fun u _ ↦ ?_⟩
    change ⟪∇ W y, F y (u_law y)⟫_ℝ + C y (u_law y) ≤ ⟪∇ W y, F y u⟫_ℝ + C y u
    rw [hHam_eq y (u_law y), hHam_eq y u]
    have hzero : u_law y 0 - (-y 0 / (1 + ‖y‖ ^ 2) ^ 2) = 0 := by
      simp [u_law]
    rw [hzero, sq, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hHJB : ∀ y, 1 * W y + sSup { r | ∃ u ∈ U, r = -⟪∇ W y, F y u⟫_ℝ - C y u } = 0 := by
    intro y
    have hne : { r | ∃ u ∈ U, r = -⟪∇ W y, F y u⟫_ℝ - C y u }.Nonempty :=
      ⟨_, u_law y, huLaw_mem y, rfl⟩
    have hbdd : BddAbove { r | ∃ u ∈ U, r = -⟪∇ W y, F y u⟫_ℝ - C y u } := by
      refine ⟨-W y, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      have hmin := hHam_eq y u
      linarith [sq_nonneg (u 0 - (-y 0 / (1 + ‖y‖ ^ 2) ^ 2))]
    have hsup : sSup { r | ∃ u ∈ U, r = -⟪∇ W y, F y u⟫_ℝ - C y u } = -W y := by
      refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ⟨u_law y, huLaw_mem y, ?_⟩)
      · rintro _ ⟨u, _, rfl⟩
        have hmin := hHam_eq y u
        linarith [sq_nonneg (u 0 - (-y 0 / (1 + ‖y‖ ^ 2) ^ 2))]
      · have hmin := hHam_eq y (u_law y)
        have hzero : u_law y 0 - (-y 0 / (1 + ‖y‖ ^ 2) ^ 2) = 0 := by
          simp [u_law]
        rw [hzero] at hmin
        linarith
    linarith
  have hstar_adm : Dynamics.IsAdmissibleCtsCtrl F (fun _ ↦ U) x₀ x_star u_star := by
    refine ⟨by simp [x_star],
      ((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn,
      Eventually.of_forall fun _ ↦ Metric.mem_closedBall_self zero_le_one, fun t ht ↦ ?_⟩
    have hcontF : Continuous (fun s ↦ F (x_star s) (u_star s)) := by
      have heq : (fun s ↦ F (x_star s) (u_star s)) = fun s ↦ -x_star s := by
        ext s i
        simp [F, u_star]
      rw [heq]
      exact ((Real.continuous_exp.comp continuous_neg).smul continuous_const).neg
    have hi : IntervalIntegrable (fun s ↦ F (x_star s) (u_star s)) volume 0 t :=
      hcontF.intervalIntegrable 0 t
    refine ⟨hi, ?_⟩
    have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt x_star (F (x_star s) (u_star s)) s := fun s _ ↦ by
      have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      have hd := hd_exp.smul_const x₀
      refine hd.congr_deriv ?_
      ext i
      simp [F, x_star, u_star]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
    simp only [x_star, neg_zero, Real.exp_zero, one_smul] at hftc ⊢
    rw [hftc, add_sub_cancel]
  have hstar_fin : Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) 1 x₀ x_star u_star := by
    refine ⟨hstar_adm, ?_⟩
    have hdom : IntegrableOn (fun t : ℝ ↦ (3 : ℝ) * Real.exp (-1 * t)) (Set.Ioi 0) volume := by
      exact (exp_neg_integrableOn_Ioi 0 zero_lt_one).const_mul 3
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-1 * t) * C (x_star t) (u_star t))
        (volume.restrict (Set.Ioi 0)) := by
      have hx_cont : Continuous x_star :=
        (Real.continuous_exp.comp continuous_neg).smul continuous_const
      have hx0_cont : Continuous (fun t ↦ (x_star t) 0) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.toContinuousLinearMap).continuous.comp
            hx_cont
      have hden_ne : ∀ t, (1 + ‖x_star t‖ ^ 2) ^ 2 ≠ 0 := fun t ↦ by positivity
      have hu_cont : Continuous (fun t ↦ (u_star t) 0 ^ 2) :=
        (continuous_const (y := (0 : ℝ))).congr fun t ↦ by simp [u_star]
      have hCx : Continuous (fun t : ℝ ↦ Real.exp (-1 * t) * C (x_star t) (u_star t)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((((witness_contDiff_W.continuous.comp hx_cont).add
            ((continuous_const.mul (hx_cont.norm.pow 2)).div
              ((continuous_const.add (hx_cont.norm.pow 2)).pow 2) hden_ne)).add
            ((hx0_cont.div ((continuous_const.add (hx_cont.norm.pow 2)).pow 2) hden_ne).pow 2)).add
            hu_cont)
      exact hCx.aestronglyMeasurable.restrict
    refine Integrable.mono hdom hmeas (ae_of_all _ fun t ↦ ?_)
    have hc_bd := witness_cost_nonneg_le_three (x_star t)
      (Metric.mem_closedBall_self zero_le_one : u_star t ∈ U)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hc_bd.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (-1 * t)]
  have htrans_all : ∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      Tendsto (fun T : ℝ ↦ Real.exp (-1 * T) * W (x T)) atTop (𝓝 0) := fun x ↦ by
    have hpow : Tendsto (fun T : ℝ ↦ Real.exp (-1 * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using hpow.neg) hpow (fun T ↦ ?_) (fun T ↦ ?_)
    · have hW0' : 0 ≤ W (x T) := by dsimp only [W]; positivity
      nlinarith [Real.exp_pos (-1 * T)]
    · have hW1' : W (x T) ≤ 1 := by
        dsimp only [W]; rw [div_le_one (by positivity)]; linarith
      nlinarith [Real.exp_pos (-1 * T)]
  have hstar_law : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), u_star t = u_law (x_star t) := by
    refine Eventually.of_forall fun t ↦ ?_
    ext i
    fin_cases i
    simp [u_star, u_law, x_star, x₀]
  have hver : ∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      Dynamics.IsFiniteAdmissibleCtsCtrl F C (fun _ ↦ U) 1 x₀ x u →
      Dynamics.ctsCost C 1 x_star u_star = W x₀ ∧
        ctsOCPObjective C 1 x_star u_star ≤ ctsOCPObjective C 1 x u := fun x u hcomp ↦
    feedbackLaw_optimal_of_smooth_hjb witness_contDiff_W u_law hfb hHJB hstar_fin hstar_law
      (htrans_all x_star) hcomp (htrans_all x)
  have hcost_star : ctsOCPObjective C 1 x_star u_star = 1 / 2 := by
    rw [ctsOCPObjective_apply, (hver x_star u_star hstar_fin).1, hWx₀]
  have hval_star : ctsOCPValueFun F C U 1 x₀ = 1 / 2 := by
    rw [ctsOCPValueFun_eq_sInf]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨1 / 2, fun _ ⟨x, u, hcomp, hv⟩ ↦ ?_⟩
        ⟨x_star, u_star, hstar_fin, hcost_star.symm⟩
      rw [hv, ← hcost_star]
      exact (hver x u hcomp).2
    · refine le_csInf ⟨_, x_star, u_star, hstar_fin, rfl⟩ fun _ ⟨x, u, hcomp, hv⟩ ↦ ?_
      rw [hv, ← hcost_star]
      exact (hver x u hcomp).2
  have hh_pos : 0 < h := Real.log_pos (by norm_num)
  have hdisc_eq : eulerDiscount 1 h = 1 / 2 := by
    rw [eulerDiscount_apply, neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hU_ne : U.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hc_bd : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |eulerStageCost C h x u| ≤ M := by
    refine ⟨3 * h, fun x u hu ↦ ?_⟩
    have hc3 := witness_cost_nonneg_le_three x hu
    rw [eulerStageCost_apply, abs_mul, abs_of_pos hh_pos, abs_of_nonneg hc3.1]
    nlinarith
  have hβ0 : 0 ≤ eulerDiscount 1 h := (eulerDiscount_mem_Ioc zero_le_one hh_pos).1.le
  have hβ1 : eulerDiscount 1 h < 1 := eulerDiscount_lt_one zero_lt_one hh_pos
  have hcw : ContractingWith (1 / 2 : ℝ≥0)
      (discreteBellmanOp (eulerDynamics F h) (eulerStageCost C h) U (eulerDiscount 1 h)
        hU_ne hc_bd) := by
    have hcw' := discreteBellmanOp_contracting (eulerDynamics F h) (eulerStageCost C h) U
      hβ0 hβ1 hU_ne hc_bd
    have hcoe : (⟨eulerDiscount 1 h, hβ0⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) := by
      ext; exact hdisc_eq
    rwa [hcoe] at hcw'
  have hbell : ∀ x,
      discreteOCPValueFun (eulerDynamics F h) (eulerStageCost C h) U (eulerDiscount 1 h) x =
        sInf { v | ∃ u ∈ U, v = eulerStageCost C h x u +
          eulerDiscount 1 h * discreteOCPValueFun (eulerDynamics F h) (eulerStageCost C h)
            U (eulerDiscount 1 h) (eulerDynamics F h x u) } :=
    discreteOCPValueFun_eq_bellman hβ0 hβ1 hU_ne hc_bd.choose_spec
  have hiter : ∀ (hU' : U.Nonempty) (hc' : ∃ M : ℝ, ∀ x, ∀ u ∈ U, |eulerStageCost C h x u| ≤ M)
      (V₀ : lp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ℝ) ⊤),
      ∃ V_star : lp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ℝ) ⊤,
        (∀ x, V_star x = discreteOCPValueFun (eulerDynamics F h) (eulerStageCost C h) U
          (eulerDiscount 1 h) x) ∧
        Tendsto (fun m ↦ discreteBellmanIter (eulerDynamics F h) (eulerStageCost C h) U
          (eulerDiscount 1 h) hU' hc' V₀ m) atTop (𝓝 V_star) := fun hU' hc' V₀ ↦ by
    obtain ⟨V_star, hVs, -, ht⟩ :=
      tendsto_discreteBellmanIter (eulerDynamics F h) (eulerStageCost C h) U hβ0 hβ1 hU' hc' V₀
    exact ⟨V_star, hVs, ht⟩
  have hfinDiff : h⁻¹ • (eulerDynamics F h x₀ 0 - x₀) = F x₀ 0 :=
    eulerDynamics_finDiff F hh_pos.ne' x₀ 0
  exact ⟨hW0, hWx₀, huLaw0, huLawb, hHJB, hfb, hstar_fin, hcost_star, hval_star,
    fun x u hcomp ↦ (hver x u hcomp).2, hh_pos, hdisc_eq, ⟨hU_ne, hc_bd, hcw⟩, hbell, hiter,
    hfinDiff⟩

end Witness

end Papers.arxiv_2303_03351

