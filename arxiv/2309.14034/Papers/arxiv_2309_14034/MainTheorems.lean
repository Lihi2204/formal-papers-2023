module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v2),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.DantzigInvariant
public import Papers.arxiv_2309_14034.SimplexConnection

/-!
# Exponential Lower Bounds for Bland, Dantzig, Largest Increase, Combined Rules, and Simplex

This module proves the main results of Disser and Mosis (`arXiv:2309.14034v2`, Sections 1 and 4)
by verifying the repaired pivot-rule reduction (`SatisfiesRepairedPRConditions`) for Bland's rule,
Dantzig's rule, the Largest Increase rule, and arbitrary combinations of them on `dantzigMDP`, and
transferring the combined exponential lower bound to standard-form linear programming via
`SimplexConnection`, all under standard Lean axioms.

## Main declarations

* `bland_satisfiesRepairedPRConditions`, `bland_exp_on_D`: Proposition `\label{Bland exp on D}`.
* `dantzigProbWeights`, `dantzigProbWeights_spec`, `dantzigProbWeights_rc_gt_of_vertexOrder_lt`,
  `dantzig_satisfiesRepairedPRConditions`, `dantzig_exp_on_D`: Theorem `\label{Dantzig exp on D}`.
* `largestIncrease_satisfiesRepairedPRConditions`, `largestIncrease_exp_on_D`: Theorem
  `\label{LI exp on D}`.
* `combined_refine_satisfiesRepairedPRConditions`, `combined_satisfiesRepairedPRConditions`.
* `unified_worst_case_mdp`: Theorem 1.
* `combined_pivot_exp_mdp`: Corollary 2.
* `simplex_combined_exp_on_L`: Corollary 3.

## Source correspondence

* `main_arXiv.tex`:
  * Proposition `\label{Bland exp on D}` (lines 1776–1794),
  * Theorem `\label{Dantzig exp on D}` (lines 1798–1845),
  * Theorem `\label{LI exp on D}` (lines 1871–1892),
  * Theorem 1 `\label{thm:main}` (lines 117–119, 1894),
  * Corollary 2 `\label{cor:comb}` (lines 124–126, 1895–1896),
  * Corollary 3 `\label{cor:main}` (lines 132–134, 1896–1897).

## Formalization Notes

None (uses the repaired reduction `repaired_pr_conditions` from `DantzigInvariant.lean`).
-/

public section

namespace Papers.arxiv_2309_14034

open LinearProgramming
open scoped BigOperators

/-! ### Part 1: Common Quasi-Twin Step Helpers -/

section CommonHelpers

private lemma isWeakUnichain_of_mem_blandFullTrace {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hmem : π ∈ blandFullTrace n hn) :
    (blandMDP n hn).IsWeakUnichain π :=
  ((blandMDP n hn).policyIteration_visits_weakUnichain_and_optimal (pi0_isWeakUnichain n hn)
    ⟨optBlandPolicy n hn, optBlandPolicy_isWeakUnichain n hn, optBlandPolicy_isOptimalPolicy n hn⟩
    (blandFullTrace_isPIRun n hn)).1 π hmem

private lemma blandOrder_le_of_isBlandStep {n : ℕ} {hn : 1 ≤ n}
    {π π' : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π)
    (hbl : (blandMDP n hn).IsBlandStep (blandOrder n hn) π π') {e : BlandNonSinkEdge n hn}
    (happ : π' = (blandMDP n hn).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst)
    {e' : BlandNonSinkEdge n hn}
    (himp' : (blandMDP n hn).IsImprovingSwitch π e'.src (Sum.inl e'.dst)) :
    blandOrder n hn e.1 ≤ blandOrder n hn e'.1 ∧
      blandVertexOrder n e.src ≤ blandVertexOrder n e'.src := by
  let B := blandMDP n hn
  obtain ⟨u, v, himp_uv, happ_uv, hmin⟩ := (B.isBlandStep_iff _ _ _).mp hbl
  have hu : u = e.src := by
    by_contra hne
    have h1 : π' u = π u := by rw [happ, MDP.applySwitch_apply, ite_eq_right hne]
    have h2 : π' u = v := by rw [happ_uv, MDP.applySwitch_apply, ite_eq_left rfl]
    exact not_isImprovingSwitch_of_active hwu (h1.symm.trans h2) himp_uv
  subst hu
  have hv : v = Sum.inl e.dst := by
    have h1 : π' e.src = v := by rw [happ_uv, MDP.applySwitch_apply, ite_eq_left rfl]
    have h2 : π' e.src = Sum.inl e.dst := by rw [happ, MDP.applySwitch_apply, ite_eq_left rfl]
    exact h1.symm.trans h2
  subst hv
  have hord : blandOrder n hn e.1 ≤ blandOrder n hn e'.1 := by
    have h1 := hmin e'.src (Sum.inl e'.dst) himp'
    have heq1 : (⟨(e.src, Sum.inl e.dst), himp_uv.mem_agentEdges⟩ : B.AgentEdge) = e.1 :=
      Subtype.ext (Prod.ext e.src_def e.sum_inl_dst)
    have heq2 : (⟨(e'.src, Sum.inl e'.dst), himp'.mem_agentEdges⟩ : B.AgentEdge) = e'.1 :=
      Subtype.ext (Prod.ext e'.src_def e'.sum_inl_dst)
    rwa [heq1, heq2] at h1
  refine ⟨hord, ?_⟩
  have hle := blandVertexOrder_le_of_blandOrder_le hord
  simpa only [← BlandNonSinkEdge.src_def] using hle

private lemma eq_applySwitch_args_of_isImprovingSwitch {n : ℕ} {hn : 1 ≤ n}
    {p : BlandVertex n → ℝ} {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ : Policy (dantzigMDP n hn p hp)} (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ)
    {u₀ u₁ : DantzigAgentVertex n hn} {v₀ v₁ : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn}
    {h₀ : (u₀, v₀) ∈ (dantzigMDP n hn p hp).agentEdges}
    {h₁ : (u₁, v₁) ∈ (dantzigMDP n hn p hp).agentEdges}
    (himp₀ : (dantzigMDP n hn p hp).IsImprovingSwitch σ u₀ v₀)
    (heq : (dantzigMDP n hn p hp).applySwitch σ u₀ v₀ h₀ =
      (dantzigMDP n hn p hp).applySwitch σ u₁ v₁ h₁) :
    u₀ = u₁ ∧ v₀ = v₁ := by
  have hu : u₀ = u₁ := by
    by_contra hne
    have h1 : (dantzigMDP n hn p hp).applySwitch σ u₀ v₀ h₀ u₀ = v₀ := by
      rw [MDP.applySwitch_apply, ite_eq_left rfl]
    have h2 : (dantzigMDP n hn p hp).applySwitch σ u₁ v₁ h₁ u₀ = σ u₀ := by
      rw [MDP.applySwitch_apply, ite_eq_right hne]
    exact dantzig_not_isImprovingSwitch_of_active hσ ((congrFun (congrArg Policy.toFun heq) u₀).symm
      |>.trans h1 |>.symm.trans h2).symm himp₀
  subst hu
  have hv : v₀ = v₁ := by
    have h1 : (dantzigMDP n hn p hp).applySwitch σ u₀ v₀ h₀ u₀ = v₀ := by
      rw [MDP.applySwitch_apply, ite_eq_left rfl]
    have h2 : (dantzigMDP n hn p hp).applySwitch σ u₀ v₁ h₁ u₀ = v₁ := by
      rw [MDP.applySwitch_apply, ite_eq_left rfl]
    exact h1.symm.trans ((congrFun (congrArg Policy.toFun heq) u₀).trans h2)
  exact ⟨rfl, hv⟩

private lemma sigma_half_props {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    {π : Policy (blandMDP n hn)} (hπ : (blandMDP n hn).IsWeakUnichain π)
    (hqt : IsQuasiTwin σ π) {e : BlandNonSinkEdge n hn}
    (himp : (blandMDP n hn).IsImprovingSwitch π e.src (Sum.inl e.dst)) :
    let G := dantzigMDP n hn p hp
    let σ_half := G.applySwitch σ (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
    ProjectsTo σ_half π ∧
    G.IsWeakUnichain σ_half ∧
    σ_half (.x e) = Sum.inr e ∧
    G.IsImprovingSwitch σ_half (.base e.src) (Sum.inl (.x e)) ∧
    ∀ {u v}, G.IsImprovingSwitch σ_half u v →
      (∃ e_p : BlandNonSinkEdge n hn, u = .x e_p ∧ v = Sum.inl (.base e_p.src)) ∨
      (u = .base e.src ∧ v = Sum.inl (.x e)) ∨
      (∃ e' : BlandNonSinkEdge n hn, e' ≠ e ∧ u = .x e' ∧ v = Sum.inr e' ∧
        σ_half (.x e') = Sum.inl (.base e'.src) ∧
        (blandMDP n hn).IsImprovingSwitch π e'.src (Sum.inl e'.dst)) := by
  dsimp only; let G := dantzigMDP n hn p hp
  let σ_half := G.applySwitch σ (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
  have hqt' := (isQuasiTwin_def _ _).mp hqt
  have hne_act : ∀ (w : BlandVertex n) (hw : w ≠ .s), activeNonSinkEdge π hw ≠ e := by
    intro w hw h
    have hsrc : w = e.src := (activeNonSinkEdge_src π hw).symm.trans
      (congrArg BlandNonSinkEdge.src h)
    subst hsrc
    have hact : π e.src = Sum.inl e.dst := ((activeNonSinkEdge_eq_iff π hw e).mp h).2
    exact not_isImprovingSwitch_of_active hπ hact himp
  have hproj_half : ProjectsTo σ_half π :=
    projectsTo_applySwitch_x hqt'.1 (xToY_mem_agentEdges e) hne_act
  have hwu_half : G.IsWeakUnichain σ_half := projectsTo_isWeakUnichain hπ hproj_half
  have hx_e : σ_half (.x e) = Sum.inr e := by simp [σ_half]
  have himp_base : G.IsImprovingSwitch σ_half (.base e.src) (Sum.inl (.x e)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨baseToX_mem_agentEdges e, ?_⟩
    rw [projectsTo_rc_baseToX hπ hproj_half e hx_e]
    exact mul_pos (hp e.src e.src_ne_s).1 himp.reducedCost_pos
  refine ⟨hproj_half, hwu_half, hx_e, himp_base, fun {u v} himp_uv ↦ ?_⟩
  cases u with
  | z ez =>
    have hz := (mem_agentEdges_z_iff ez v).mp himp_uv.mem_agentEdges
    exact absurd himp_uv (dantzig_not_isImprovingSwitch_of_active hwu_half
      (((mem_agentEdges_z_iff ez (σ_half (.z ez))).mp
        (σ_half.mem_agentEdges (.z ez))).trans hz.symm))
  | base w =>
    by_cases hws : w = .s
    · subst hws; exact absurd himp_uv (G.not_isImprovingSwitch_sink hwu_half
        (isSink_dantzigMDP n hn p hp) v)
    · obtain ⟨e', hes, rfl⟩ := (mem_agentEdges_base_iff hws v).mp himp_uv.mem_agentEdges
      by_cases heq : e' = e
      · subst heq; exact Or.inr (Or.inl ⟨congrArg DantzigAgentVertex.base hes.symm, rfl⟩)
      · have hσe' : σ_half (.x e') = σ (.x e') := by simp [σ_half, heq]
        rcases (mem_agentEdges_x_iff e' (σ (.x e'))).mp (σ.mem_agentEdges (.x e')) with hx | hy
        · have hbell := (G.satisfiesBellman_policyValue hwu_half).agent_eq (.x e')
          rw [hσe', hx, reward_x_eq_zero, zero_add, hes] at hbell
          have hrc := himp_uv.reducedCost_pos
          rw [MDP.reducedCost_def, reward_base_eq_zero, zero_add, hbell] at hrc; linarith
        · exfalso; rcases hqt'.2 e' hy with hact | himp_x
          · have hproj_w := ((projectsTo_def _ _).mp hproj_half e'.src e'.src_ne_s).1
            rw [← hact, hes] at hproj_w
            exact dantzig_not_isImprovingSwitch_of_active hwu_half hproj_w himp_uv
          · have hneg := ((projectsTo_isImp_xToBase_iff hπ hqt'.1 e').mp himp_x).2
            have hrc := projectsTo_rc_baseToX hπ hproj_half e' (hσe'.trans hy)
            have hpos := himp_uv.reducedCost_pos; rw [← hes] at hpos
            nlinarith [(hp e'.src e'.src_ne_s).1]
  | x e' =>
    rcases (mem_agentEdges_x_iff e' v).mp himp_uv.mem_agentEdges with rfl | rfl
    · exact Or.inl ⟨e', rfl, rfl⟩
    · by_cases heq : e' = e
      · subst heq; exact absurd himp_uv (dantzig_not_isImprovingSwitch_of_active hwu_half hx_e)
      · rcases (mem_agentEdges_x_iff e' (σ_half (.x e'))).mp
            (σ_half.mem_agentEdges (.x e')) with hx | hy
        · have hrc := himp_uv.reducedCost_pos
          rw [projectsTo_rc_xToY hπ hproj_half e' hx] at hrc
          have hb_pos : 0 < (blandMDP n hn).reducedCost π e'.src (Sum.inl e'.dst) :=
            (mul_pos_iff_of_pos_left (hp e'.src e'.src_ne_s).1).mp hrc
          exact Or.inr (Or.inr ⟨e', heq, rfl, rfl, hx,
            ((blandMDP n hn).isImprovingSwitch_iff _ _ _).mpr
              ⟨e'.mem_agentEdges_src_dst, hb_pos⟩⟩)
        · exact absurd himp_uv (dantzig_not_isImprovingSwitch_of_active hwu_half hy)

end CommonHelpers

/-! ### Part 2: Bland's Pivot Rule on `dantzigMDP` -/

section BlandOnDantzig

/-- Bland's pivot rule with `dantzigOrder` satisfies `SatisfiesRepairedPRConditions` on
`dantzigMDP n hn p hp` for every valid probability assignment `p`. -/
theorem bland_satisfiesRepairedPRConditions (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    SatisfiesRepairedPRConditions n hn p hp
      ((dantzigMDP n hn p hp).IsBlandStep (dantzigOrder n hn p hp)) := by
  let G := dantzigMDP n hn p hp; let B := blandMDP n hn
  rw [satisfiesRepairedPRConditions_def]; refine ⟨?_, ?_⟩
  · intro π π' e hmem hbl happ himp σ hqt
    have hπ := isWeakUnichain_of_mem_blandFullTrace hmem
    have hproj := ((isQuasiTwin_def _ _).mp hqt).1
    have hwu_σ := projectsTo_isWeakUnichain hπ hproj
    refine ⟨fun σ' _ hstep ↦ ?_, fun _ σ' _ hstep ↦ ?_⟩
    · obtain ⟨u, v, himp_uv, rfl, hmin⟩ := (G.isBlandStep_iff _ _ _).mp hstep
      rcases isQuasiTwin_improving_cases hπ hqt himp_uv with
        ⟨e_p, rfl, rfl⟩ | ⟨e', rfl, rfl, himp_b⟩
      · exact Or.inl ⟨e_p, himp_uv, rfl⟩
      · have himp_xe := (isQuasiTwin_x_eq_base_of_improving hπ hqt himp).2
        have hord_d : dantzigOrder n hn p hp (xToYEdge e') ≤
            dantzigOrder n hn p hp (xToYEdge e) := by
          have h1 : (⟨(.x e', Sum.inr e'), himp_uv.mem_agentEdges⟩ : G.AgentEdge) =
              xToYEdge e' := Subtype.ext (xToYEdge_val e').symm
          have h2 : (⟨(.x e, Sum.inr e), himp_xe.mem_agentEdges⟩ : G.AgentEdge) =
              xToYEdge e := Subtype.ext (xToYEdge_val e).symm
          have hmin' := hmin (.x e) (Sum.inr e) himp_xe
          rwa [h1, h2] at hmin'
        have hlt_b := (blandOrder_le_of_isBlandStep hπ hbl happ himp_b).1
        have hord_b : blandOrder n hn e'.1 ≤ blandOrder n hn e.1 := by
          simp only [dantzigOrder_xToYEdge] at hord_d; omega
        have hee' : e' = e := Subtype.ext (blandOrder_injective n hn (le_antisymm hord_b hlt_b))
        subst hee'; exact Or.inr rfl
    · obtain ⟨hproj_half, hwu_half, _, himp_base, hcases⟩ := sigma_half_props hπ hqt himp
      obtain ⟨u, v, himp_uv, rfl, hmin⟩ := (G.isBlandStep_iff _ _ _).mp hstep
      rcases hcases himp_uv with
        ⟨e_p, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e', hne, rfl, rfl, _, himp_b⟩
      · exact Or.inl ⟨e_p, himp_uv, rfl⟩
      · exact Or.inr rfl
      · exfalso
        have hord_d : dantzigOrder n hn p hp (xToYEdge e') ≤
            dantzigOrder n hn p hp (baseToXEdge e) := by
          have h1 : (⟨(.x e', Sum.inr e'), himp_uv.mem_agentEdges⟩ : G.AgentEdge) =
              xToYEdge e' := Subtype.ext (xToYEdge_val e').symm
          have h2 : (⟨(.base e.src, Sum.inl (.x e)), himp_base.mem_agentEdges⟩ : G.AgentEdge) =
              baseToXEdge e := Subtype.ext (baseToXEdge_val e).symm
          have hmin' := hmin (.base e.src) (Sum.inl (.x e)) himp_base
          rwa [h1, h2] at hmin'
        have hbl_lt : blandOrder n hn e.1 < blandOrder n hn e'.1 :=
          lt_of_le_of_ne (blandOrder_le_of_isBlandStep hπ hbl happ himp_b).1
            fun h ↦ hne (Subtype.ext (blandOrder_injective n hn h).symm)
        have hlt := (dantzigOrder_xToY_lt_xToY_iff (p := p) (hp := hp) e e').mpr hbl_lt
        have hlt2 := dantzigOrder_baseToX_lt_of_xToY_lt (p := p) (hp := hp) e
          (fun h ↦ by
            have := congrArg (fun a : G.AgentEdge ↦ a.1) h
            simp [xToYEdge_val, baseToXEdge_val] at this)
          hlt
        omega
  · intro σ hwu_σ _ σ' e_u _ hstep happ_u himp_u e_v himp_v
    obtain ⟨u, v, himp_uv, happ_uv, hmin⟩ := (G.isBlandStep_iff _ _ _).mp hstep
    have happ' : G.applySwitch σ u v himp_uv.mem_agentEdges =
        G.applySwitch σ (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u) :=
      happ_uv.symm.trans happ_u
    obtain ⟨rfl, rfl⟩ := eq_applySwitch_args_of_isImprovingSwitch hwu_σ himp_uv happ'
    have hord : dantzigOrder n hn p hp (xToYEdge e_u) ≤
        dantzigOrder n hn p hp (xToBaseEdge e_v) := by
      have h1 : (⟨(.x e_u, Sum.inr e_u), himp_uv.mem_agentEdges⟩ : G.AgentEdge) =
          xToYEdge e_u := Subtype.ext (xToYEdge_val e_u).symm
      have h2 : (⟨(.x e_v, Sum.inl (.base e_v.src)), himp_v.mem_agentEdges⟩ : G.AgentEdge) =
          xToBaseEdge e_v := Subtype.ext (xToBaseEdge_val e_v).symm
      have hmin' := hmin (.x e_v) (Sum.inl (.base e_v.src)) himp_v
      rwa [h1, h2] at hmin'
    have hlt := dantzigOrder_xToBase_lt_xToY (p := p) (hp := hp) e_v e_u
    omega

/-- **Proposition `\label{Bland exp on D}` (`main_arXiv.tex:1776-1794`)**: for any valid
probability assignment `p`, starting from `twinPolicy π₀` on `dantzigMDP n hn p hp`, Bland's pivot
rule with `dantzigOrder` admits a terminating PolicyIteration run performing at least `3 * 2 ^ n`
switches, and every terminating run performs exactly `3 * (blandFullSwitches n hn).length` (`≥ 3 *
2 ^ n`) improving switches. -/
theorem bland_exp_on_D (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    let G := dantzigMDP n hn p hp
    let π₀' := twinPolicy (p := p) (hp := hp) (canonicalPolicy n hn 0 (by positivity))
    G.IsWeakUnichain π₀' ∧
      (∃ trace : List (Policy G),
        G.IsPIRun (G.IsBlandStep (dantzigOrder n hn p hp)) π₀' trace ∧
        trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧
        3 * 2 ^ n ≤ trace.length - 1) ∧
      (∀ trace : List (Policy G),
        G.IsPIRun (G.IsBlandStep (dantzigOrder n hn p hp)) π₀' trace →
        trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧
        3 * 2 ^ n ≤ trace.length - 1) := by
  let G := dantzigMDP n hn p hp
  let π₀' := twinPolicy (p := p) (hp := hp) (canonicalPolicy n hn 0 (by positivity))
  have hwu0 : G.IsWeakUnichain π₀' := twinPolicy_isWeakUnichain (pi0_isWeakUnichain n hn)
  have hpr := bland_satisfiesRepairedPRConditions n hn p hp
  obtain ⟨trace, hrun⟩ := G.exists_isPIRun
    (fun _ hex ↦ G.exists_isBlandStep (dantzigOrder n hn p hp) hex)
    (exists_weakUnichain_optimal_dantzigMDP n hn p hp) π₀' hwu0
  have hlen := repaired_pr_conditions hpr hrun
  exact ⟨hwu0, ⟨trace, hrun, hlen⟩, fun _ h ↦ repaired_pr_conditions hpr h⟩

end BlandOnDantzig

/-! ### Part 3: Exponentially Decreasing Probabilities and Reduced-Cost Separation -/

section ProbabilityWeights

/-- Exponentially decreasing probability weights `p_v = 2 ^ (-N_V(v) * (n + 5))` used for Dantzig
and Largest Increase in Section 4 (`main_arXiv.tex:1799, 1872`). -/
noncomputable def dantzigProbWeights (n : ℕ) (v : BlandVertex n) : ℝ :=
  (2 : ℝ) ^ (-(((blandVertexOrder n v * (n + 5) : ℕ) : ℤ)))

theorem dantzigProbWeights_def (n : ℕ) (v : BlandVertex n) :
    dantzigProbWeights n v = (2 : ℝ) ^ (-(((blandVertexOrder n v * (n + 5) : ℕ) : ℤ))) := by rfl

@[simp, grind =]
theorem dantzigProbWeights_apply (n : ℕ) (v : BlandVertex n) :
    dantzigProbWeights n v = (2 : ℝ) ^ (-(((blandVertexOrder n v * (n + 5) : ℕ) : ℤ))) := by rfl

/-- Positivity and `[0, 1]` normalization for `dantzigProbWeights n`. -/
theorem dantzigProbWeights_spec (n : ℕ) :
    ∀ v : BlandVertex n, v ≠ .s → 0 < dantzigProbWeights n v ∧ dantzigProbWeights n v ≤ 1 := by
  intro v _; rw [dantzigProbWeights_apply]; refine ⟨by positivity, ?_⟩
  have hle : -(((blandVertexOrder n v * (n + 5) : ℕ) : ℤ)) ≤ 0 := by omega
  simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle

/-- With `dantzigProbWeights n`, any improving switch belonging to an earlier vertex `v` in
`blandVertexOrder` strictly dominates any improving switch belonging to a later vertex `u` under
every weak unichain policy with nonnegative base values (`main_arXiv.tex:1807-1810`). -/
theorem dantzigProbWeights_rc_gt_of_vertexOrder_lt (n : ℕ) (hn : 1 ≤ n)
    {σ : Policy (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n))}
    (hσ : (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)).IsWeakUnichain σ)
    (hnonneg : ∀ w : BlandVertex n, 0 ≤
      (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)).policyValue σ
        (Sum.inl (.base w)))
    {v u : BlandVertex n} (hlt : blandVertexOrder n v < blandVertexOrder n u)
    {a_v a_u : (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)).AgentEdge}
    (hb_v : belongsTo v a_v) (himp_v : (dantzigMDP n hn (dantzigProbWeights n)
      (dantzigProbWeights_spec n)).IsImprovingSwitch σ a_v.1.1 a_v.1.2)
    (hb_u : belongsTo u a_u) (himp_u : (dantzigMDP n hn (dantzigProbWeights n)
      (dantzigProbWeights_spec n)).IsImprovingSwitch σ a_u.1.1 a_u.1.2) :
    (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)).reducedCost
        σ a_u.1.1 a_u.1.2 <
      (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)).reducedCost
        σ a_v.1.1 a_v.1.2 := by
  have hbd_v := (reducedCost_bounded_in_D hσ hnonneg hb_v himp_v).1
  have hbd_u := (reducedCost_bounded_in_D hσ hnonneg hb_u himp_u).2
  have hgap : dantzigProbWeights n u * (2 : ℝ) ^ (n + 2) <
      dantzigProbWeights n v * (1 / 4) := by
    rw [dantzigProbWeights_apply, dantzigProbWeights_apply,
      show (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ ((n + 2 : ℕ) : ℤ) by norm_cast,
      show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    refine zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) ?_
    have hmul : blandVertexOrder n v * (n + 5) + (n + 5) ≤ blandVertexOrder n u * (n + 5) := by
      have h1 : blandVertexOrder n v + 1 ≤ blandVertexOrder n u := by omega
      calc blandVertexOrder n v * (n + 5) + (n + 5)
          = (blandVertexOrder n v + 1) * (n + 5) := by ring
        _ ≤ blandVertexOrder n u * (n + 5) := Nat.mul_le_mul_right _ h1
    omega
  linarith

private lemma rc_strict_max_at_blandEdge {n : ℕ} {hn : 1 ≤ n}
    {π π' : Policy (blandMDP n hn)} (hmem : π ∈ blandFullTrace n hn)
    (hbl : (blandMDP n hn).IsBlandStep (blandOrder n hn) π π') {e : BlandNonSinkEdge n hn}
    (happ : π' = (blandMDP n hn).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst)
    (himp : (blandMDP n hn).IsImprovingSwitch π e.src (Sum.inl e.dst))
    {e' : BlandNonSinkEdge n hn} (hne : e' ≠ e)
    (himp' : (blandMDP n hn).IsImprovingSwitch π e'.src (Sum.inl e'.dst)) :
    dantzigProbWeights n e'.src * (blandMDP n hn).reducedCost π e'.src (Sum.inl e'.dst) <
      dantzigProbWeights n e.src * (blandMDP n hn).reducedCost π e.src (Sum.inl e.dst) := by
  let B := blandMDP n hn
  let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  let σ := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n) π
  have hwu := isWeakUnichain_of_mem_blandFullTrace hmem
  obtain ⟨hord_le, hv_le⟩ := blandOrder_le_of_isBlandStep hwu hbl happ himp'
  rcases eq_or_lt_of_le hv_le with hveq | hvlt
  · have hsrc : e'.src = e.src := (blandVertexOrder_injective n hveq).symm
    cases hs : e.src with
    | s => exact absurd hs e.src_ne_s
    | d => rw [hs] at himp; exact absurd himp (not_isImprovingSwitch_d_or_s hwu _).1
    | t =>
      exfalso
      have he1 := e.mem_agentEdges_src_dst; rw [hs] at he1
      obtain ⟨i, hi⟩ := (mem_agentEdges_t_iff (Sum.inl e.dst)).mp he1
      have he2 := e'.mem_agentEdges_src_dst; rw [hsrc, hs] at he2
      obtain ⟨j, hj⟩ := (mem_agentEdges_t_iff (Sum.inl e'.dst)).mp he2
      have himp1 : B.IsImprovingSwitch π .t (Sum.inl (.a i)) := by rw [← hi, ← hs]; exact himp
      have himp2 : B.IsImprovingSwitch π .t (Sum.inl (.a j)) := by
        rw [← hj, ← hs, ← hsrc]; exact himp'
      have hij := obs_only_one_travel_improving n hn hmem himp1 himp2
      exact hne ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨hsrc, Sum.inl.inj (by rw [hj, ← hij, ← hi])⟩)
    | b i =>
      exfalso
      have he1 := e.mem_agentEdges_src_dst; rw [hs] at he1
      have he2 := e'.mem_agentEdges_src_dst; rw [hsrc, hs] at he2
      have himp1 : B.IsImprovingSwitch π (.b i) (Sum.inl e.dst) := hs ▸ himp
      have himp2 : B.IsImprovingSwitch π (.b i) (Sum.inl e'.dst) := (hsrc.trans hs) ▸ himp'
      have hact := (mem_agentEdges_b_iff i (π (.b i))).mp (π.mem_agentEdges (.b i))
      rcases (mem_agentEdges_b_iff i (Sum.inl e.dst)).mp he1 with h1 | h1 <;>
        rcases (mem_agentEdges_b_iff i (Sum.inl e'.dst)).mp he2 with h2 | h2
      · exact hne ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨hsrc, Sum.inl.inj (h2.trans h1.symm)⟩)
      · rcases hact with ha | ha
        · exact not_isImprovingSwitch_of_active hwu (ha.trans h1.symm) himp1
        · exact not_isImprovingSwitch_of_active hwu (ha.trans h2.symm) himp2
      · rcases hact with ha | ha
        · exact not_isImprovingSwitch_of_active hwu (ha.trans h2.symm) himp2
        · exact not_isImprovingSwitch_of_active hwu (ha.trans h1.symm) himp1
      · exact hne ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨hsrc, Sum.inl.inj (h2.trans h1.symm)⟩)
    | a i =>
      obtain ⟨l₁, l₂, hsp, rfl⟩ := split_blandFullSwitches_of_mem_isBlandStep hmem hbl happ
      have hobs := obs_red_costs_in_ai n hn hsp
      have he1 := e.mem_agentEdges_src_dst; rw [hs] at he1
      have he2 := e'.mem_agentEdges_src_dst; rw [hsrc, hs] at he2
      have hp_pos : 0 < dantzigProbWeights n e.src := (dantzigProbWeights_spec n e.src e.src_ne_s).1
      rw [hsrc, hs]; refine mul_lt_mul_of_pos_left ?_ (hs ▸ hp_pos)
      rcases (mem_agentEdges_a_iff i (Sum.inl e.dst)).mp he1 with h1 | h1 | h1
      · have hed : e.1 = enterEdge (hn := hn) i := Subtype.ext (by
          rw [enterEdge_val]
          exact Prod.ext (by rw [← e.src_def, hs]) (by rw [← e.sum_inl_dst, h1]))
        obtain ⟨hlt_sk, hlt_bd⟩ := hobs.2 i hed
        rcases (mem_agentEdges_a_iff i (Sum.inl e'.dst)).mp he2 with h2 | h2 | h2
        · exact absurd ((BlandNonSinkEdge.eq_iff _ _).mpr
            ⟨hsrc, Sum.inl.inj (h2.trans h1.symm)⟩) hne
        · rw [Sum.inl.inj h2, Sum.inl.inj h1]; exact hlt_sk
        · rw [Sum.inl.inj h2, Sum.inl.inj h1]; exact hlt_bd
      · have hed : e.1 = skipEdge (hn := hn) i := Subtype.ext (by
          rw [skipEdge_val]; exact Prod.ext (by rw [← e.src_def, hs]) (by rw [← e.sum_inl_dst, h1]))
        have hlt_bd := hobs.1 i hed
        rcases (mem_agentEdges_a_iff i (Sum.inl e'.dst)).mp he2 with h2 | h2 | h2
        · exfalso
          have he'd : e'.1 = enterEdge (hn := hn) i := Subtype.ext (by
            rw [enterEdge_val]
            exact Prod.ext (by rw [← e'.src_def, hsrc, hs]) (by rw [← e'.sum_inl_dst, h2]))
          rw [hed, he'd, blandOrder_skipEdge, blandOrder_enterEdge] at hord_le; omega
        · exact absurd ((BlandNonSinkEdge.eq_iff _ _).mpr
            ⟨hsrc, Sum.inl.inj (h2.trans h1.symm)⟩) hne
        · rw [Sum.inl.inj h2, Sum.inl.inj h1]; exact hlt_bd
      · exfalso
        have hed : e.1 = boardEdge (hn := hn) i := Subtype.ext (by
          rw [boardEdge_val]
          exact Prod.ext (by rw [← e.src_def, hs]) (by rw [← e.sum_inl_dst, h1]))
        rcases (mem_agentEdges_a_iff i (Sum.inl e'.dst)).mp he2 with h2 | h2 | h2
        · have he'd : e'.1 = enterEdge (hn := hn) i := Subtype.ext (by
            rw [enterEdge_val]
            exact Prod.ext (by rw [← e'.src_def, hsrc, hs]) (by rw [← e'.sum_inl_dst, h2]))
          rw [hed, he'd, blandOrder_boardEdge, blandOrder_enterEdge] at hord_le; omega
        · have he'd : e'.1 = skipEdge (hn := hn) i := Subtype.ext (by
            rw [skipEdge_val]
            exact Prod.ext (by rw [← e'.src_def, hsrc, hs]) (by rw [← e'.sum_inl_dst, h2]))
          rw [hed, he'd, blandOrder_boardEdge, blandOrder_skipEdge] at hord_le; omega
        · exact hne ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨hsrc, Sum.inl.inj (h2.trans h1.symm)⟩)
  · let pw := dantzigProbWeights n; let hpw := dantzigProbWeights_spec n
    have he_imp : G.IsImprovingSwitch σ (xToYEdge (p := pw) (hp := hpw) e).1.1
        (xToYEdge (p := pw) (hp := hpw) e).1.2 := by
      rw [xToYEdge_val (p := pw) (hp := hpw)]
      exact (isImprovingSwitch_twinPolicy_xy_iff (p := pw) (hp := hpw) hwu e).mpr himp
    have he'_imp : G.IsImprovingSwitch σ (xToYEdge (p := pw) (hp := hpw) e').1.1
        (xToYEdge (p := pw) (hp := hpw) e').1.2 := by
      rw [xToYEdge_val (p := pw) (hp := hpw)]
      exact (isImprovingSwitch_twinPolicy_xy_iff (p := pw) (hp := hpw) hwu e').mpr himp'
    have hlt_gt := dantzigProbWeights_rc_gt_of_vertexOrder_lt n hn
      (twinPolicy_isWeakUnichain hwu)
      (fun w ↦ by
        rw [twinPolicy_policyValue_base]; exact policyValue_mem_blandFullTrace_nonneg hmem _)
      hvlt (belongsTo_xToYEdge e) he_imp (belongsTo_xToYEdge e') he'_imp
    rw [xToYEdge_val (p := pw) (hp := hpw), xToYEdge_val (p := pw) (hp := hpw),
      reducedCost_twinPolicy_xy hwu e, reducedCost_twinPolicy_xy hwu e'] at hlt_gt
    exact hlt_gt

end ProbabilityWeights

/-! ### Part 4: Dantzig's Pivot Rule on `dantzigMDP` -/

section DantzigOnDantzig

/-- Dantzig's pivot rule satisfies `SatisfiesRepairedPRConditions` on `dantzigMDP` with
`dantzigProbWeights n`. -/
theorem dantzig_satisfiesRepairedPRConditions (n : ℕ) (hn : 1 ≤ n) :
    SatisfiesRepairedPRConditions n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
      (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)).IsDantzigStep := by
  let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  rw [satisfiesRepairedPRConditions_def]; refine ⟨?_, ?_⟩
  · intro π π' e hmem hbl happ himp σ hqt
    have hπ := isWeakUnichain_of_mem_blandFullTrace hmem
    refine ⟨fun σ' _ hstep ↦ ?_, fun _ σ' _ hstep ↦ ?_⟩
    · obtain ⟨u, v, himp_uv, rfl, hmax⟩ := (G.isDantzigStep_iff _ _).mp hstep
      rcases isQuasiTwin_improving_cases hπ hqt himp_uv with
        ⟨e_p, rfl, rfl⟩ | ⟨e', rfl, rfl, himp_b⟩
      · exact Or.inl ⟨e_p, himp_uv, rfl⟩
      · obtain ⟨hx_e, himp_xe⟩ := isQuasiTwin_x_eq_base_of_improving hπ hqt himp
        have hx_e' : σ (.x e') = Sum.inl (.base e'.src) :=
          (isQuasiTwin_x_eq_base_of_improving hπ hqt himp_b).1
        have hle := hmax (.x e) (Sum.inr e) himp_xe
        have hproj := ((isQuasiTwin_def _ _).mp hqt).1
        rw [projectsTo_rc_xToY hπ hproj e hx_e, projectsTo_rc_xToY hπ hproj e' hx_e'] at hle
        have hee' : e' = e := by
          by_contra hne
          exact absurd hle (not_le_of_gt (rc_strict_max_at_blandEdge hmem hbl happ himp hne himp_b))
        subst hee'; exact Or.inr rfl
    · obtain ⟨hproj_half, _, _, himp_base, hcases⟩ := sigma_half_props hπ hqt himp
      obtain ⟨u, v, himp_uv, rfl, hmax⟩ := (G.isDantzigStep_iff _ _).mp hstep
      rcases hcases himp_uv with
        ⟨e_p, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e', hne, rfl, rfl, hxe', himp_b⟩
      · exact Or.inl ⟨e_p, himp_uv, rfl⟩
      · exact Or.inr rfl
      · exfalso
        have hle := hmax (.base e.src) (Sum.inl (.x e)) himp_base
        have hxe_half : (G.applySwitch σ (.x e) (Sum.inr e) (xToY_mem_agentEdges e)) (.x e) =
            Sum.inr e := by simp
        rw [projectsTo_rc_baseToX hπ hproj_half e hxe_half,
          projectsTo_rc_xToY hπ hproj_half e' hxe'] at hle
        exact absurd hle (not_le_of_gt (rc_strict_max_at_blandEdge hmem hbl happ himp hne himp_b))
  · intro σ hwu_σ hnn_σ σ' e_u _ hstep happ_u himp_u e_v himp_v
    obtain ⟨u, v, himp_uv, happ_uv, hmax⟩ := (G.isDantzigStep_iff _ _).mp hstep
    have happ' : G.applySwitch σ u v himp_uv.mem_agentEdges =
        G.applySwitch σ (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u) :=
      happ_uv.symm.trans happ_u
    obtain ⟨rfl, rfl⟩ := eq_applySwitch_args_of_isImprovingSwitch hwu_σ himp_uv happ'
    have hle := hmax (.x e_v) (Sum.inl (.base e_v.src)) himp_v
    by_contra hlt; push Not at hlt
    let pw := dantzigProbWeights n; let hpw := dantzigProbWeights_spec n
    let ev := xToBaseEdge (p := pw) (hp := hpw) e_v
    let eu := xToYEdge (p := pw) (hp := hpw) e_u
    have himp_v' : G.IsImprovingSwitch σ ev.1.1 ev.1.2 := by
      dsimp only [ev]; rw [xToBaseEdge_val (p := pw) (hp := hpw)]; exact himp_v
    have himp_u' : G.IsImprovingSwitch σ eu.1.1 eu.1.2 := by
      dsimp only [eu]; rw [xToYEdge_val (p := pw) (hp := hpw)]; exact himp_u
    have hgt := dantzigProbWeights_rc_gt_of_vertexOrder_lt n hn hwu_σ hnn_σ hlt
      (belongsTo_xToBaseEdge e_v) himp_v' (belongsTo_xToYEdge e_u) himp_u'
    rw [xToBaseEdge_val (p := pw) (hp := hpw), xToYEdge_val (p := pw) (hp := hpw)] at hgt
    linarith

/-- **Theorem `\label{Dantzig exp on D}` (`main_arXiv.tex:1798-1845`)**: with weights
`p_v = 2 ^ (-N_V(v) * (n + 5))` starting from `twinPolicy π₀` on `dantzigMDP`, Dantzig's pivot
rule admits a terminating PolicyIteration run and every terminating run performs exactly
`3 * (blandFullSwitches n hn).length` (`≥ 3 * 2 ^ n`) improving switches. -/
theorem dantzig_exp_on_D (n : ℕ) (hn : 1 ≤ n) :
    let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
    let π₀' := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n)
      (canonicalPolicy n hn 0 (by positivity))
    G.IsWeakUnichain π₀' ∧
      (∃ trace : List (Policy G),
        G.IsPIRun G.IsDantzigStep π₀' trace ∧
        trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧
        3 * 2 ^ n ≤ trace.length - 1) ∧
      (∀ trace : List (Policy G),
        G.IsPIRun G.IsDantzigStep π₀' trace →
        trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧
        3 * 2 ^ n ≤ trace.length - 1) := by
  let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  let π₀' := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n)
    (canonicalPolicy n hn 0 (by positivity))
  have hwu0 : G.IsWeakUnichain π₀' := twinPolicy_isWeakUnichain (pi0_isWeakUnichain n hn)
  have hpr := dantzig_satisfiesRepairedPRConditions n hn
  obtain ⟨trace, hrun⟩ := G.exists_isPIRun (fun _ hex ↦ G.exists_isDantzigStep hex)
    (exists_weakUnichain_optimal_dantzigMDP n hn _ _) π₀' hwu0
  exact ⟨hwu0, ⟨trace, hrun, repaired_pr_conditions hpr hrun⟩,
    fun _ h ↦ repaired_pr_conditions hpr h⟩

end DantzigOnDantzig

/-! ### Part 5: Largest Increase Pivot Rule on `dantzigMDP` -/

section LargestIncreaseOnDantzig

/-- The Largest Increase pivot rule satisfies `SatisfiesRepairedPRConditions` on `dantzigMDP` with
`dantzigProbWeights n`. -/
theorem largestIncrease_satisfiesRepairedPRConditions (n : ℕ) (hn : 1 ≤ n) :
    SatisfiesRepairedPRConditions n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
      (dantzigMDP n hn (dantzigProbWeights n)
        (dantzigProbWeights_spec n)).IsLargestIncreaseStep := by
  let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  have hex_opt := exists_weakUnichain_optimal_dantzigMDP n hn
    (dantzigProbWeights n) (dantzigProbWeights_spec n)
  rw [satisfiesRepairedPRConditions_def]; refine ⟨?_, ?_⟩
  · intro π π' e hmem hbl happ himp σ hqt
    have hπ := isWeakUnichain_of_mem_blandFullTrace hmem
    have hproj := ((isQuasiTwin_def _ _).mp hqt).1
    have hwu_σ := projectsTo_isWeakUnichain hπ hproj
    refine ⟨fun σ' _ hstep ↦ ?_, fun _ σ' _ hstep ↦ ?_⟩
    · obtain ⟨u, v, himp_uv, rfl, hmax⟩ := (G.isLargestIncreaseStep_iff _ _).mp hstep
      rcases isQuasiTwin_improving_cases hπ hqt himp_uv with
        ⟨e_p, rfl, rfl⟩ | ⟨e', rfl, rfl, himp_b⟩
      · exact Or.inl ⟨e_p, himp_uv, rfl⟩
      · obtain ⟨hx_e, himp_xe⟩ := isQuasiTwin_x_eq_base_of_improving hπ hqt himp
        have hx_e' : σ (.x e') = Sum.inl (.base e'.src) :=
          (isQuasiTwin_x_eq_base_of_improving hπ hqt himp_b).1
        have hwu1 := G.isWeakUnichain_applySwitch_of_exists_optimal hwu_σ hex_opt himp_xe
        have hwu2 := G.isWeakUnichain_applySwitch_of_exists_optimal hwu_σ hex_opt himp_uv
        have hle_sum := hmax (.x e) (Sum.inr e) himp_xe
        have heq1 := sum_policyValue_sub_eq_reducedCost_x hwu_σ himp_xe hwu1
        have heq2 := sum_policyValue_sub_eq_reducedCost_x hwu_σ himp_uv hwu2
        have hle_rc : G.reducedCost σ (.x e) (Sum.inr e) ≤
            G.reducedCost σ (.x e') (Sum.inr e') := by linarith
        rw [projectsTo_rc_xToY hπ hproj e hx_e, projectsTo_rc_xToY hπ hproj e' hx_e'] at hle_rc
        have hee' : e' = e := by
          by_contra hne
          exact absurd hle_rc (not_le_of_gt
            (rc_strict_max_at_blandEdge hmem hbl happ himp hne himp_b))
        subst hee'; exact Or.inr rfl
    · obtain ⟨hproj_half, hwu_half, hxe_half, himp_base, hcases⟩ := sigma_half_props hπ hqt himp
      obtain ⟨u, v, himp_uv, rfl, hmax⟩ := (G.isLargestIncreaseStep_iff _ _).mp hstep
      rcases hcases himp_uv with
        ⟨e_p, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e', hne, rfl, rfl, hxe', himp_b⟩
      · exact Or.inl ⟨e_p, himp_uv, rfl⟩
      · exact Or.inr rfl
      · exfalso
        have hwu1 := G.isWeakUnichain_applySwitch_of_exists_optimal hwu_half hex_opt himp_base
        have hwu2 := G.isWeakUnichain_applySwitch_of_exists_optimal hwu_half hex_opt himp_uv
        have hle_sum := hmax (.base e.src) (Sum.inl (.x e)) himp_base
        have hlb := G.reducedCost_le_sum_policyValue_sub hwu_half himp_base hwu1
        have heq2 := sum_policyValue_sub_eq_reducedCost_x hwu_half himp_uv hwu2
        let σ_half := G.applySwitch σ (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
        have hle_rc : G.reducedCost σ_half (.base e.src) (Sum.inl (.x e)) ≤
            G.reducedCost σ_half (.x e') (Sum.inr e') := by linarith
        rw [projectsTo_rc_baseToX hπ hproj_half e hxe_half,
          projectsTo_rc_xToY hπ hproj_half e' hxe'] at hle_rc
        exact absurd hle_rc (not_le_of_gt
          (rc_strict_max_at_blandEdge hmem hbl happ himp hne himp_b))
  · intro σ hwu_σ hnn_σ σ' e_u _ hstep happ_u himp_u e_v himp_v
    obtain ⟨u, v, himp_uv, happ_uv, hmax⟩ := (G.isLargestIncreaseStep_iff _ _).mp hstep
    have happ' : G.applySwitch σ u v himp_uv.mem_agentEdges =
        G.applySwitch σ (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u) :=
      happ_uv.symm.trans happ_u
    obtain ⟨rfl, rfl⟩ := eq_applySwitch_args_of_isImprovingSwitch hwu_σ himp_uv happ'
    have hwu_u := G.isWeakUnichain_applySwitch_of_exists_optimal hwu_σ hex_opt himp_uv
    have hwu_v := G.isWeakUnichain_applySwitch_of_exists_optimal hwu_σ hex_opt himp_v
    have hle_sum := hmax (.x e_v) (Sum.inl (.base e_v.src)) himp_v
    rw [happ_uv] at hle_sum
    have heq_u := sum_policyValue_sub_eq_reducedCost_x hwu_σ himp_uv hwu_u
    have heq_v := sum_policyValue_sub_eq_reducedCost_x hwu_σ himp_v hwu_v
    have hle_rc : G.reducedCost σ (.x e_v) (Sum.inl (.base e_v.src)) ≤
        G.reducedCost σ (.x e_u) (Sum.inr e_u) := by linarith
    by_contra hlt; push Not at hlt
    let pw := dantzigProbWeights n; let hpw := dantzigProbWeights_spec n
    let ev := xToBaseEdge (p := pw) (hp := hpw) e_v
    let eu := xToYEdge (p := pw) (hp := hpw) e_u
    have himp_v' : G.IsImprovingSwitch σ ev.1.1 ev.1.2 := by
      dsimp only [ev]; rw [xToBaseEdge_val (p := pw) (hp := hpw)]; exact himp_v
    have himp_u' : G.IsImprovingSwitch σ eu.1.1 eu.1.2 := by
      dsimp only [eu]; rw [xToYEdge_val (p := pw) (hp := hpw)]; exact himp_uv
    have hgt := dantzigProbWeights_rc_gt_of_vertexOrder_lt n hn hwu_σ hnn_σ hlt
      (belongsTo_xToBaseEdge e_v) himp_v' (belongsTo_xToYEdge e_u) himp_u'
    rw [xToBaseEdge_val (p := pw) (hp := hpw), xToYEdge_val (p := pw) (hp := hpw)] at hgt
    linarith

/-- **Theorem `\label{LI exp on D}` (`main_arXiv.tex:1871-1892`)**: with weights
`p_v = 2 ^ (-N_V(v) * (n + 5))` starting from `twinPolicy π₀` on `dantzigMDP`, the Largest
Increase rule admits a terminating PolicyIteration run and every terminating run performs
`3 * (blandFullSwitches n hn).length` (`≥ 3 * 2 ^ n`) improving switches. -/
theorem largestIncrease_exp_on_D (n : ℕ) (hn : 1 ≤ n) :
    let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
    let π₀' := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n)
      (canonicalPolicy n hn 0 (by positivity))
    G.IsWeakUnichain π₀' ∧
      (∃ trace : List (Policy G),
        G.IsPIRun G.IsLargestIncreaseStep π₀' trace ∧
        trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧
        3 * 2 ^ n ≤ trace.length - 1) ∧
      (∀ trace : List (Policy G),
        G.IsPIRun G.IsLargestIncreaseStep π₀' trace →
        trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧
        3 * 2 ^ n ≤ trace.length - 1) := by
  let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  let π₀' := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n)
    (canonicalPolicy n hn 0 (by positivity))
  have hwu0 : G.IsWeakUnichain π₀' := twinPolicy_isWeakUnichain (pi0_isWeakUnichain n hn)
  have hpr := largestIncrease_satisfiesRepairedPRConditions n hn
  obtain ⟨trace, hrun⟩ := G.exists_isPIRun (fun _ hex ↦ G.exists_isLargestIncreaseStep hex)
    (exists_weakUnichain_optimal_dantzigMDP n hn _ _) π₀' hwu0
  exact ⟨hwu0, ⟨trace, hrun, repaired_pr_conditions hpr hrun⟩,
    fun _ h ↦ repaired_pr_conditions hpr h⟩

end LargestIncreaseOnDantzig

/-! ### Part 6: Combined Pivot Rules, Theorem 1, Corollary 2, and Corollary 3 -/

section MainTheorems

/-- Any PolicyIteration step relation refining `G.IsCombinedStep (dantzigOrder ...)` satisfies
`SatisfiesRepairedPRConditions` on `dantzigMDP` with `dantzigProbWeights n`. -/
theorem combined_refine_satisfiesRepairedPRConditions (n : ℕ) (hn : 1 ≤ n)
    {step : Policy (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)) →
      Policy (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)) → Prop}
    (href : ∀ σ σ', step σ σ' →
      (dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)).IsCombinedStep
        (dantzigOrder n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)) σ σ') :
    SatisfiesRepairedPRConditions n hn (dantzigProbWeights n) (dantzigProbWeights_spec n) step := by
  have hb := bland_satisfiesRepairedPRConditions n hn (dantzigProbWeights n)
    (dantzigProbWeights_spec n)
  have hd := dantzig_satisfiesRepairedPRConditions n hn
  have hl := largestIncrease_satisfiesRepairedPRConditions n hn
  rw [satisfiesRepairedPRConditions_def] at hb hd hl ⊢
  refine ⟨fun π π' e hmem hbl happ himp σ hqt ↦ ⟨fun σ' hpi hst ↦ ?_, fun hlt σ' hpi hst ↦ ?_⟩,
      fun σ hwu hnn σ' e_u hpi hst happ_u himp_u e_v himp_v ↦ ?_⟩
  · rcases ((dantzigMDP n hn _ _).isCombinedStep_iff _ _ _).mp (href σ σ' hst) with h | h | h
    · exact (hb.1 π π' e hmem hbl happ himp σ hqt).1 σ' hpi h
    · exact (hd.1 π π' e hmem hbl happ himp σ hqt).1 σ' hpi h
    · exact (hl.1 π π' e hmem hbl happ himp σ hqt).1 σ' hpi h
  · rcases ((dantzigMDP n hn _ _).isCombinedStep_iff _ _ _).mp (href _ σ' hst) with h | h | h
    · exact (hb.1 π π' e hmem hbl happ himp σ hqt).2 hlt σ' hpi h
    · exact (hd.1 π π' e hmem hbl happ himp σ hqt).2 hlt σ' hpi h
    · exact (hl.1 π π' e hmem hbl happ himp σ hqt).2 hlt σ' hpi h
  · rcases ((dantzigMDP n hn _ _).isCombinedStep_iff _ _ _).mp (href σ σ' hst) with h | h | h
    · exact hb.2 σ hwu hnn σ' e_u hpi h happ_u himp_u e_v himp_v
    · exact hd.2 σ hwu hnn σ' e_u hpi h happ_u himp_u e_v himp_v
    · exact hl.2 σ hwu hnn σ' e_u hpi h happ_u himp_u e_v himp_v

/-- `G.IsCombinedStep (dantzigOrder ...)` satisfies `SatisfiesRepairedPRConditions` on
`dantzigMDP` with `dantzigProbWeights n`. -/
theorem combined_satisfiesRepairedPRConditions (n : ℕ) (hn : 1 ≤ n) :
    SatisfiesRepairedPRConditions n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
      ((dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)).IsCombinedStep
        (dantzigOrder n hn (dantzigProbWeights n) (dantzigProbWeights_spec n))) :=
  combined_refine_satisfiesRepairedPRConditions n hn fun _ _ h ↦ h

/-- **Theorem 1 (`\label{thm:main}`, `main_arXiv.tex:117-119, 1894`)**: for every `n ≥ 1`,
`dantzigMDP n hn (dantzigProbWeights n) _` has linear size (`14n + 5` agent vertices, `6n + 1`
randomization vertices, `24n + 5` agent edges, `≤ 12n + 2` randomization edges) and weak unichain
initial policy `π₀'` such that policy iteration executes `3 * (blandFullSwitches n hn).length`
(`≥ 3 * 2 ^ n`) improving switches with Bland's rule, Dantzig's rule, and Largest Increase. -/
theorem unified_worst_case_mdp (n : ℕ) (hn : 1 ≤ n) :
    let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
    let π₀' := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n)
      (canonicalPolicy n hn 0 (by positivity))
    Fintype.card (DantzigAgentVertex n hn) = 14 * n + 5 ∧
    Fintype.card (DantzigRandVertex n hn) = 6 * n + 1 ∧
    Fintype.card G.AgentEdge = 24 * n + 5 ∧
    G.randEdges.card ≤ 12 * n + 2 ∧
    G.IsWeakUnichain π₀' ∧
    (∃ trB : List (Policy G),
      G.IsPIRun (G.IsBlandStep (dantzigOrder n hn _ _)) π₀' trB ∧
      3 * 2 ^ n ≤ trB.length - 1) ∧
    (∃ trD : List (Policy G), G.IsPIRun G.IsDantzigStep π₀' trD ∧ 3 * 2 ^ n ≤ trD.length - 1) ∧
    (∃ trL : List (Policy G),
      G.IsPIRun G.IsLargestIncreaseStep π₀' trL ∧ 3 * 2 ^ n ≤ trL.length - 1) ∧
    (∀ trB, G.IsPIRun (G.IsBlandStep (dantzigOrder n hn _ _)) π₀' trB →
      3 * 2 ^ n ≤ trB.length - 1) ∧
    (∀ trD, G.IsPIRun G.IsDantzigStep π₀' trD → 3 * 2 ^ n ≤ trD.length - 1) ∧
    (∀ trL, G.IsPIRun G.IsLargestIncreaseStep π₀' trL → 3 * 2 ^ n ≤ trL.length - 1) := by
  have hb := bland_exp_on_D n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  have hd := dantzig_exp_on_D n hn
  have hl := largestIncrease_exp_on_D n hn
  refine ⟨card_dantzigAgentVertex n hn, card_dantzigRandVertex n hn,
    card_agentEdges_dantzigMDP n hn _ _, card_randEdges_dantzigMDP_le n hn _ _,
    hb.1, ?_, ?_, ?_, fun tr h ↦ (hb.2.2 tr h).2, fun tr h ↦ (hd.2.2 tr h).2,
    fun tr h ↦ (hl.2.2 tr h).2⟩
  · obtain ⟨tr, hr, _, hle⟩ := hb.2.1; exact ⟨tr, hr, hle⟩
  · obtain ⟨tr, hr, _, hle⟩ := hd.2.1; exact ⟨tr, hr, hle⟩
  · obtain ⟨tr, hr, _, hle⟩ := hl.2.1; exact ⟨tr, hr, hle⟩

/-- **Corollary 2 (`\label{cor:comb}`, `main_arXiv.tex:124-126, 1895-1896`)**: every
PolicyIteration run (including any deterministic or randomized trajectory) on `dantzigMDP` starting
from `twinPolicy π₀` whose steps lie in `IsCombinedStep` executes
`3 * (blandFullSwitches n hn).length` (`≥ 3 * 2 ^ n`) improving switches, and every total
combined pivot rule admits such an exponential run. -/
theorem combined_pivot_exp_mdp (n : ℕ) (hn : 1 ≤ n) :
    let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
    let order := dantzigOrder n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
    let π₀' := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n)
      (canonicalPolicy n hn 0 (by positivity))
    (∃ trace : List (Policy G), G.IsPIRun (G.IsCombinedStep order) π₀' trace ∧
      trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧ 3 * 2 ^ n ≤ trace.length - 1) ∧
    ∀ step : Policy G → Policy G → Prop,
      (∀ σ σ', step σ σ' → G.IsCombinedStep order σ σ') →
      (∀ trace : List (Policy G), G.IsPIRun step π₀' trace →
        trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧
        3 * 2 ^ n ≤ trace.length - 1) ∧
      ((∀ σ : Policy G, (∃ u v, G.IsImprovingSwitch σ u v) →
          ∃ σ' : Policy G, G.IsPIStep σ σ' ∧ step σ σ') →
        ∃ trace : List (Policy G), G.IsPIRun step π₀' trace ∧
          trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧
          3 * 2 ^ n ≤ trace.length - 1) := by
  let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  let order := dantzigOrder n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  let π₀' := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n)
    (canonicalPolicy n hn 0 (by positivity))
  have hwu0 : G.IsWeakUnichain π₀' := twinPolicy_isWeakUnichain (pi0_isWeakUnichain n hn)
  have hopt_ex := exists_weakUnichain_optimal_dantzigMDP n hn
    (dantzigProbWeights n) (dantzigProbWeights_spec n)
  refine ⟨?_, fun step href ↦ ⟨fun trace hrun ↦ ?_, fun htot ↦ ?_⟩⟩
  · obtain ⟨trace, hrun, _, hlen⟩ := (bland_exp_on_D n hn _ _).2.1
    have hrun' : G.IsPIRun (G.IsCombinedStep order) π₀' trace := by
      obtain ⟨hne, hhd, hch, hlast⟩ := (G.isPIRun_iff _ _ _).mp hrun
      exact (G.isPIRun_iff _ _ _).mpr ⟨hne, hhd,
        hch.imp fun _ _ ⟨hpi, hbl⟩ ↦ ⟨hpi, (G.isCombinedStep_iff _ _ _).mpr (Or.inl hbl)⟩,
        hlast⟩
    exact ⟨trace, hrun', repaired_pr_conditions (combined_satisfiesRepairedPRConditions n hn) hrun'⟩
  · exact repaired_pr_conditions (combined_refine_satisfiesRepairedPRConditions n hn href) hrun
  · obtain ⟨trace, hrun⟩ := G.exists_isPIRun htot hopt_ex π₀' hwu0
    exact ⟨trace, hrun,
      repaired_pr_conditions (combined_refine_satisfiesRepairedPRConditions n hn href) hrun⟩

/-- **Corollary 3 (`\label{cor:main}`, `main_arXiv.tex:132-134, 1896-1897`)**: the LP family
`\mathcal{L}_n` associated with `dantzigMDP n hn (dantzigProbWeights n) _` via `SimplexConnection`
has linear size (`14n + 4` rows and `≤ 24n + 5` variables), all feasible bases are nondegenerate,
and every terminating simplex run from `policyBasis G (.base .s) π₀'` using any combination of
Bland's, Dantzig's, and Largest Increase simplex pivot rules performs
`3 * (blandFullSwitches n hn).length` (`≥ 3 * 2 ^ n`) pivots before reaching a primal optimal
solution. -/
theorem simplex_combined_exp_on_L (n : ℕ) (hn : 1 ≤ n) :
    let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
    let s₀ : DantzigAgentVertex n hn := .base .s
    let A := mdpMatrix G s₀
    let b := mdpRhs (DantzigAgentVertex n hn) s₀
    let c := mdpCost G s₀
    let order_lp : NonSinkEdge G s₀ → ℕ :=
      fun e ↦ dantzigOrder n hn (dantzigProbWeights n) (dantzigProbWeights_spec n) e.1
    let π₀' := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n)
      (canonicalPolicy n hn 0 (by positivity))
    let B₀ := policyBasis G s₀ π₀'
    Fintype.card (NonSinkVA (DantzigAgentVertex n hn) s₀) = 14 * n + 4 ∧
    Fintype.card (NonSinkEdge G s₀) ≤ 24 * n + 5 ∧
    IsNondegenerateBasis A b B₀ ∧
    (∀ B, IsFeasibleBasis A b B → IsNondegenerateBasis A b B) ∧
    (∃ tr : List (Finset (NonSinkEdge G s₀)),
      ∃ hne : tr ≠ [],
        IsSimplexRun A c (IsCombinedSimplexPivot A b c order_lp) B₀ tr ∧
        tr.Nodup ∧
        (∀ B ∈ tr, IsNondegenerateBasis A b B) ∧
        IsPrimalOptimal A b (-c) (basicSolution A b (tr.getLast hne)) ∧
        tr.length - 1 = 3 * (blandFullSwitches n hn).length ∧
        3 * 2 ^ n ≤ tr.length - 1) ∧
    ∀ step_lp : Finset (NonSinkEdge G s₀) → Finset (NonSinkEdge G s₀) → Prop,
      (∀ B B', step_lp B B' → IsCombinedSimplexPivot A b c order_lp B B') →
      (∀ tr : List (Finset (NonSinkEdge G s₀)), IsSimplexRun A c step_lp B₀ tr →
        ∃ hne : tr ≠ [],
          tr.Nodup ∧
          (∀ B ∈ tr, IsNondegenerateBasis A b B) ∧
          IsPrimalOptimal A b (-c) (basicSolution A b (tr.getLast hne)) ∧
          tr.length - 1 = 3 * (blandFullSwitches n hn).length ∧
          3 * 2 ^ n ≤ tr.length - 1) ∧
      ((∀ B, IsFeasibleBasis A b B → (∃ e, IsEnteringVar A c B e) → ∃ B', step_lp B B') →
        ∃ tr : List (Finset (NonSinkEdge G s₀)), ∃ hne : tr ≠ [],
          IsSimplexRun A c step_lp B₀ tr ∧
          tr.Nodup ∧
          (∀ B ∈ tr, IsNondegenerateBasis A b B) ∧
          IsPrimalOptimal A b (-c) (basicSolution A b (tr.getLast hne)) ∧
          tr.length - 1 = 3 * (blandFullSwitches n hn).length ∧
          3 * 2 ^ n ≤ tr.length - 1) := by
  let G := dantzigMDP n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  let s₀ : DantzigAgentVertex n hn := .base .s
  let A := mdpMatrix G s₀
  let b := mdpRhs (DantzigAgentVertex n hn) s₀
  let c := mdpCost G s₀
  let order := dantzigOrder n hn (dantzigProbWeights n) (dantzigProbWeights_spec n)
  let order_lp : NonSinkEdge G s₀ → ℕ := fun e ↦ order e.1
  let π₀' := twinPolicy (p := dantzigProbWeights n) (hp := dantzigProbWeights_spec n)
    (canonicalPolicy n hn 0 (by positivity))
  let B₀ := policyBasis G s₀ π₀'
  have hs : G.IsSink s₀ := isSink_dantzigMDP n hn _ _
  have hwu0 : G.IsWeakUnichain π₀' := twinPolicy_isWeakUnichain (pi0_isWeakUnichain n hn)
  have hopt_ex := exists_weakUnichain_optimal_dantzigMDP n hn
    (dantzigProbWeights n) (dantzigProbWeights_spec n)
  have hrows : Fintype.card (NonSinkVA (DantzigAgentVertex n hn) s₀) = 14 * n + 4 := by
    rw [card_nonSinkVA, card_dantzigAgentVertex]; omega
  have hcols : Fintype.card (NonSinkEdge G s₀) ≤ 24 * n + 5 :=
    (card_nonSinkEdge_le G s₀).trans (le_of_eq (card_agentEdges_dantzigMDP n hn _ _))
  refine ⟨hrows, hcols, isNondegenerateBasis_policyBasis hs hwu0,
    fun B hB ↦ isNondegenerateBasis_of_isFeasibleBasis ⟨π₀', hwu0⟩ hs hB, ?_,
    fun step_lp href ↦ ⟨fun tr hrun ↦ ?_, fun htot ↦ ?_⟩⟩
  · obtain ⟨trace, hrun_pi, hlen_eq, hlen_pow⟩ := (combined_pivot_exp_mdp n hn).1
    obtain ⟨hrun_lp, hlen_lp, hnodup, hnd, _⟩ :=
      mdp_piRun_combined_to_simplexRun hs hwu0 hopt_ex order hrun_pi
    obtain ⟨hne, _⟩ := (isSimplexRun_iff).mp hrun_lp
    have hopt_lp := hrun_lp.isPrimalOptimal_neg_getLast hne
      (hnd _ (List.getLast_mem hne)).isFeasibleBasis
    exact ⟨trace.map (policyBasis G s₀), hne, hrun_lp, hnodup, hnd, hopt_lp,
      by rw [hlen_lp, hlen_eq], by rw [hlen_lp]; exact hlen_pow⟩
  · have href_pi : ∀ π : Policy G, G.IsWeakUnichain π → ∀ B' : Finset (NonSinkEdge G s₀),
        step_lp (policyBasis G s₀ π) B' →
          ∃ π' : Policy G, G.IsPIStep π π' ∧ G.IsCombinedStep order π π' ∧
            B' = policyBasis G s₀ π' := fun π hπ B' hst ↦ by
      obtain ⟨π', hcomb, rfl⟩ := (isCombinedSimplexPivot_policyBasis_iff hs hπ hopt_ex order B').mp
        (href _ B' hst)
      exact ⟨π', hcomb.isPIStep, hcomb, rfl⟩
    obtain ⟨trace, hrun_pi, rfl⟩ := simplexRun_to_mdp_piRun hs hwu0 hopt_ex href_pi hrun
    obtain ⟨hvisit, hnodup, _⟩ :=
      G.policyIteration_visits_weakUnichain_and_optimal hwu0 hopt_ex hrun_pi
    have hlen := repaired_pr_conditions (combined_satisfiesRepairedPRConditions n hn) hrun_pi
    obtain ⟨hne, _⟩ := (isSimplexRun_iff).mp hrun
    have hnd : ∀ B ∈ trace.map (policyBasis G s₀), IsNondegenerateBasis A b B := fun B hB ↦ by
      obtain ⟨π, hπ_mem, rfl⟩ := List.mem_map.mp hB
      exact isNondegenerateBasis_policyBasis hs (hvisit π hπ_mem)
    exact ⟨hne, hnodup.map (policyBasis_injective hs), hnd,
      hrun.isPrimalOptimal_neg_getLast hne (hnd _ (List.getLast_mem hne)).isFeasibleBasis,
      by simpa [List.length_map] using hlen.1, by simpa [List.length_map] using hlen.2⟩
  · classical
    let step_pi : Policy G → Policy G → Prop := fun π π' ↦
      if G.IsWeakUnichain π then
        step_lp (policyBasis G s₀ π) (policyBasis G s₀ π') ∧ G.IsCombinedStep order π π'
      else G.IsBlandStep order π π'
    have htot_pi : ∀ π : Policy G, (∃ u v, G.IsImprovingSwitch π u v) →
        ∃ π' : Policy G, G.IsPIStep π π' ∧ step_pi π π' := fun π hex ↦ by
      by_cases hπ : G.IsWeakUnichain π
      · have hex_e : ∃ e : NonSinkEdge G s₀, IsEnteringVar A c (policyBasis G s₀ π) e := by
          obtain ⟨u, v, himp⟩ := hex
          have hus : u ≠ s₀ := fun h ↦ by subst h; exact G.not_isImprovingSwitch_sink hπ hs v himp
          exact ⟨⟨⟨(u, v), himp.mem_agentEdges⟩, hus⟩,
            (isEnteringVar_policyBasis_iff hs hπ _).mpr himp⟩
        obtain ⟨B', hB'⟩ := htot (policyBasis G s₀ π)
          (isNondegenerateBasis_policyBasis hs hπ).isFeasibleBasis hex_e
        obtain ⟨π', hcomb, rfl⟩ :=
          (isCombinedSimplexPivot_policyBasis_iff hs hπ hopt_ex order B').mp (href _ B' hB')
        exact ⟨π', hcomb.isPIStep,
          by simp only [step_pi, hπ, ↓reduceIte]; exact ⟨hB', hcomb⟩⟩
      · obtain ⟨π', hpi, hbl⟩ := G.exists_isBlandStep order hex
        exact ⟨π', hpi, by simp only [step_pi, hπ, ↓reduceIte]; exact hbl⟩
    obtain ⟨trace, hrun_pi⟩ := G.exists_isPIRun htot_pi hopt_ex π₀' hwu0
    have href_trace : G.IsPIRun (G.IsCombinedStep order) π₀' trace := by
      obtain ⟨hne, hhd, hch, hlast⟩ := (G.isPIRun_iff _ _ _).mp hrun_pi
      have hwu_all := (G.policyIteration_visits_weakUnichain_and_optimal hwu0 hopt_ex hrun_pi).1
      exact (G.isPIRun_iff _ _ _).mpr ⟨hne, hhd, hch.imp_of_mem_imp fun π₁ π₂ h1 _ ⟨hpi, hst⟩ ↦ by
        simp only [step_pi, hwu_all π₁ h1, ↓reduceIte] at hst
        exact ⟨hpi, hst.2⟩, hlast⟩
    have hlen := repaired_pr_conditions (combined_satisfiesRepairedPRConditions n hn) href_trace
    obtain ⟨hrun_lp, hlen_lp, hnodup, hnd, _⟩ := mdp_piRun_to_simplexRun hs hwu0 hopt_ex
      (fun π hπ π' ⟨_, hst⟩ ↦ by simp only [step_pi, hπ, ↓reduceIte] at hst; exact hst.1) hrun_pi
    obtain ⟨hne, _⟩ := (isSimplexRun_iff).mp hrun_lp
    exact ⟨trace.map (policyBasis G s₀), hne, hrun_lp, hnodup, hnd,
      hrun_lp.isPrimalOptimal_neg_getLast hne (hnd _ (List.getLast_mem hne)).isFeasibleBasis,
      by rw [hlen_lp, hlen.1], by rw [hlen_lp]; exact hlen.2⟩

end MainTheorems

end Papers.arxiv_2309_14034
