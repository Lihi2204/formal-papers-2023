module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.Reduction
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Robust Polytopic Policy Iteration (RPPI) — Algorithm 1 & Theorem 4

This module formalizes Section 4 (`\label{sec:algo}`, `main.tex:396-470`) of `arXiv:2312.13912`:

1. **Discounted TBSG Strategy Iteration** (`discStrategyIter`): Howard / Hansen–Miltersen–Zwick
   simultaneous policy improvement for a finite discounted-sum TBSG `(G, γ)`, proved to strictly
   increase the sum of state values `∑ s, v_σ(s)` at each non-optimal step, terminate in finitely
   many iterations, and return a uniformly optimal discounted pure positional saddle point `(σ, π)`.
2. **Policy Profile Evaluation (`PPE`)** (`ppeMinVal`, `ppeMaxVal`, `ppeIsOptimal`,
   `ppeIsOptimalAll`): fixes Max's policy `σ` (yielding a Min-MDP `fixMaxTBSG G σ`) and fixes Min's
   policy `π` (yielding a Max-MDP `fixMinTBSG G π`), and proves exact soundness and completeness
   (`ppeIsOptimal_iff`, `ppeIsOptimalAll_iff`).
3. **Algorithm 1 (`RPPI`) & Theorem 4 (`rppi_correct`, `main.tex:421-424`)**: constructs the
   induced TBSG `G_M = inducedTBSG M`, iterates discount factors `γ_k = 1 - 2^{-(k+1)}` starting
   at `γ_0 = 1/2` with update `γ_{k+1} = (1 + γ_k)/2`, computes discounted-optimal pure positional
   policies `(σ_k, π_k)` via `discStrategyIter`, checks long-run average optimality via `PPE`, and
   by strong Blackwell optimality (`tbsg_blackwell_optimality`) terminates at a finite step and
   returns `(rmdpOptValLimAvg M, σ*)` where `σ*` is uniformly optimal for the RMDP `M`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2312_13912

section DiscountedStrategyIteration

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma bellmanStep_fixMax (G : TBSG S A) (σ : PurePosMaxPolicy G) (γ : ℝ)
    (v : S → ℝ) (s : S) (a : A) :
    bellmanStep (fixMaxTBSG G σ) γ v s a = bellmanStep G γ v s a := by
  rw [bellmanStep_eq, bellmanStep_eq]; rfl

private lemma shapleyOp_fixMax_max (G : TBSG S A) (σ : PurePosMaxPolicy G) (γ : ℝ)
    (v : S → ℝ) (s : S) (hs : G.isMax s = true) :
    shapleyOp (fixMaxTBSG G σ) γ v s = bellmanStep G γ v s (σ.act s hs) := by
  have h1 : (fixMaxTBSG G σ).isMax s = true := hs
  have h2 : (fixMaxTBSG G σ).avail s = {σ.act s hs} := fixMaxTBSG_avail_max G σ s hs
  rw [shapleyOp_of_isMax (fixMaxTBSG G σ) γ v s h1]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a ha ↦ ?_
    rw [h2, Finset.mem_singleton] at ha
    rw [ha, bellmanStep_fixMax]
  · rw [← bellmanStep_fixMax G σ γ v s (σ.act s hs)]
    have hmem : σ.act s hs ∈ (fixMaxTBSG G σ).avail s := by rw [h2]; simp
    exact Finset.le_sup' (bellmanStep (fixMaxTBSG G σ) γ v s) hmem

private lemma shapleyOp_fixMax_min (G : TBSG S A) (σ : PurePosMaxPolicy G) (γ : ℝ)
    (v : S → ℝ) (s : S) (hs : G.isMax s = false) :
    shapleyOp (fixMaxTBSG G σ) γ v s = shapleyOp G γ v s := by
  have h1 : (fixMaxTBSG G σ).isMax s = false := hs
  have h2 : (fixMaxTBSG G σ).avail s = G.avail s := fixMaxTBSG_avail_min G σ s hs
  rw [shapleyOp_of_isMin (fixMaxTBSG G σ) γ v s h1, shapleyOp_of_isMin G γ v s hs]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun b hb ↦ ?_
    rw [← bellmanStep_fixMax G σ γ v s b]
    have hmem : b ∈ (fixMaxTBSG G σ).avail s := by rwa [h2]
    exact Finset.inf'_le (bellmanStep (fixMaxTBSG G σ) γ v s) hmem
  · refine Finset.le_inf' _ _ fun b hb ↦ ?_
    rw [bellmanStep_fixMax G σ γ v s b]
    rw [h2] at hb
    exact Finset.inf'_le (bellmanStep G γ v s) hb

private lemma shapleyOp_mono_pointwise (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ)
    {u v : S → ℝ} (huv : ∀ s, u s ≤ v s) (s : S) :
    shapleyOp G γ u s ≤ shapleyOp G γ v s :=
  shapleyOp_mono G hγ0 huv s

private lemma le_tbsgDiscValue_of_le_shapleyOp (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {u : S → ℝ} (hu : ∀ s, u s ≤ shapleyOp G γ u s) (s : S) :
    u s ≤ tbsgDiscValue G hγ0 hγ1 s := by
  have hiter : ∀ n : ℕ, ∀ s', u s' ≤ (shapleyOp G γ)^[n] u s' := by
    intro n
    induction n with
    | zero => intro s'; exact le_rfl
    | succ n ih =>
      intro s'
      rw [Function.iterate_succ_apply']
      exact (hu s').trans (shapleyOp_mono_pointwise G hγ0 ih s')
  have htend_s : Tendsto (fun n ↦ (shapleyOp G γ)^[n] u s) atTop
      (𝓝 (tbsgDiscValue G hγ0 hγ1 s)) :=
    (tendsto_pi_nhds.mp (tendsto_iterate_shapleyOp G hγ0 hγ1 u)) s
  exact ge_of_tendsto htend_s (Eventually.of_forall fun n ↦ hiter n s)

/-- One simultaneous Max policy-improvement step (Howard / Hansen–Miltersen–Zwick): given pure
positional Max policy `σ`, let `v = v_σ` be the discounted value of the Min-MDP `fixMaxTBSG G σ`;
switch every Max state `s` with `v s < shapleyOp G γ v s` to its greedy action. -/
noncomputable def improveMaxPolicy (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : PurePosMaxPolicy G) : PurePosMaxPolicy G := by
  classical
  let v := tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1
  exact
    { act := fun s hs ↦
        if v s < shapleyOp G γ v s then (greedyMaxPolicy G γ v).act s hs else σ.act s hs
      mem_avail := fun s hs ↦ by
        split_ifs
        · exact (greedyMaxPolicy G γ v).mem_avail s hs
        · exact σ.mem_avail s hs }

/-- Strict monotonicity of policy improvement: whenever at least one Max state has a strictly
improving action (`v_σ(s₀) < (T v_σ)(s₀)`), the improved policy `σ'` satisfies `v_σ ≤ v_{σ'}`
pointwise with strict inequality at `s₀`, hence strictly larger value sum
`∑ s, v_σ(s) < ∑ s, v_{σ'}(s)`. -/
theorem improveMaxPolicy_strict_sum (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : PurePosMaxPolicy G) (s₀ : S) (hs₀ : G.isMax s₀ = true)
    (himp : tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s₀ <
      shapleyOp G γ (tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1) s₀) :
    (∀ s, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s ≤
      tbsgDiscValue (fixMaxTBSG G (improveMaxPolicy G hγ0 hγ1 σ)) hγ0 hγ1 s) ∧
    (∑ s : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s <
      ∑ s : S, tbsgDiscValue (fixMaxTBSG G (improveMaxPolicy G hγ0 hγ1 σ)) hγ0 hγ1 s) := by
  let v := tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1
  let σ' := improveMaxPolicy G hγ0 hγ1 σ
  let v' := tbsgDiscValue (fixMaxTBSG G σ') hγ0 hγ1
  have hv_fix : shapleyOp (fixMaxTBSG G σ) γ v = v := shapleyOp_tbsgDiscValue _ hγ0 hγ1
  have hle_T' : ∀ s, v s ≤ shapleyOp (fixMaxTBSG G σ') γ v s := by
    intro s
    cases hs : G.isMax s with
    | false =>
      rw [shapleyOp_fixMax_min G σ' γ v s hs, ← shapleyOp_fixMax_min G σ γ v s hs]
      exact (congrFun hv_fix s).symm.le
    | true =>
      rw [shapleyOp_fixMax_max G σ' γ v s hs]
      have hact : σ'.act s hs =
          if v s < shapleyOp G γ v s then (greedyMaxPolicy G γ v).act s hs else σ.act s hs := by
        simp [σ', improveMaxPolicy, v]
      rw [hact]
      split_ifs with hlt
      · rw [bellmanStep_greedyMaxPolicy G γ v s hs]
        exact hlt.le
      · rw [← shapleyOp_fixMax_max G σ γ v s hs]
        exact (congrFun hv_fix s).symm.le
  have hle_v' : ∀ s, v s ≤ v' s :=
    fun s ↦ le_tbsgDiscValue_of_le_shapleyOp (fixMaxTBSG G σ') hγ0 hγ1 hle_T' s
  have hlt_s₀ : v s₀ < v' s₀ := by
    have hstep_s₀ : shapleyOp (fixMaxTBSG G σ') γ v s₀ = shapleyOp G γ v s₀ := by
      rw [shapleyOp_fixMax_max G σ' γ v s₀ hs₀]
      have hact : σ'.act s₀ hs₀ = (greedyMaxPolicy G γ v).act s₀ hs₀ := by
        simp [σ', improveMaxPolicy, v, himp]
      rw [hact, bellmanStep_greedyMaxPolicy G γ v s₀ hs₀]
    have hT'_le_v' : shapleyOp (fixMaxTBSG G σ') γ v s₀ ≤ v' s₀ := by
      calc shapleyOp (fixMaxTBSG G σ') γ v s₀
        _ ≤ shapleyOp (fixMaxTBSG G σ') γ v' s₀ :=
            shapleyOp_mono_pointwise (fixMaxTBSG G σ') hγ0 hle_v' s₀
        _ = v' s₀ := congrFun (shapleyOp_tbsgDiscValue (fixMaxTBSG G σ') hγ0 hγ1) s₀
    exact himp.trans_le (hstep_s₀ ▸ hT'_le_v')
  refine ⟨hle_v', Finset.sum_lt_sum (fun s _ ↦ hle_v' s) ⟨s₀, Finset.mem_univ s₀, hlt_s₀⟩⟩

private noncomputable def betterMaxCount (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : PurePosMaxPolicy G) : ℕ := by
  classical
  exact (Finset.univ.filter fun σ' : PurePosMaxPolicy G ↦
    (∑ s : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s) <
      ∑ s : S, tbsgDiscValue (fixMaxTBSG G σ') hγ0 hγ1 s).card

private lemma betterMaxCount_lt (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {σ σ' : PurePosMaxPolicy G}
    (hlt : ∑ s : S, tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s <
      ∑ s : S, tbsgDiscValue (fixMaxTBSG G σ') hγ0 hγ1 s) :
    betterMaxCount G hγ0 hγ1 σ' < betterMaxCount G hγ0 hγ1 σ := by
  classical
  unfold betterMaxCount
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨σ', ?_, ?_⟩)
  · intro τ hτ
    rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ τ, hlt.trans hτ.2⟩
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ σ', hlt⟩
  · rw [Finset.mem_filter]; simp

/-- Recursive discounted TBSG strategy iteration starting from `σ`, terminating by strict descent
on the number of policies with strictly larger discounted value sum. -/
noncomputable def discStrategyIterFrom (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : PurePosMaxPolicy G) : PurePosMaxPolicy G × PurePosMinPolicy G := by
  classical
  exact if h : ∃ (s : S) (hs : G.isMax s = true),
      tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1 s <
        shapleyOp G γ (tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1) s then
    discStrategyIterFrom G hγ0 hγ1 (improveMaxPolicy G hγ0 hγ1 σ)
  else
    (σ, greedyMinPolicy G γ (tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1))
termination_by betterMaxCount G hγ0 hγ1 σ
decreasing_by
  rcases h with ⟨s₀, hs₀, himp⟩
  exact betterMaxCount_lt G hγ0 hγ1 (improveMaxPolicy_strict_sum G hγ0 hγ1 σ s₀ hs₀ himp).2

/-- Discounted TBSG strategy iteration (used in Line 5 of Algorithm 1, `main.tex:460`). -/
noncomputable def discStrategyIter (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    PurePosMaxPolicy G × PurePosMinPolicy G :=
  discStrategyIterFrom G hγ0 hγ1 (Classical.arbitrary (PurePosMaxPolicy G))

/-- Correctness of discounted TBSG strategy iteration: `discStrategyIterFrom G hγ0 hγ1 σ`
returns a uniformly optimal pure positional saddle point `(σ*, π*)` for `(G, γ)`. -/
theorem discStrategyIterFrom_correct (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : PurePosMaxPolicy G) :
    let res := discStrategyIterFrom G hγ0 hγ1 σ
    (∀ s, tbsgValDiscFrom G γ s res.1.toMaxPolicy res.2.toMinPolicy =
      tbsgDiscValue G hγ0 hγ1 s) ∧
    (∀ s (π' : MinPolicy G),
      tbsgDiscValue G hγ0 hγ1 s ≤ tbsgValDiscFrom G γ s res.1.toMaxPolicy π') ∧
    (∀ s (σ' : MaxPolicy G),
      tbsgValDiscFrom G γ s σ' res.2.toMinPolicy ≤ tbsgDiscValue G hγ0 hγ1 s) := by
  classical
  unfold discStrategyIterFrom
  split_ifs with h
  · exact discStrategyIterFrom_correct G hγ0 hγ1 (improveMaxPolicy G hγ0 hγ1 σ)
  · push Not at h
    let v := tbsgDiscValue (fixMaxTBSG G σ) hγ0 hγ1
    let π := greedyMinPolicy G γ v
    have hv_fix : shapleyOp (fixMaxTBSG G σ) γ v = v := shapleyOp_tbsgDiscValue _ hγ0 hγ1
    have hshap : shapleyOp G γ v = v := by
      ext s
      cases hs : G.isMax s with
      | false =>
        rw [← shapleyOp_fixMax_min G σ γ v s hs]
        exact congrFun hv_fix s
      | true =>
        apply le_antisymm (h s hs)
        have h1 : v s = bellmanStep G γ v s (σ.act s hs) := by
          rw [← shapleyOp_fixMax_max G σ γ v s hs]
          exact (congrFun hv_fix s).symm
        change v s ≤ shapleyOp G γ v s
        rw [h1, shapleyOp_of_isMax G γ v s hs]
        exact Finset.le_sup' (bellmanStep G γ v s) (σ.mem_avail s hs)
    have hv_eq : v = tbsgDiscValue G hγ0 hγ1 := tbsgDiscValue_unique G hγ0 hγ1 hshap
    have hmax_eq : ∀ s (hs : G.isMax s = true), bellmanStep G γ v s (σ.act s hs) = v s := by
      intro s hs
      rw [← shapleyOp_fixMax_max G σ γ v s hs]
      exact congrFun hv_fix s
    have hmin_ge : ∀ s b, G.isMax s = false → b ∈ G.avail s → v s ≤ bellmanStep G γ v s b := by
      intro s b hs hb
      have h1 := congrFun hshap s
      rw [shapleyOp_of_isMin G γ v s hs] at h1
      rw [← h1]
      exact Finset.inf'_le (bellmanStep G γ v s) hb
    have hmax_le : ∀ s a, G.isMax s = true → a ∈ G.avail s → bellmanStep G γ v s a ≤ v s := by
      intro s a hs ha
      have h1 := congrFun hshap s
      rw [shapleyOp_of_isMax G γ v s hs] at h1
      rw [← h1]
      exact Finset.le_sup' (bellmanStep G γ v s) ha
    have hmin_eq : ∀ s (hs : G.isMax s = false), bellmanStep G γ v s (π.act s hs) = v s := by
      intro s hs
      rw [bellmanStep_greedyMinPolicy G γ v s hs]
      exact congrFun hshap s
    have hge : ∀ s (π' : MinPolicy G),
        tbsgDiscValue G hγ0 hγ1 s ≤ tbsgValDiscFrom G γ s σ.toMaxPolicy π' := by
      intro s π'
      rw [← hv_eq]
      refine tbsgValDiscFrom_ge_of_bellman G hγ0 hγ1 s σ.toMaxPolicy π' v fun hist s' a ha ↦ ?_
      cases hs' : G.isMax s' with
      | true =>
        rw [tbsgActionDist_of_isMax G σ.toMaxPolicy π' hist s' hs',
          PurePosMaxPolicy.toMaxPolicy_choose, PMF.support_pure, Set.mem_singleton_iff] at ha
        rw [ha]; exact (hmax_eq s' hs').ge
      | false =>
        rw [tbsgActionDist_of_isMin G σ.toMaxPolicy π' hist s' hs'] at ha
        exact hmin_ge s' a hs' (π'.support_subset hist s' hs' ha)
    have hle : ∀ s (σ' : MaxPolicy G),
        tbsgValDiscFrom G γ s σ' π.toMinPolicy ≤ tbsgDiscValue G hγ0 hγ1 s := by
      intro s σ'
      rw [← hv_eq]
      refine tbsgValDiscFrom_le_of_bellman G hγ0 hγ1 s σ' π.toMinPolicy v fun hist s' a ha ↦ ?_
      cases hs' : G.isMax s' with
      | true =>
        rw [tbsgActionDist_of_isMax G σ' π.toMinPolicy hist s' hs'] at ha
        exact hmax_le s' a hs' (σ'.support_subset hist s' hs' ha)
      | false =>
        rw [tbsgActionDist_of_isMin G σ' π.toMinPolicy hist s' hs',
          PurePosMinPolicy.toMinPolicy_choose, PMF.support_pure, Set.mem_singleton_iff] at ha
        rw [ha]; exact (hmin_eq s' hs').le
    exact ⟨fun s ↦ le_antisymm (hle s σ.toMaxPolicy) (hge s π.toMinPolicy), hge, hle⟩
termination_by betterMaxCount G hγ0 hγ1 σ
decreasing_by
  rcases h with ⟨s₀, hs₀, himp⟩
  exact betterMaxCount_lt G hγ0 hγ1 (improveMaxPolicy_strict_sum G hγ0 hγ1 σ s₀ hs₀ himp).2

/-- Correctness of `discStrategyIter`. -/
theorem discStrategyIter_correct (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let res := discStrategyIter G hγ0 hγ1
    (∀ s, tbsgValDiscFrom G γ s res.1.toMaxPolicy res.2.toMinPolicy =
      tbsgDiscValue G hγ0 hγ1 s) ∧
    (∀ s (π' : MinPolicy G),
      tbsgDiscValue G hγ0 hγ1 s ≤ tbsgValDiscFrom G γ s res.1.toMaxPolicy π') ∧
    (∀ s (σ' : MaxPolicy G),
      tbsgValDiscFrom G γ s σ' res.2.toMinPolicy ≤ tbsgDiscValue G hγ0 hγ1 s) :=
  discStrategyIterFrom_correct G hγ0 hγ1 (Classical.arbitrary (PurePosMaxPolicy G))

end DiscountedStrategyIteration

section PolicyProfileEvaluation

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Long-run average value vector of the Min-MDP `G^σ = fixMaxTBSG G σ` obtained by fixing Max's
pure positional policy `σ` (`arXiv:2312.13912`, Section 4, Policy Profile Evaluation, line 415). -/
noncomputable def ppeMinVal (G : TBSG S A) (σ : PurePosMaxPolicy G) : S → ℝ :=
  tbsgLimAvgValue (fixMaxTBSG G σ)

/-- Long-run average value vector of the Max-MDP `G^π = fixMinTBSG G π` obtained by fixing Min's
pure positional policy `π` (`arXiv:2312.13912`, Section 4, Policy Profile Evaluation, line 415). -/
noncomputable def ppeMaxVal (G : TBSG S A) (π : PurePosMinPolicy G) : S → ℝ :=
  tbsgLimAvgValue (fixMinTBSG G π)

/-- Policy Profile Evaluation (PPE) optimality check from the initial state `G.init`. -/
def ppeIsOptimal (G : TBSG S A) (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) : Prop :=
  ppeMinVal G σ G.init = ppeMaxVal G π G.init

/-- Policy Profile Evaluation (PPE) uniform optimality check across all states `s : S`. -/
def ppeIsOptimalAll (G : TBSG S A) (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) : Prop :=
  ∀ s : S, ppeMinVal G σ s = ppeMaxVal G π s

/-- Sandwich inequality for PPE: for any pure positional pair `(σ, π)` and state `s`,
`ppeMinVal G σ s ≤ tbsgLimAvgValue G s ≤ ppeMaxVal G π s`. -/
theorem ppe_sandwich (G : TBSG S A) (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) (s : S) :
    ppeMinVal G σ s ≤ tbsgLimAvgValue G s ∧ tbsgLimAvgValue G s ≤ ppeMaxVal G π s := by
  have _ : Nonempty A := ⟨(G.avail_nonempty G.init).choose⟩
  have _ : Nonempty (S × A) := ⟨(G.init, (G.avail_nonempty G.init).choose)⟩
  obtain ⟨σs, πs, hσs, hπs, _, _, _⟩ := tbsg_limAvg_pure_positional_determinacy G
  let B := rewardBound (Function.uncurry G.reward)
  have hlo : BddBelow (Set.range fun π' : MinPolicy G ↦
      tbsgValLimAvgFrom G s σ.toMaxPolicy π') :=
    ⟨-B, Set.forall_mem_range.mpr fun π' ↦
      (abs_le.mp (abs_tbsgValLimAvgFrom_le G s σ.toMaxPolicy π')).1⟩
  have hhi : BddAbove (Set.range fun σ' : MaxPolicy G ↦
      tbsgValLimAvgFrom G s σ' π.toMinPolicy) :=
    ⟨B, Set.forall_mem_range.mpr fun σ' ↦
      (abs_le.mp (abs_tbsgValLimAvgFrom_le G s σ' π.toMinPolicy)).2⟩
  constructor
  · rw [ppeMinVal, tbsgLimAvgValue_fixMax]
    exact (ciInf_le hlo πs.toMinPolicy).trans (hπs s σ.toMaxPolicy)
  · rw [ppeMaxVal, tbsgLimAvgValue_fixMin]
    exact (hσs s π.toMinPolicy).trans (le_ciSup hhi σs.toMaxPolicy)

/-- **Soundness and Completeness of Policy Profile Evaluation (statewise)** (`arXiv:2312.13912`,
Section 4, lines 412–416): `ppeMinVal G σ s = ppeMaxVal G π s` if and only if `σ` and `π` are
mutually optimal long-run average policies from state `s`, in which case their common value equals
`tbsgLimAvgValue G s`. -/
theorem ppe_state_iff_optimal (G : TBSG S A) (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G)
    (s : S) :
    ppeMinVal G σ s = ppeMaxVal G π s ↔
      (∀ π' : MinPolicy G, tbsgLimAvgValue G s ≤ tbsgValLimAvgFrom G s σ.toMaxPolicy π') ∧
      (∀ σ' : MaxPolicy G, tbsgValLimAvgFrom G s σ' π.toMinPolicy ≤ tbsgLimAvgValue G s) := by
  have _ : Nonempty A := ⟨(G.avail_nonempty G.init).choose⟩
  have _ : Nonempty (S × A) := ⟨(G.init, (G.avail_nonempty G.init).choose)⟩
  let B := rewardBound (Function.uncurry G.reward)
  have hlo : BddBelow (Set.range fun π' : MinPolicy G ↦
      tbsgValLimAvgFrom G s σ.toMaxPolicy π') :=
    ⟨-B, Set.forall_mem_range.mpr fun π' ↦
      (abs_le.mp (abs_tbsgValLimAvgFrom_le G s σ.toMaxPolicy π')).1⟩
  have hhi : BddAbove (Set.range fun σ' : MaxPolicy G ↦
      tbsgValLimAvgFrom G s σ' π.toMinPolicy) :=
    ⟨B, Set.forall_mem_range.mpr fun σ' ↦
      (abs_le.mp (abs_tbsgValLimAvgFrom_le G s σ' π.toMinPolicy)).2⟩
  obtain ⟨hle1, hle2⟩ := ppe_sandwich G σ π s
  constructor
  · intro heq
    have hmin_eq : ppeMinVal G σ s = tbsgLimAvgValue G s :=
      le_antisymm hle1 (heq.symm ▸ hle2)
    have hmax_eq : ppeMaxVal G π s = tbsgLimAvgValue G s := heq.symm.trans hmin_eq
    constructor
    · intro π'
      rw [← hmin_eq, ppeMinVal, tbsgLimAvgValue_fixMax]
      exact ciInf_le hlo π'
    · intro σ'
      rw [← hmax_eq, ppeMaxVal, tbsgLimAvgValue_fixMin]
      exact le_ciSup hhi σ'
  · rintro ⟨hσ, hπ⟩
    have hmin_eq : ppeMinVal G σ s = tbsgLimAvgValue G s := by
      apply le_antisymm hle1
      rw [ppeMinVal, tbsgLimAvgValue_fixMax]
      exact le_ciInf hσ
    have hmax_eq : ppeMaxVal G π s = tbsgLimAvgValue G s := by
      apply le_antisymm _ hle2
      rw [ppeMaxVal, tbsgLimAvgValue_fixMin]
      exact ciSup_le hπ
    exact hmin_eq.trans hmax_eq.symm

/-- When PPE succeeds at `s`, `ppeMinVal G σ s = tbsgLimAvgValue G s`. -/
theorem ppeMinVal_eq_of_ppe (G : TBSG S A) (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G)
    (s : S) (h : ppeMinVal G σ s = ppeMaxVal G π s) :
    ppeMinVal G σ s = tbsgLimAvgValue G s := by
  obtain ⟨hle1, hle2⟩ := ppe_sandwich G σ π s
  exact le_antisymm hle1 (h.symm ▸ hle2)

/-- Uniform PPE soundness and completeness across all states. -/
theorem ppeIsOptimalAll_iff (G : TBSG S A) (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) :
    ppeIsOptimalAll G σ π ↔
      (∀ (s : S) (π' : MinPolicy G),
        tbsgLimAvgValue G s ≤ tbsgValLimAvgFrom G s σ.toMaxPolicy π') ∧
      (∀ (s : S) (σ' : MaxPolicy G),
        tbsgValLimAvgFrom G s σ' π.toMinPolicy ≤ tbsgLimAvgValue G s) := by
  constructor
  · intro hall
    exact ⟨fun s ↦ ((ppe_state_iff_optimal G σ π s).mp (hall s)).1,
      fun s ↦ ((ppe_state_iff_optimal G σ π s).mp (hall s)).2⟩
  · rintro ⟨hσ, hπ⟩ s
    exact (ppe_state_iff_optimal G σ π s).mpr ⟨hσ s, hπ s⟩

end PolicyProfileEvaluation

section AlgorithmRPPI

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Discount factor schedule of Algorithm 1 (RPPI, `main.tex:457,465`):
`γ_0 = 1/2` and `γ_{k+1} = (1 + γ_k) / 2 = 1 - (1/2)^{k+1}`. -/
noncomputable def rppiGamma (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (k + 1)

theorem rppiGamma_zero : rppiGamma 0 = 1 / 2 := by
  unfold rppiGamma; norm_num

theorem rppiGamma_succ (k : ℕ) : rppiGamma (k + 1) = (1 + rppiGamma k) / 2 := by
  unfold rppiGamma
  rw [pow_succ]
  ring

theorem rppiGamma_nonneg (k : ℕ) : 0 ≤ rppiGamma k := by
  unfold rppiGamma
  have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
    calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 : ℝ) ^ (k + 1) := by
          gcongr; norm_num
      _ = 1 := one_pow _
  linarith

theorem rppiGamma_lt_one (k : ℕ) : rppiGamma k < 1 := by
  unfold rppiGamma
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  linarith

theorem tendsto_rppiGamma : Tendsto rppiGamma atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  have heq : (fun k : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) = rppiGamma := funext fun _ ↦ rfl
  rwa [sub_zero, heq] at h1

/-- Policy profile `(σ_k, π_k)` computed at iteration `k` of Algorithm 1 (Line 5 of
`main.tex:460`) via discounted TBSG strategy iteration at `γ_k = rppiGamma k`. -/
noncomputable def rppiIterPolicies (M : PolytopicRMDP S A) (k : ℕ) :
    PurePosMaxPolicy (inducedTBSG M) × PurePosMinPolicy (inducedTBSG M) :=
  discStrategyIter (inducedTBSG M) (rppiGamma_nonneg k) (rppiGamma_lt_one k)

/-- **Termination of Algorithm 1 (RPPI)**: by strong Blackwell optimality
(`tbsg_blackwell_optimality`), there exists a finite iteration `k` at which `PPE` verifies uniform
long-run average optimality of `(σ_k, π_k)` across all states of `inducedTBSG M`. -/
theorem rppi_terminates (M : PolytopicRMDP S A) :
    ∃ k : ℕ, ppeIsOptimalAll (inducedTBSG M)
      (rppiIterPolicies M k).1 (rppiIterPolicies M k).2 := by
  obtain ⟨γ₀, _, hγ₀1, hbw⟩ := tbsg_blackwell_optimality (inducedTBSG M)
  have hev : ∀ᶠ k in atTop, γ₀ < rppiGamma k :=
    tendsto_rppiGamma.eventually (Ioi_mem_nhds hγ₀1)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨k, ?_⟩
  rw [ppeIsOptimalAll_iff]
  have hdisc := (discStrategyIter_correct (inducedTBSG M)
    (rppiGamma_nonneg k) (rppiGamma_lt_one k)).1
  exact hbw (rppiGamma k) (rppiGamma_nonneg k) (rppiGamma_lt_one k) hk
    (rppiIterPolicies M k).1 (rppiIterPolicies M k).2 hdisc

/-- First iteration `k` at which Algorithm 1's `while True` loop breaks (`main.tex:462-464`). -/
noncomputable def rppiTerminationStep (M : PolytopicRMDP S A) : ℕ := by
  classical
  exact Nat.find (rppi_terminates M)

/-- Output `(val*(M), σ*)` returned by Algorithm 1 (RPPI, `main.tex:467-468`):
the long-run average value at `s₀ = Sum.inl M.init` from PPE and the corresponding pure positional
RMDP agent policy `σ* = unphiPureMax M σ_k`. -/
noncomputable def rppiSolve (M : PolytopicRMDP S A) : ℝ × (S → A) :=
  let k := rppiTerminationStep M
  let σG := (rppiIterPolicies M k).1
  (ppeMinVal (inducedTBSG M) σG (Sum.inl M.init), unphiPureMax M σG)

/-- **Theorem 4 (Correctness of Algorithm 1 — RPPI)** (`arXiv:2312.13912`, Section 4,
`main.tex:421-424`): given any polytopic RMDP `M`, Algorithm 1 (`rppiSolve M`) terminates in
finitely many iterations and returns `(val, σ*)` such that:
1. `val = rmdpOptValLimAvg M`,
2. `σ*` is uniformly long-run average optimal from every state `s : S` against all
   history-dependent environment policies `π : EnvPolicy M`, and
3. `inf_{π} Val(M, purePosAgentPolicy σ*, π) = rmdpOptValLimAvg M`. -/
theorem rppi_correct (M : PolytopicRMDP S A) :
    let res := rppiSolve M
    res.1 = rmdpOptValLimAvg M ∧
    (∀ (s : S) (π : EnvPolicy M),
      tbsgLimAvgValue (inducedTBSG M) (Sum.inl s) ≤
        rmdpValLimAvgFrom M s (purePosAgentPolicy res.2) π) ∧
    (∀ π : EnvPolicy M,
      rmdpOptValLimAvg M ≤ rmdpValLimAvg M (purePosAgentPolicy res.2) π) ∧
    (⨅ π : EnvPolicy M, rmdpValLimAvg M (purePosAgentPolicy res.2) π) = rmdpOptValLimAvg M := by
  classical
  have _ : Nonempty (S × A) := ⟨(M.init, Classical.arbitrary A)⟩
  let k := rppiTerminationStep M
  let σG := (rppiIterPolicies M k).1
  let πG := (rppiIterPolicies M k).2
  have hppe : ppeIsOptimalAll (inducedTBSG M) σG πG := Nat.find_spec (rppi_terminates M)
  have hoptG := (ppeIsOptimalAll_iff (inducedTBSG M) σG πG).mp hppe
  have hval_init : ppeMinVal (inducedTBSG M) σG (Sum.inl M.init) = rmdpOptValLimAvg M := by
    rw [ppeMinVal_eq_of_ppe (inducedTBSG M) σG πG (Sum.inl M.init) (hppe (Sum.inl M.init)),
      ← inducedTBSG_init M, tbsgLimAvgValue_init, rmdp_optValLimAvg_eq_inducedTBSG]
  have hσ_eq : phiAgentPolicy M (purePosAgentPolicy (unphiPureMax M σG)) = σG.toMaxPolicy := by
    rw [phiAgentPolicy_purePosAgentPolicy, phiPureMax_unphiPureMax]
  have hstate : ∀ (s : S) (π : EnvPolicy M),
      tbsgLimAvgValue (inducedTBSG M) (Sum.inl s) ≤
        rmdpValLimAvgFrom M s (purePosAgentPolicy (unphiPureMax M σG)) π := by
    intro s π
    rw [← tbsgValLimAvgFrom_inducedTBSG_eq M s (purePosAgentPolicy (unphiPureMax M σG)) π, hσ_eq]
    exact hoptG.1 (Sum.inl s) (psiEnvPolicy M π)
  have hinit : ∀ π : EnvPolicy M,
      rmdpOptValLimAvg M ≤ rmdpValLimAvg M (purePosAgentPolicy (unphiPureMax M σG)) π := by
    intro π
    rw [rmdpValLimAvg_eq_from, rmdp_optValLimAvg_eq_inducedTBSG, ← tbsgLimAvgValue_init,
      inducedTBSG_init M]
    exact hstate M.init π
  have hinf : (⨅ π : EnvPolicy M,
      rmdpValLimAvg M (purePosAgentPolicy (unphiPureMax M σG)) π) = rmdpOptValLimAvg M := by
    let B := rewardBound (Function.uncurry M.reward)
    have hbdd_lo : ∀ σ : AgentPolicy S A,
        BddBelow (Set.range fun π : EnvPolicy M ↦ rmdpValLimAvg M σ π) :=
      fun σ ↦ ⟨-B, Set.forall_mem_range.mpr fun π ↦ by
        rw [rmdpValLimAvg_eq_from]; exact (abs_le.mp (abs_rmdpValLimAvgFrom_le M M.init σ π)).1⟩
    have hbdd_hi : BddAbove (Set.range fun σ : AgentPolicy S A ↦
        ⨅ π : EnvPolicy M, rmdpValLimAvg M σ π) := by
      let π₀ := Classical.arbitrary (EnvPolicy M)
      exact ⟨B, Set.forall_mem_range.mpr fun σ ↦ (ciInf_le (hbdd_lo σ) π₀).trans (by
        rw [rmdpValLimAvg_eq_from]; exact (abs_le.mp (abs_rmdpValLimAvgFrom_le M M.init σ π₀)).2)⟩
    apply le_antisymm
    · rw [rmdpOptValLimAvg_eq_iSup]
      exact le_ciSup hbdd_hi (purePosAgentPolicy (unphiPureMax M σG))
    · exact le_ciInf hinit
  exact ⟨hval_init, hstate, hinit, hinf⟩

end AlgorithmRPPI

end Papers.arxiv_2312_13912
