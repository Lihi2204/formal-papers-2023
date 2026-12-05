module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaus Vertovec, Kostas Margellos, "State
   Aggregation for Distributed Value Iteration in Dynamic Programming", arXiv:2303.10675 (v1),
   https://arxiv.org/abs/2303.10675v1, DOI: https://doi.org/10.1109/LCSYS.2023.3285655. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10675.Algorithm

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples to Source Pseudocode and Proof Steps

Formal counterexamples to two literal statements in Vertovec and Margellos (`arXiv:2303.10675v1`):

1. **Algorithm 1, Step 11 (`main.tex:159, 206-207`)**: The literal broadcast condition checks
   $(\ell, m) \notin \bigcup_{i=k-B+1}^k E(i)$ inside the branch $(\ell, m) \in E(k)$, which is
   vacuously false for all $B \ge 1$ (`literalBroadcastEdges_eq_of_pos`). On a non-degenerate
   2-state, 2-agent, 2-action MDP (`thresholdCounterexampleMDP`) over the complete loopless
   communication graph (`completeTwoAgentEdges`, satisfying `PeriodicConnectivity B` for all
   $B \ge 0$), `literalThresholdRun` starting from `zeroInitThresholdState` for any $B \ge 1$ and
   $C_{\mathrm{threshold}} \ge 2$ never transmits across agents, so `r 0 0` stays in $[1, 2]$ for
   all $k \ge 1$ while `r 1 0 = 0` for all $k \ge 0$, preventing consensus
   (`literal_threshold_fails_consensus_of_pos`, specialized to $B = 1$,
   $C_{\mathrm{threshold}} = 10$ in `literal_threshold_fails_consensus`).
2. **Theorem 1 proof (`eq:delta_inf`, `main.tex:248-252`, and `eq:eps_ell_inf`,
   `main.tex:266-267`)**: Interchanging summation and pointwise maximum ($\sum_n \max(a_n, b_n)$ vs.
   $\max(\sum_n a_n, \sum_n b_n)$, and $\sum_n \max_m c_{m,n}$ vs. $\max_m \sum_n c_{m,n}$) fails
   for nonnegative sequences (`sum_max_ne_max_sum_counterexample`,
   `sum_sup_ne_sup_sum_counterexample`).

## Main declarations

- `Papers.arxiv_2303_10675.thresholdCounterexampleMDP`: concrete 2-state, 2-agent, 2-action
  discounted MDP with deterministic self-transitions, distinct action costs, and $\alpha = 1/2$.
- `Papers.arxiv_2303_10675.completeTwoAgentEdges`,
  `Papers.arxiv_2303_10675.periodicConnectivity_completeTwoAgentEdges`: time-invariant complete
  loopless communication graph on `Fin 2` satisfying `PeriodicConnectivity B` for every `B : ℕ`.
- `Papers.arxiv_2303_10675.zeroInitThresholdState`: zero-initialized threshold-VI state
  $(V^0 = 0, r^0 = 0, r^{\mathrm{prev}} = 0, \mathrm{silentSteps} = 0)$ on `Fin 2`.
- `Papers.arxiv_2303_10675.literal_threshold_fails_consensus_of_pos`,
  `Papers.arxiv_2303_10675.literal_threshold_fails_consensus`: formal disproofs that
  `literalThresholdRun` reaches consensus under `PeriodicConnectivity B` for all `1 ≤ B` and
  `2 ≤ cThresh`, and for the concrete specialization `B = 1`, `cThresh = 10`.
- `Papers.arxiv_2303_10675.sum_max_ne_max_sum_counterexample`,
  `Papers.arxiv_2303_10675.sum_sup_ne_sup_sum_counterexample`: counterexamples showing
  $\sum_n \max(a_n, b_n) \neq \max(\sum_n a_n, \sum_n b_n)$ and
  $\sum_n \sup_m c_{m,n} \neq \sup_m \sum_n c_{m,n}$ for nonnegative terms.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_10675

open scoped BigOperators ENNReal NNReal Topology
open Filter

/-! ### Part 1: Failure of Literal Algorithm 1 Step 11 (`main.tex:159, 206-207`) -/

/-- A concrete 2-state, 2-agent, 2-action discounted MDP (`α = 1 / 2`) where each agent
`ℓ : Fin 2` owns singleton cluster `{ℓ}`, transitions stay in place deterministically, and
stage cost is `1 + u.val` at state `0` and `u.val` at state `1`. -/
def thresholdCounterexampleMDP : MultiAgentMDP (Fin 2) (Fin 2) (fun _ ↦ Fin 2) where
  P i _ := PMF.pure i
  g i u _ := (if i = 0 then (1 : ℝ) else 0) + (u.val : ℝ)
  α := 1 / 2
  hα₀ := by norm_num
  hα₁ := by norm_num
  cluster := id
  hcluster := Function.surjective_id
  d ℓ i := if i = ℓ then 1 else 0
  hd_nonneg ℓ i := by split_ifs <;> norm_num
  hd_support ℓ i h := ite_eq_right_iff.mpr fun h' ↦ absurd h' h
  hd_sum ℓ := by fin_cases ℓ <;> simp

/-- Time-invariant complete loopless directed graph on `Fin 2`. -/
def completeTwoAgentEdges (_ : ℕ) : Set (Fin 2 × Fin 2) :=
  {p | p.1 ≠ p.2}

/-- `completeTwoAgentEdges` satisfies `PeriodicConnectivity B` for every `B : ℕ`. -/
theorem periodicConnectivity_completeTwoAgentEdges (B : ℕ) :
    PeriodicConnectivity B completeTwoAgentEdges := by
  rw [periodicConnectivity_iff]
  intro k m ℓ hmℓ
  exact ⟨k, Finset.left_mem_Icc.mpr (Nat.le_add_right k B), hmℓ⟩

/-- Zero-initialized threshold state $(V^0 = 0, r^0 = 0, r^{\mathrm{prev}} = 0,
\mathrm{silentSteps} = 0)$ on `Fin 2`. -/
def zeroInitThresholdState : DistVIThresholdState (Fin 2) (Fin 2) where
  core := { V := fun _ _ ↦ 0, r := fun _ _ ↦ 0 }
  rPrev := fun _ ↦ 0
  silentSteps := fun _ _ ↦ 0

private lemma clusterStates_thresholdCounterexampleMDP (ℓ : Fin 2) :
    clusterStates thresholdCounterexampleMDP.cluster ℓ = {ℓ} := by
  ext i
  simp [thresholdCounterexampleMDP]

private lemma defaultClusterOrder_thresholdCounterexampleMDP (ℓ : Fin 2) :
    defaultClusterOrder thresholdCounterexampleMDP ℓ = [ℓ] := by
  have hnodup := nodup_defaultClusterOrder thresholdCounterexampleMDP ℓ
  have hmem : ∀ i : Fin 2, i ∈ defaultClusterOrder thresholdCounterexampleMDP ℓ ↔ i = ℓ := by
    intro i
    rw [mem_defaultClusterOrder_iff, clusterStates_thresholdCounterexampleMDP,
      Finset.mem_singleton]
  cases hL : defaultClusterOrder thresholdCounterexampleMDP ℓ with
  | nil =>
    have hℓ := (hmem ℓ).mpr rfl
    simp [hL] at hℓ
  | cons a rest =>
    have ha : a = ℓ := (hmem a).mp (by simp [hL])
    subst ha
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons b rest' =>
        exfalso
        have hb : b = a := (hmem b).mp (by simp [hL])
        subst hb
        rw [hL, List.nodup_cons] at hnodup
        exact hnodup.1 (by simp)
    rw [hrest]

private lemma syncLocalBellmanOp_thresholdCounterexampleMDP (ℓ : Fin 2) (v : Fin 2 → ℝ)
    (r_ℓ : Fin 2 → ℝ) :
    syncLocalBellmanOp thresholdCounterexampleMDP ℓ v r_ℓ ℓ =
      (if ℓ = 0 then (1 : ℝ) else 0) + (1 / 2 : ℝ) * v ℓ := by
  have hact : ∀ u : Fin 2,
      localBellmanActionVal thresholdCounterexampleMDP ℓ v r_ℓ ℓ u =
        (if ℓ = 0 then (1 : ℝ) else 0) + (u.val : ℝ) + (1 / 2 : ℝ) * v ℓ := by
    intro u
    rw [localBellmanActionVal_eq_ite]
    simp only [thresholdCounterexampleMDP, id_eq, Fin.sum_univ_two, PMF.pure_apply,
      Fin.isValue]
    fin_cases ℓ <;> simp [Fin.isValue]
  rw [syncLocalBellmanOp_apply]
  apply le_antisymm
  · have hle := Finset.inf'_le
      (fun u : Fin 2 ↦ localBellmanActionVal thresholdCounterexampleMDP ℓ v r_ℓ ℓ u)
      (Finset.mem_univ (0 : Fin 2))
    have h0 := hact (0 : Fin 2)
    simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero] at h0
    exact hle.trans_eq h0
  · refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
    rw [hact u]
    have hu : (0 : ℝ) ≤ (u.val : ℝ) := Nat.cast_nonneg u.val
    linarith

private lemma agentUpdate_snd_thresholdCounterexampleMDP (ℓ : Fin 2) (v : Fin 2 → ℝ)
    (r_ℓ : Fin 2 → ℝ) :
    (agentUpdate thresholdCounterexampleMDP ℓ
      (defaultClusterOrder thresholdCounterexampleMDP ℓ) v r_ℓ).2 =
      (if ℓ = 0 then (1 : ℝ) else 0) + (1 / 2 : ℝ) * v ℓ := by
  rw [snd_agentUpdate, defaultClusterOrder_thresholdCounterexampleMDP, gaussSeidelUpdate_cons,
    gaussSeidelUpdate_nil, syncLocalBellmanOp_thresholdCounterexampleMDP]
  fin_cases ℓ <;> simp [thresholdCounterexampleMDP]

private lemma literalThresholdRun_invariant {B : ℕ} (hB : 1 ≤ B)
    {cThresh : ℝ} (hc : 2 ≤ cThresh) (k : ℕ) :
    let M := thresholdCounterexampleMDP
    let orders := defaultClusterOrder M
    let run := literalThresholdRun M orders completeTwoAgentEdges B cThresh zeroInitThresholdState
    (0 ≤ (run k).core.V 0 0 ∧ (run k).core.V 0 0 ≤ 2) ∧
    (run k).core.r 0 0 = (run k).core.V 0 0 ∧
    (run k).core.V 1 1 = 0 ∧
    (run k).core.r 1 1 = 0 ∧
    (run k).core.r 1 0 = 0 ∧
    (run k).rPrev 0 = 0 ∧
    (run k).rPrev 1 = 0 ∧
    (1 ≤ k → 1 ≤ (run k).core.V 0 0) := by
  classical
  induction k with
  | zero =>
    simp [literalThresholdRun_zero, zeroInitThresholdState]
  | succ k ih =>
    rcases ih with ⟨⟨hV0_lo, hV0_hi⟩, _, hV1, _, hr10, hrPrev0, hrPrev1, _⟩
    dsimp only at hV0_lo hV0_hi hV1 hr10 hrPrev0 hrPrev1 ⊢
    set M := thresholdCounterexampleMDP
    set orders := defaultClusterOrder M
    set run := literalThresholdRun M orders completeTwoAgentEdges B cThresh zeroInitThresholdState
    set rSelf : Fin 2 → ℝ := fun m ↦
      (agentUpdate M m (orders m) ((run k).core.V m) ((run k).core.r m)).2
    have hrSelf0 : rSelf 0 = 1 + (1 / 2 : ℝ) * (run k).core.V 0 0 := by
      dsimp only [rSelf, M, orders]
      rw [agentUpdate_snd_thresholdCounterexampleMDP]
      simp
    have hrSelf1 : rSelf 1 = 0 := by
      dsimp only [rSelf, M, orders]
      rw [agentUpdate_snd_thresholdCounterexampleMDP, hV1]
      simp
    have htx_empty :
        literalBroadcastEdges completeTwoAgentEdges B cThresh rSelf (run k).rPrev k = ∅ := by
      rw [literalBroadcastEdges_eq_of_pos hB]
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      rcases p with ⟨m, ℓ⟩
      fin_cases m
      · change |rSelf 0 - (run k).rPrev 0| ≤ cThresh
        rw [hrSelf0, hrPrev0, sub_zero, abs_of_nonneg (by linarith)]
        linarith
      · change |rSelf 1 - (run k).rPrev 1| ≤ cThresh
        rw [hrSelf1, hrPrev1, sub_zero, abs_zero]
        linarith
    have hV0_succ : (run (k + 1)).core.V 0 0 = 1 + (1 / 2 : ℝ) * (run k).core.V 0 0 := by
      simp only [run, literalThresholdRun_succ, literalThresholdStep_core, distVIStep_V]
      dsimp only [M, orders]
      rw [defaultClusterOrder_thresholdCounterexampleMDP, gaussSeidelUpdate_cons,
        gaussSeidelUpdate_nil, Function.update_self,
        syncLocalBellmanOp_thresholdCounterexampleMDP]
      simp
    have hV1_succ : (run (k + 1)).core.V 1 1 = 0 := by
      simp only [run, literalThresholdRun_succ, literalThresholdStep_core, distVIStep_V]
      dsimp only [M, orders]
      rw [defaultClusterOrder_thresholdCounterexampleMDP, gaussSeidelUpdate_cons,
        gaussSeidelUpdate_nil, Function.update_self,
        syncLocalBellmanOp_thresholdCounterexampleMDP, hV1]
      simp
    have hr00_succ : (run (k + 1)).core.r 0 0 = (run (k + 1)).core.V 0 0 := by
      simp only [run, literalThresholdRun_succ, literalThresholdStep_core, distVIStep_r_self]
      simp [M, thresholdCounterexampleMDP]
    have hr11_succ : (run (k + 1)).core.r 1 1 = 0 := by
      simp only [run, literalThresholdRun_succ, literalThresholdStep_core, distVIStep_r_self]
      rw [Fin.sum_univ_two]
      have hd10 : M.d 1 0 = 0 := rfl
      have hd11 : M.d 1 1 = 1 := rfl
      rw [hd10, hd11, zero_mul, one_mul, zero_add]
      simpa only [run, literalThresholdRun_succ, literalThresholdStep_core] using hV1_succ
    have hr10_succ : (run (k + 1)).core.r 1 0 = 0 := by
      simp only [run, literalThresholdRun_succ, literalThresholdStep_core]
      rw [distVIStep_r_of_ne M orders _ k (run k).core (by decide : (0 : Fin 2) ≠ 1)]
      change (if (0, 1) ∈
        literalBroadcastEdges completeTwoAgentEdges B cThresh rSelf (run k).rPrev k then
          _ else _) = 0
      rw [htx_empty]
      simpa using hr10
    have hrPrev0_succ : (run (k + 1)).rPrev 0 = 0 := by
      simp only [run, literalThresholdRun_succ, literalThresholdStep_def]
      change (if ∃ ℓ, (0, ℓ) ∈
        literalBroadcastEdges completeTwoAgentEdges B cThresh rSelf (run k).rPrev k then
          _ else _) = 0
      rw [htx_empty]
      simpa using hrPrev0
    have hrPrev1_succ : (run (k + 1)).rPrev 1 = 0 := by
      simp only [run, literalThresholdRun_succ, literalThresholdStep_def]
      change (if ∃ ℓ, (1, ℓ) ∈
        literalBroadcastEdges completeTwoAgentEdges B cThresh rSelf (run k).rPrev k then
          _ else _) = 0
      rw [htx_empty]
      simpa using hrPrev1
    refine ⟨⟨by linarith, by linarith⟩, hr00_succ, hV1_succ, hr11_succ, hr10_succ,
      hrPrev0_succ, hrPrev1_succ, fun _ ↦ by linarith⟩

/-- Disproof of the literal Algorithm 1 Step 11 broadcast rule (`main.tex:159, 206-207`):
on `thresholdCounterexampleMDP` with `defaultClusterOrder` and `completeTwoAgentEdges` (which
satisfies `PeriodicConnectivity B`), for every positive window `1 ≤ B` and threshold
`2 ≤ cThresh`, the local aggregate estimates `(run k).core.r ℓ` fail to converge to a common
consensus vector `rBar`. -/
theorem literal_threshold_fails_consensus_of_pos {B : ℕ} (hB : 1 ≤ B)
    {cThresh : ℝ} (hc : 2 ≤ cThresh) :
    let M := thresholdCounterexampleMDP
    let orders := defaultClusterOrder M
    let run := literalThresholdRun M orders completeTwoAgentEdges B cThresh zeroInitThresholdState
    (∀ ℓ, (orders ℓ).Nodup) ∧
    (∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ) ∧
    PeriodicConnectivity B completeTwoAgentEdges ∧
    ¬ ∃ rBar : Fin 2 → ℝ, ∀ ℓ : Fin 2,
      Tendsto (fun k ↦ (run k).core.r ℓ) atTop (𝓝 rBar) := by
  dsimp only
  refine ⟨fun ℓ ↦ nodup_defaultClusterOrder thresholdCounterexampleMDP ℓ,
    fun ℓ i hi ↦ (mem_defaultClusterOrder_iff thresholdCounterexampleMDP ℓ i).mpr hi,
    periodicConnectivity_completeTwoAgentEdges B, ?_⟩
  rintro ⟨rBar, hrBar⟩
  set M := thresholdCounterexampleMDP
  set orders := defaultClusterOrder M
  set run := literalThresholdRun M orders completeTwoAgentEdges B cThresh zeroInitThresholdState
  have hlim0 : Tendsto (fun k ↦ (run k).core.r 0 0) atTop (𝓝 (rBar 0)) :=
    (tendsto_pi_nhds.mp (hrBar 0)) 0
  have hlim1 : Tendsto (fun k ↦ (run k).core.r 1 0) atTop (𝓝 (rBar 0)) :=
    (tendsto_pi_nhds.mp (hrBar 1)) 0
  have hzero : (fun k ↦ (run k).core.r 1 0) = fun _ ↦ (0 : ℝ) :=
    funext fun k ↦ (literalThresholdRun_invariant hB hc k).2.2.2.2.1
  rw [hzero] at hlim1
  have hrBar0 : rBar 0 = 0 := tendsto_nhds_unique hlim1 tendsto_const_nhds
  have hge1 : ∀ᶠ k in atTop, (1 : ℝ) ≤ (run k).core.r 0 0 := by
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hinv := literalThresholdRun_invariant hB hc k
    rw [hinv.2.1]
    exact hinv.2.2.2.2.2.2.2 hk
  have hlim_ge1 : (1 : ℝ) ≤ rBar 0 := ge_of_tendsto hlim0 hge1
  linarith

/-- Specialization of `literal_threshold_fails_consensus_of_pos` to window `B = 1` and threshold
`cThresh = 10` (`main.tex:159, 206-207`). -/
theorem literal_threshold_fails_consensus :
    let M := thresholdCounterexampleMDP
    let orders := defaultClusterOrder M
    let run := literalThresholdRun M orders completeTwoAgentEdges 1 10 zeroInitThresholdState
    (∀ ℓ, (orders ℓ).Nodup) ∧
    (∀ ℓ, ∀ i ∈ clusterStates M.cluster ℓ, i ∈ orders ℓ) ∧
    PeriodicConnectivity 1 completeTwoAgentEdges ∧
    ¬ ∃ rBar : Fin 2 → ℝ, ∀ ℓ : Fin 2,
      Tendsto (fun k ↦ (run k).core.r ℓ) atTop (𝓝 rBar) :=
  literal_threshold_fails_consensus_of_pos (by decide) (by norm_num)

/-! ### Part 2: Non-Commutation of Summation and Pointwise Maximum (`main.tex:248-252, 266-267`) -/

private lemma sum_Icc_zero_one (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 0 1, f n = f 0 + f 1 := by
  have hIcc : Finset.Icc (0 : ℕ) 1 = {0, 1} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]

private lemma fin2_univ_sup' (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

/-- Counterexample to exchanging summation and pairwise maximum (`eq:delta_inf`,
`main.tex:248-252`): for $a = (1, 0)$ and $b = (0, 1)$,
$\sum_{n=0}^1 \max(a_n, b_n) = 2 \neq 1 = \max(\sum_{n=0}^1 a_n, \sum_{n=0}^1 b_n)$. -/
theorem sum_max_ne_max_sum_counterexample :
    ∃ (a b : ℕ → ℝ), (∀ n, 0 ≤ a n) ∧ (∀ n, 0 ≤ b n) ∧
      ∑ n ∈ Finset.Icc 0 1, max (a n) (b n) ≠
        max (∑ n ∈ Finset.Icc 0 1, a n) (∑ n ∈ Finset.Icc 0 1, b n) := by
  refine ⟨fun n ↦ if n = 0 then 1 else 0, fun n ↦ if n = 1 then 1 else 0,
    fun n ↦ by dsimp only; split_ifs <;> norm_num,
    fun n ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp only [sum_Icc_zero_one]
  norm_num

/-- Counterexample to exchanging summation and finite supremum (`eq:eps_ell_inf`,
`main.tex:266-267`): for $c_{m,n} = \mathbf{1}_{m = n}$ on $m, n \in \{0, 1\}$,
$\sum_{n=0}^1 \sup_m c_{m,n} = 2 \neq 1 = \sup_m \sum_{n=0}^1 c_{m,n}$. -/
theorem sum_sup_ne_sup_sum_counterexample :
    ∃ (c : Fin 2 → ℕ → ℝ), (∀ m n, 0 ≤ c m n) ∧
      ∑ n ∈ Finset.Icc 0 1,
          Finset.univ.sup' Finset.univ_nonempty (fun m : Fin 2 ↦ c m n) ≠
        Finset.univ.sup' Finset.univ_nonempty
          (fun m : Fin 2 ↦ ∑ n ∈ Finset.Icc 0 1, c m n) := by
  refine ⟨fun m n ↦ if m.val = n then 1 else 0,
    fun m n ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp only [sum_Icc_zero_one, fin2_univ_sup']
  norm_num

end Papers.arxiv_2303_10675
