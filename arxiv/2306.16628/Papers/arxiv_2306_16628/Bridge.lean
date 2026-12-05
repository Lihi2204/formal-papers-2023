module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Yongyuan Yu, "Convergence Analysis
   and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid: A Full
   Version", arXiv:2306.16628v1, https://arxiv.org/abs/2306.16628v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_16628/README.md.
-/

public import Papers.arxiv_2306_16628.Defs

import Mathlib.Tactic.Linarith

/-!
# Stochastic-Controllable Hitting Bridge, Equilibrium Stabilization, and $3 \times 3$ Witnesses

This module establishes the $1$-step/$2$-step Lyapunov criteria for uniform finite-time
reachability under $F$-CEG, the uniform transition probability lower bound connecting $F$-CEG
and $F$-SEG, the almost-sure finite-time hitting theorems (both $F$-controlled and uncontrolled
specializations), almost-sure trajectory stabilization upon entering the equilibrium edge set
$\Omega^*$, and concrete $3 \times 3$ Prisoner's Dilemma witnesses (both deterministic
`delta = 1` and strictly stochastic `delta = 1 / 2`).

## Main declarations

* `Papers.arxiv_2306_16628.exists_finiteTimeReachable_of_lyapunov`,
  `Papers.arxiv_2306_16628.exists_finiteTimeReachable_of_strict_lyapunov`: $1$-step/$2$-step
  Lyapunov criteria for `FiniteTimeReachable`.
* `Papers.arxiv_2306_16628.fixedSegKernel_singleton_ge_of_cegStep`,
  `Papers.arxiv_2306_16628.eq_of_fixedSegKernel_pos`,
  `Papers.arxiv_2306_16628.isKernelInvariant_fixedSegKernel_iff`,
  `Papers.arxiv_2306_16628.isKernelInvariant_fixedSet`: one-step transition lower bounds and
  kernel-invariance characterizations for `fixedSegKernel`.
* `Papers.arxiv_2306_16628.ae_reach_of_finiteTimeReachable`,
  `Papers.arxiv_2306_16628.hasLaw_ae_reach_of_finiteTimeReachable`,
  `Papers.arxiv_2306_16628.seg_ae_reach_of_finiteTimeReachable`,
  `Papers.arxiv_2306_16628.seg_hasLaw_ae_reach_of_finiteTimeReachable`: almost-sure finite-time
  hitting under $F$-SEG and uncontrolled SEG from finite-time CEG reachability.
* `Papers.arxiv_2306_16628.ae_stabilize_of_reach_equilibrium`,
  `Papers.arxiv_2306_16628.hasLaw_ae_stabilize_of_reach_equilibrium`,
  `Papers.arxiv_2306_16628.hasLaw_ae_converge_of_finiteTimeReachable_equilibrium`: almost-sure
  stabilization upon reaching $\Omega^*$.
* `Papers.arxiv_2306_16628.deterministicPdRule`,
  `Papers.arxiv_2306_16628.stochasticPdRule`,
  `Papers.arxiv_2306_16628.mixedThreeConfig`: $3 \times 3$ Prisoner's Dilemma witnesses
  demonstrating both deterministic (`delta = 1`) and strictly stochastic (`delta = 1 / 2`)
  non-vacuity.

## Source correspondence

* `main.tex` (`arXiv:2306.16628v1`):
  * Section II.B:
    `fixedSegKernel_singleton_ge_of_cegStep`, `ae_reach_of_finiteTimeReachable`,
    `hasLaw_ae_reach_of_finiteTimeReachable`, `seg_ae_reach_of_finiteTimeReachable`,
    `seg_hasLaw_ae_reach_of_finiteTimeReachable`.
  * Section III.B:
    `eq_self_of_fixedSegKernel_pos_of_isEquilibriumEdgeConfig`,
    `ae_stabilize_of_reach_equilibrium`, `hasLaw_ae_stabilize_of_reach_equilibrium`,
    `hasLaw_ae_converge_of_finiteTimeReachable_equilibrium`.
  * Section IV: `isKernelInvariant_fixedSet` and $F$-SEG bridge variants.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16628

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Multi-Step Lyapunov Reachability Criteria -/

section LyapunovReachability

private lemma cegTraj_mem_of_inv {pm : PayoffMatrix} {N M : ℕ} {F : Finset (Fin N × Fin M)}
    {A₂ : Set (StrategyConfig N M)}
    (hinv : ∀ s ∈ A₂, ∀ c : Fin N × Fin M → Fin N × Fin M,
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) → fixedCegStep pm F s c ∈ A₂)
    {s₀ : StrategyConfig N M} (hs₀ : s₀ ∈ A₂)
    (c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M)
    (hc : ∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s u)) (k : ℕ) :
    cegTraj pm F s₀ c k ∈ A₂ := by
  induction k with
  | zero => simp only [cegTraj_zero, hs₀]
  | succ k ih => simp only [cegTraj_succ]; exact hinv _ ih (c k _) (hc k _)

/-- $1$-step/$2$-step Lyapunov reachability criterion: if `A₂` is $F$-CEG invariant, `V ≤ B` on
`A₂` (`0 < B`), `V s = 0` implies `s ∈ A₁` on `A₂`, and every state in `A₂ \ A₁` admits a valid
$1$- or $2$-step control either entering `A₁` or strictly decreasing `V`, then `A₁` is
finite-time reachable from `A₂` in at most `2 * B` steps. -/
theorem exists_finiteTimeReachable_of_lyapunov (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (A₁ A₂ : Set (StrategyConfig N M)) (V : StrategyConfig N M → ℕ) (B : ℕ) (hB : 0 < B)
    (hV : ∀ s ∈ A₂, V s ≤ B) (hV0 : ∀ s ∈ A₂, V s = 0 → s ∈ A₁)
    (hinv : ∀ s ∈ A₂, ∀ c : Fin N × Fin M → Fin N × Fin M,
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) → fixedCegStep pm F s c ∈ A₂)
    (hstep : ∀ s ∈ A₂, s ∉ A₁ → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ∧
      ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
        (∀ t s' u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s' u)) ∧
        (Nat.rec s (fun t s' ↦ fixedCegStep pm F s' (c t s')) m ∈ A₁ ∨
          V (Nat.rec s (fun t s' ↦ fixedCegStep pm F s' (c t s')) m) < V s)) :
    FiniteTimeReachable pm F A₁ A₂ := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  let c₀ : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M := fun _ _ u ↦ (u.1 + 1, u.2)
  have hc₀ : ∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c₀ t s u) := by
    intro _ _ u
    rw [SimpleGraph.toroidalGridGraph_adj]
    exact Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩
  have hind : ∀ b : ℕ, ∀ s ∈ A₂, V s ≤ b → ∃ k ≤ 2 * b,
      ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
        (∀ t s' u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s' u)) ∧
        cegTraj pm F s c k ∈ A₁ := by
    intro b
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      intro s hsA₂ hVs
      by_cases hsA₁ : s ∈ A₁
      · exact ⟨0, Nat.zero_le _, c₀, hc₀, by simpa using hsA₁⟩
      · have hb_pos : 0 < b := by
          by_contra hb0
          have hVs0 : V s = 0 := by omega
          exact hsA₁ (hV0 s hsA₂ hVs0)
        obtain ⟨m, hm1, hm2, cm, hcm_adj, hcm_res⟩ := hstep s hsA₂ hsA₁
        simp only [← cegTraj_eq_rec] at hcm_res
        let s₁ := cegTraj pm F s cm m
        have hs₁A₂ : s₁ ∈ A₂ := cegTraj_mem_of_inv hinv hsA₂ cm hcm_adj m
        rcases hcm_res with hs₁A₁ | hVs₁
        · exact ⟨m, by omega, cm, hcm_adj, hs₁A₁⟩
        · have hVs₁_eq : V s₁ = V (cegTraj pm F s cm m) := rfl
          have hVs₁_le : V s₁ ≤ b - 1 := by omega
          have hb_lt : b - 1 < b := by omega
          obtain ⟨k₁, hk₁, crest, hcrest_adj, hcrest_mem⟩ :=
            ih (b - 1) hb_lt s₁ hs₁A₂ hVs₁_le
          let c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M :=
            fun t s' u ↦ if t < m then cm t s' u else crest (t - m) s' u
          have hc_adj : ∀ t s' u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s' u) := by
            intro t s' u; dsimp only [c]
            split_ifs <;> [exact hcm_adj t s' u; exact hcrest_adj (t - m) s' u]
          have hpref : cegTraj pm F s c m = s₁ :=
            cegTraj_congr m fun t ht ↦ by funext s' u; simp [c, ht]
          have hsuff : cegTraj pm F s c (m + k₁) = cegTraj pm F s₁ crest k₁ := by
            rw [cegTraj_add, hpref]
            refine cegTraj_congr k₁ fun t _ ↦ ?_
            funext s' u
            have hnot : ¬ m + t < m := by omega
            simp [c, hnot]
          refine ⟨m + k₁, by omega, c, hc_adj, ?_⟩
          rw [hsuff]
          exact hcrest_mem
  rw [finiteTimeReachable_def]
  refine ⟨2 * B, by omega, fun s₀ hs₀ ↦ ?_⟩
  obtain ⟨k, hk, c, hc_adj, hk_mem⟩ := hind B s₀ hs₀ (hV s₀ hs₀)
  exact ⟨k, hk, c, hc_adj, (cegTraj_eq_rec pm F s₀ c k).symm ▸ hk_mem⟩

/-- Strict $1$-step/$2$-step Lyapunov reachability criterion: when every state in `A₂ \ A₁`
strictly decreases `V` within $1$ or $2$ valid $F$-CEG steps, the boundary condition `V s = 0 →
s ∈ A₁` holds automatically and `A₁` is finite-time reachable from `A₂` in at most `2 * B`
steps. -/
theorem exists_finiteTimeReachable_of_strict_lyapunov (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (A₁ A₂ : Set (StrategyConfig N M)) (V : StrategyConfig N M → ℕ) (B : ℕ) (hB : 0 < B)
    (hV : ∀ s ∈ A₂, V s ≤ B)
    (hinv : ∀ s ∈ A₂, ∀ c : Fin N × Fin M → Fin N × Fin M,
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) → fixedCegStep pm F s c ∈ A₂)
    (hstep : ∀ s ∈ A₂, s ∉ A₁ → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ∧
      ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
        (∀ t s' u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s' u)) ∧
        V (Nat.rec s (fun t s' ↦ fixedCegStep pm F s' (c t s')) m) < V s) :
    FiniteTimeReachable pm F A₁ A₂ := by
  refine exists_finiteTimeReachable_of_lyapunov pm hN hM F A₁ A₂ V B hB hV ?_ hinv ?_
  · intro s hsA₂ hVs0
    by_contra hsA₁
    obtain ⟨m, _, _, c, _, hlt⟩ := hstep s hsA₂ hsA₁
    omega
  · intro s hsA₂ hsA₁
    obtain ⟨m, hm1, hm2, c, hc_adj, hlt⟩ := hstep s hsA₂ hsA₁
    exact ⟨m, hm1, hm2, c, hc_adj, Or.inr hlt⟩

end LyapunovReachability

/-! ### 2. Transition Bounds, Kernel Invariance, and Almost-Sure Hitting Bridge -/

section HittingBridge

/-- Positivity of the uniform one-step $F$-SEG transition lower bound `(min δ 1 / 4) ^ (N * M)`. -/
theorem segStepLowerBound_pos {N M : ℕ} (rule : ImitationRule N M) :
    0 < (min (ENNReal.ofReal rule.delta) 1 / 4) ^ (N * M) := by
  refine ENNReal.pow_pos (ENNReal.div_pos ?_ (by norm_num)) (N * M)
  exact (lt_min (ENNReal.ofReal_pos.mpr rule.deltaPos) zero_lt_one).ne'

/-- Lower bound on the one-step $F$-SEG transition probability along any valid $F$-CEG control
step `fixedCegStep rule.payoff F s c`. -/
theorem fixedSegKernel_singleton_ge_of_cegStep {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (t : ℕ) (s : StrategyConfig N M) (c : Fin N × Fin M → Fin N × Fin M)
    (hc : ∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) :
    (min (ENNReal.ofReal rule.delta) 1 / 4) ^ (N * M) ≤
      fixedSegKernel rule hN hM F t s {fixedCegStep rule.payoff F s c} := by
  rw [fixedSegKernel_apply_singleton]
  have hcard : (Finset.univ : Finset (Fin N × Fin M)).card = N * M := by simp
  rw [← hcard, ← Finset.prod_const]
  refine Finset.prod_le_prod fun u _ ↦ ?_
  by_cases hu : u ∈ F
  · simp only [fixedCegStep_apply, ite_eq_left hu, segNodeProb_of_mem rule hu, ite_true]
    calc min (ENNReal.ofReal rule.delta) 1 / 4
        ≤ 1 / 4 := ENNReal.div_le_div_right (min_le_right _ _) 4
      _ ≤ 1 := by norm_num
  · have hcu_mem : c u ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hc u)
    have hle_sum : pairImitateWeight rule t s u (c u)
        (fixedCegStep rule.payoff F s c u) ≤
        ∑ v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u,
          pairImitateWeight rule t s u v (fixedCegStep rule.payoff F s c u) :=
      Finset.single_le_sum
        (f := fun v ↦ pairImitateWeight rule t s u v (fixedCegStep rule.payoff F s c u))
        (fun _ _ ↦ bot_le) hcu_mem
    have hweight : min (ENNReal.ofReal rule.delta) 1 ≤
        pairImitateWeight rule t s u (c u) (fixedCegStep rule.payoff F s c u) := by
      by_cases hlt : payoff rule.payoff s u < payoff rule.payoff s (c u)
      · simp only [fixedCegStep_apply, ite_eq_right hu, cegNodeUpdate_of_lt rule.payoff s hlt,
          pairImitateWeight_def, ite_eq_left hlt, ite_true]
        have hdel : ENNReal.ofReal rule.delta ≤ ENNReal.ofReal (rule.prob t s u (c u)) :=
          ENNReal.ofReal_le_ofReal (rule.imitateLowerBound t s u (c u) (hc u) hlt)
        exact (min_le_left _ _).trans (hdel.trans le_self_add)
      · simp only [fixedCegStep_apply, ite_eq_right hu,
          cegNodeUpdate_of_le rule.payoff s (not_lt.mp hlt),
          pairImitateWeight_def, ite_eq_right hlt, ite_true]
        exact min_le_right _ _
    have hnode : segNodeProb rule F t s u (fixedCegStep rule.payoff F s c u) =
        (∑ v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u,
          pairImitateWeight rule t s u v (fixedCegStep rule.payoff F s c u)) / 4 := by
      rw [segNodeProb_def, ite_eq_right hu]
    rw [hnode]
    exact ENNReal.div_le_div_right (hweight.trans hle_sum) 4

/-- Characterization of positive-probability one-step $F$-SEG transitions: if `s'` has
strictly positive transition probability from `s` at time `t`, then every vertex `u` either keeps
`s u` or lies outside `F` and copies a neighbor with strictly higher payoff. -/
theorem eq_of_fixedSegKernel_pos {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (t : ℕ) (s s' : StrategyConfig N M)
    (hpos : 0 < fixedSegKernel rule hN hM F t s {s'}) :
    ∀ u, s' u = s u ∨
      (u ∉ F ∧ ∃ v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u,
        payoff rule.payoff s u < payoff rule.payoff s v ∧ s' u = s v) := by
  rw [fixedSegKernel_apply_singleton] at hpos
  intro u
  have hunode : 0 < segNodeProb rule F t s u (s' u) := by
    by_contra hle
    have hzero : segNodeProb rule F t s u (s' u) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hprod0 : ∏ w : Fin N × Fin M, segNodeProb rule F t s w (s' w) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u) hzero
    rw [hprod0] at hpos
    exact lt_irrefl 0 hpos
  by_cases hu : u ∈ F
  · rw [segNodeProb_of_mem rule hu] at hunode
    split_ifs at hunode with heq
    · exact Or.inl heq
    · exact False.elim (lt_irrefl 0 hunode)
  · rw [segNodeProb_def, ite_eq_right hu] at hunode
    have hsum_pos : 0 < ∑ v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u,
        pairImitateWeight rule t s u v (s' u) := by
      by_contra hle
      have hzero : ∑ v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u,
          pairImitateWeight rule t s u v (s' u) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
      rw [hzero, ENNReal.zero_div] at hunode
      exact lt_irrefl 0 hunode
    obtain ⟨v, hv_mem, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (pos_iff_ne_zero.mp hsum_pos)
    have hv_pos : 0 < pairImitateWeight rule t s u v (s' u) := pos_iff_ne_zero.mpr hv_ne
    by_cases hlt : payoff rule.payoff s u < payoff rule.payoff s v
    · by_cases hsv : s' u = s v
      · exact Or.inr ⟨hu, v, hv_mem, hlt, hsv⟩
      · by_cases hsu : s' u = s u
        · exact Or.inl hsu
        · simp only [pairImitateWeight_def, ite_eq_left hlt, ite_eq_right hsv, ite_eq_right hsu,
            add_zero] at hv_pos
          exact False.elim (lt_irrefl 0 hv_pos)
    · by_cases hsu : s' u = s u
      · exact Or.inl hsu
      · simp only [pairImitateWeight_def, ite_eq_right hlt, ite_eq_right hsu] at hv_pos
        exact False.elim (lt_irrefl 0 hv_pos)

/-- Characterization of `IsKernelInvariant` for `fixedSegKernel` in terms of positive-mass
singleton transitions. -/
theorem isKernelInvariant_fixedSegKernel_iff {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M)) (A₂ : Set (StrategyConfig N M)) :
    ProbabilityTheory.Kernel.IsKernelInvariant (fixedSegKernel rule hN hM F) A₂ ↔
      ∀ t s s', s ∈ A₂ → 0 < fixedSegKernel rule hN hM F t s {s'} → s' ∈ A₂ := by
  rw [ProbabilityTheory.Kernel.isKernelInvariant_iff]
  constructor
  · intro hinv t s s' hs hpos
    by_contra hs'
    have hle : fixedSegKernel rule hN hM F t s {s'} ≤
        fixedSegKernel rule hN hM F t s A₂ᶜ :=
      measure_mono (Set.singleton_subset_iff.mpr hs')
    rw [hinv t s hs] at hle
    exact (not_le.mpr hpos) hle
  · intro h t s hs
    have hdisj : ∀ s' ∈ A₂ᶜ, fixedSegKernel rule hN hM F t s {s'} = 0 := by
      intro s' hs'
      by_contra hne
      exact hs' (h t s s' hs (pos_iff_ne_zero.mpr hne))
    rw [fixedSegKernel_apply]
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    by_cases hs' : s' ∈ A₂ᶜ
    · rw [Set.indicator_of_mem hs', ← fixedSegKernel_apply_singleton]
      exact hdisj s' hs'
    · exact Set.indicator_of_notMem hs' _

/-- Any configuration set fixing the strategies on `F` is invariant under `fixedSegKernel`. -/
theorem isKernelInvariant_fixedSet {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M)) (g : Fin N × Fin M → Strategy) :
    ProbabilityTheory.Kernel.IsKernelInvariant (fixedSegKernel rule hN hM F)
      {s | ∀ u ∈ F, s u = g u} := by
  rw [isKernelInvariant_fixedSegKernel_iff]
  intro t s s' hs hpos u hu
  rcases eq_of_fixedSegKernel_pos rule hN hM F t s s' hpos u with heq | ⟨hnot, _⟩
  · exact heq.trans (hs u hu)
  · exact False.elim (hnot hu)

/-- Almost-sure finite-time hitting of `A₁` under $F$-SEG from uniform $F$-CEG reachability on a
kernel-invariant set `A₂` (canonical trajectory measure). -/
theorem ae_reach_of_finiteTimeReachable {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    {A₁ A₂ : Set (StrategyConfig N M)}
    (hinv : ProbabilityTheory.Kernel.IsKernelInvariant (fixedSegKernel rule hN hM F) A₂)
    (hreach : FiniteTimeReachable rule.payoff F A₁ A₂)
    (μ₀ : Measure (StrategyConfig N M)) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ A₂ᶜ = 0) :
    ∀ᵐ ω ∂(fixedSegTrajMeasure rule hN hM F μ₀), ∃ T : ℕ, ω T ∈ A₁ := by
  rw [finiteTimeReachable_def] at hreach
  obtain ⟨tStar, htStar, hceg⟩ := hreach
  have hA₁ : MeasurableSet A₁ := (Set.to_countable A₁).measurableSet
  have hA₂ : MeasurableSet A₂ := (Set.to_countable A₂).measurableSet
  let δK : ℝ≥0∞ := (min (ENNReal.ofReal rule.delta) 1 / 4) ^ (N * M)
  have hδK : 0 < δK := segStepLowerBound_pos rule
  rw [fixedSegTrajMeasure_def]
  refine ProbabilityTheory.Kernel.ae_exists_mem_of_step_reach
    (fixedSegKernel rule hN hM F) hA₁ hA₂ hinv htStar hδK (fun t₀ x hx ↦ ?_) μ₀ hμ₀
  obtain ⟨k, hk, c, hc_adj, hk_mem⟩ := hceg x hx
  refine Or.inr ⟨k, hk, fun j ↦ cegTraj rule.payoff F x c j.1,
    cegTraj_zero rule.payoff F x c, ?_, fun j ↦ ?_⟩
  · simpa [cegTraj_eq_rec] using hk_mem
  · simp only [cegTraj_succ]
    exact fixedSegKernel_singleton_ge_of_cegStep rule hN hM F (t₀ + j.1)
      (cegTraj rule.payoff F x c j.1) (c j.1 (cegTraj rule.payoff F x c j.1))
      (hc_adj j.1 (cegTraj rule.payoff F x c j.1))

/-- Almost-sure finite-time hitting of `A₁` under $F$-SEG from uniform $F$-CEG reachability on a
kernel-invariant set `A₂` for any process `S` having law `fixedSegTrajMeasure`. -/
theorem hasLaw_ae_reach_of_finiteTimeReachable {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule hN hM F μ₀) P)
    {A₁ A₂ : Set (StrategyConfig N M)}
    (hinv : ProbabilityTheory.Kernel.IsKernelInvariant (fixedSegKernel rule hN hM F) A₂)
    (hreach : FiniteTimeReachable rule.payoff F A₁ A₂)
    (hμ₀ : μ₀ A₂ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, S T ω ∈ A₁ := by
  have hm : MeasurableSet {w : ℕ → StrategyConfig N M | ∃ T : ℕ, w T ∈ A₁} := by
    have hA₁ : MeasurableSet A₁ := (Set.to_countable A₁).measurableSet
    convert MeasurableSet.iUnion fun T : ℕ ↦ hA₁.preimage (measurable_pi_apply T) using 1
    ext w; simp
  exact (hS.ae_iff (measurableSet_setOfPred.1 hm)).2
    (ae_reach_of_finiteTimeReachable rule hN hM F hinv hreach μ₀ hμ₀)

/-- Dirac initial-state specialization of `ae_reach_of_finiteTimeReachable`. -/
theorem ae_reach_of_finiteTimeReachable_dirac {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    {A₁ A₂ : Set (StrategyConfig N M)}
    (hinv : ProbabilityTheory.Kernel.IsKernelInvariant (fixedSegKernel rule hN hM F) A₂)
    (hreach : FiniteTimeReachable rule.payoff F A₁ A₂)
    {s₀ : StrategyConfig N M} (hs₀ : s₀ ∈ A₂) :
    ∀ᵐ ω ∂(fixedSegTrajMeasure rule hN hM F (Measure.dirac s₀)), ∃ T : ℕ, ω T ∈ A₁ := by
  refine ae_reach_of_finiteTimeReachable rule hN hM F hinv hreach (Measure.dirac s₀) ?_
  have hA₂ : MeasurableSet A₂ := (Set.to_countable A₂).measurableSet
  rw [Measure.dirac_apply' _ hA₂.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hs₀)]

/-- Uncontrolled SEG specialization of `ae_reach_of_finiteTimeReachable`: if `A₂` is invariant
under `segKernel` and `A₁` is finite-time reachable from `A₂` under uncontrolled CEG (`F = ∅`),
then `A₁` is reached in finite time almost surely under `segTrajMeasure`. -/
theorem seg_ae_reach_of_finiteTimeReachable {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) {A₁ A₂ : Set (StrategyConfig N M)}
    (hinv : ProbabilityTheory.Kernel.IsKernelInvariant (segKernel rule hN hM) A₂)
    (hreach : FiniteTimeReachable rule.payoff ∅ A₁ A₂)
    (μ₀ : Measure (StrategyConfig N M)) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ A₂ᶜ = 0) :
    ∀ᵐ ω ∂(segTrajMeasure rule hN hM μ₀), ∃ T : ℕ, ω T ∈ A₁ :=
  ae_reach_of_finiteTimeReachable rule hN hM ∅ hinv hreach μ₀ hμ₀

/-- Uncontrolled SEG specialization of `hasLaw_ae_reach_of_finiteTimeReachable` for any process
`S` having law `segTrajMeasure`. -/
theorem seg_hasLaw_ae_reach_of_finiteTimeReachable {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P)
    {A₁ A₂ : Set (StrategyConfig N M)}
    (hinv : ProbabilityTheory.Kernel.IsKernelInvariant (segKernel rule hN hM) A₂)
    (hreach : FiniteTimeReachable rule.payoff ∅ A₁ A₂)
    (hμ₀ : μ₀ A₂ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, S T ω ∈ A₁ :=
  hasLaw_ae_reach_of_finiteTimeReachable rule hN hM ∅ hS hinv hreach hμ₀

end HittingBridge

/-! ### 3. Stabilization on Equilibrium Edge Configurations -/

section EquilibriumStabilization

/-- Any configuration in the equilibrium edge set $\Omega^*$ has no positive-probability
transition to a distinct configuration under `fixedSegKernel`. -/
theorem eq_self_of_fixedSegKernel_pos_of_isEquilibriumEdgeConfig {N M : ℕ}
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (t : ℕ) {s s' : StrategyConfig N M}
    (heq : IsEquilibriumEdgeConfig rule.payoff s)
    (hpos : 0 < fixedSegKernel rule hN hM F t s {s'}) :
    s' = s := by
  funext u
  rcases eq_of_fixedSegKernel_pos rule hN hM F t s s' hpos u with hu | ⟨_, v, hv_mem, hlt, hsv⟩
  · exact hu
  · by_cases huv_eq : s u = s v
    · exact hsv.trans huv_eq.symm
    · have hadj : (SimpleGraph.toroidalGridGraph N M).Adj u v :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hv_mem
      have hpay : payoff rule.payoff s u = payoff rule.payoff s v :=
        isEquilibriumEdgeConfig_iff.mp heq u v hadj huv_eq
      rw [hpay] at hlt
      exact False.elim (lt_irrefl _ hlt)

/-- Almost-sure stabilization upon entering $\Omega^*$ (canonical trajectory measure). -/
theorem ae_stabilize_of_reach_equilibrium {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (μ₀ : Measure (StrategyConfig N M)) [IsProbabilityMeasure μ₀] :
    ∀ᵐ ω ∂(fixedSegTrajMeasure rule hN hM F μ₀),
      ∀ T : ℕ, IsEquilibriumEdgeConfig rule.payoff (ω T) → ∀ t ≥ T, ω t = ω T := by
  have hae : ∀ᵐ ω ∂(fixedSegTrajMeasure rule hN hM F μ₀),
      ∀ t : ℕ, 0 < fixedSegKernel rule hN hM F t (ω t) {ω (t + 1)} := by
    rw [fixedSegTrajMeasure_def]
    exact ProbabilityTheory.Kernel.ae_forall_transition_pos_of_countable
      (fixedSegKernel rule hN hM F) μ₀
  filter_upwards [hae] with ω hpos T hT t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hTd : ω (T + d) = ω T := ih (Nat.le_add_right T d)
    have hstep : ω (T + d + 1) = ω (T + d) :=
      eq_self_of_fixedSegKernel_pos_of_isEquilibriumEdgeConfig rule hN hM F (T + d)
        (hTd ▸ hT) (hpos (T + d))
    exact hstep.trans hTd

/-- Almost-sure stabilization upon entering $\Omega^*$ for any process `S` having law
`fixedSegTrajMeasure`. -/
theorem hasLaw_ae_stabilize_of_reach_equilibrium {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule hN hM F μ₀) P) :
    ∀ᵐ ω ∂P, ∀ T : ℕ, IsEquilibriumEdgeConfig rule.payoff (S T ω) → ∀ t ≥ T, S t ω = S T ω := by
  let A : Set (ℕ → StrategyConfig N M) :=
    {w | ∀ T : ℕ, IsEquilibriumEdgeConfig rule.payoff (w T) → ∀ t ≥ T, w t = w T}
  have hm : MeasurableSet A := by
    have heq : A = ⋂ T : ℕ, ⋂ t : ℕ,
        (fun w : ℕ → StrategyConfig N M ↦ (w T, w t)) ⁻¹'
          {q : StrategyConfig N M × StrategyConfig N M |
            IsEquilibriumEdgeConfig rule.payoff q.1 ∧ T ≤ t → q.2 = q.1} := by
      ext w
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, and_imp]
      exact ⟨fun h T t hT ht ↦ h T hT t ht, fun h T hT t ht ↦ h T t hT ht⟩
    rw [heq]
    refine MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun t ↦ ?_
    exact ((measurable_pi_apply T).prodMk (measurable_pi_apply t))
      (Set.to_countable _).measurableSet
  exact (hS.ae_iff (measurableSet_setOfPred.1 hm)).2
    (ae_stabilize_of_reach_equilibrium rule hN hM F μ₀)

/-- Combined finite-time hitting and stabilization theorem: if `Ω*` is finite-time reachable from
an invariant set `A₂` under $F$-CEG and `μ₀ A₂ᶜ = 0`, then almost every process trajectory
reaches `Ω*` in finite time and remains constant thereafter. -/
theorem hasLaw_ae_converge_of_finiteTimeReachable_equilibrium {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (F : Finset (Fin N × Fin M)) {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule hN hM F μ₀) P)
    {A₂ : Set (StrategyConfig N M)}
    (hinv : ProbabilityTheory.Kernel.IsKernelInvariant (fixedSegKernel rule hN hM F) A₂)
    (hreach : FiniteTimeReachable rule.payoff F
      {s | IsEquilibriumEdgeConfig rule.payoff s} A₂)
    (hμ₀ : μ₀ A₂ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ,
      (∀ t ≥ T, S t ω = S T ω) ∧ IsEquilibriumEdgeConfig rule.payoff (S T ω) := by
  have h1 := hasLaw_ae_reach_of_finiteTimeReachable rule hN hM F hS hinv hreach hμ₀
  have h2 := hasLaw_ae_stabilize_of_reach_equilibrium rule hN hM F hS
  filter_upwards [h1, h2] with ω ⟨T, hT⟩ hstab
  exact ⟨T, hstab T hT, hT⟩

end EquilibriumStabilization

/-! ### 4. Intended-Domain $3 \times 3$ Non-Vacuity Witnesses -/

section Witnesses

/-- Deterministic Prisoner's Dilemma imitation rule on a $3 \times 3$ toroidal grid with payoff
entries `p1 = 10, p2 = 0, p3 = 11, p4 = 1` and imitation lower bound `delta = 1`. -/
noncomputable def deterministicPdRule : ImitationRule 3 3 where
  payoff := ⟨10, 0, 11, 1⟩
  delta := 1
  deltaPos := zero_lt_one
  prob := fun _ s u v ↦
    if payoff ⟨10, 0, 11, 1⟩ s u < payoff ⟨10, 0, 11, 1⟩ s v then 1 else 0
  nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  imitateLowerBound := fun _ s u v _ hlt ↦ by simp [hlt]

/-- Definitional unfolding of `deterministicPdRule`. -/
theorem deterministicPdRule_def :
    deterministicPdRule =
      { payoff := ⟨10, 0, 11, 1⟩
        delta := 1
        deltaPos := zero_lt_one
        prob := fun _ s u v ↦
          if payoff ⟨10, 0, 11, 1⟩ s u < payoff ⟨10, 0, 11, 1⟩ s v then 1 else 0
        nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
        leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
        imitateLowerBound := fun _ s u v _ hlt ↦ by simp [hlt] } := by rfl

/-- Evaluation of `deterministicPdRule.payoff`. -/
@[simp, grind =] theorem deterministicPdRule_payoff :
    deterministicPdRule.payoff = ⟨10, 0, 11, 1⟩ := by rfl

/-- Evaluation of `deterministicPdRule.delta`. -/
@[simp, grind =] theorem deterministicPdRule_delta : deterministicPdRule.delta = 1 := by rfl

/-- Strictly stochastic Prisoner's Dilemma imitation rule on a $3 \times 3$ toroidal grid with
payoff entries `p1 = 10, p2 = 0, p3 = 11, p4 = 1` and imitation lower bound `delta = 1 / 2`. -/
noncomputable def stochasticPdRule : ImitationRule 3 3 where
  payoff := ⟨10, 0, 11, 1⟩
  delta := 1 / 2
  deltaPos := by norm_num
  prob := fun _ s u v ↦
    if payoff ⟨10, 0, 11, 1⟩ s u < payoff ⟨10, 0, 11, 1⟩ s v then 1 / 2 else 0
  nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  imitateLowerBound := fun _ s u v _ hlt ↦ by simp [hlt]

/-- Definitional unfolding of `stochasticPdRule`. -/
theorem stochasticPdRule_def :
    stochasticPdRule =
      { payoff := ⟨10, 0, 11, 1⟩
        delta := 1 / 2
        deltaPos := by norm_num
        prob := fun _ s u v ↦
          if payoff ⟨10, 0, 11, 1⟩ s u < payoff ⟨10, 0, 11, 1⟩ s v then 1 / 2 else 0
        nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
        leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
        imitateLowerBound := fun _ s u v _ hlt ↦ by simp [hlt] } := by rfl

/-- Evaluation of `stochasticPdRule.payoff`. -/
@[simp, grind =] theorem stochasticPdRule_payoff : stochasticPdRule.payoff = ⟨10, 0, 11, 1⟩ := by
  rfl

/-- Evaluation of `stochasticPdRule.delta`. -/
@[simp, grind =] theorem stochasticPdRule_delta : stochasticPdRule.delta = 1 / 2 := by rfl

/-- `stochasticPdRule` witnesses a strictly interior lower bound `0 < delta < 1`. -/
theorem stochasticPdRule_delta_mem_Ioo :
    0 < stochasticPdRule.delta ∧ stochasticPdRule.delta < 1 := by norm_num

/-- A mixed $3 \times 3$ strategy configuration with a single cooperator at `(0, 0)`. -/
@[expose]
def mixedThreeConfig : StrategyConfig 3 3 :=
  fun u ↦ if u = (0, 0) then Strategy.C else Strategy.D

/-- Definitional unfolding of `mixedThreeConfig`. -/
theorem mixedThreeConfig_def :
    mixedThreeConfig = fun u : Fin 3 × Fin 3 ↦ if u = (0, 0) then Strategy.C else Strategy.D := by
  rfl

/-- Pointwise evaluation of `mixedThreeConfig`. -/
@[simp, grind =] theorem mixedThreeConfig_apply (u : Fin 3 × Fin 3) :
    mixedThreeConfig u = if u = (0, 0) then Strategy.C else Strategy.D := by rfl

/-- Benchmark: `allC 3 3` belongs to the equilibrium edge set for `deterministicPdRule.payoff`. -/
theorem allC_three_isEquilibriumEdgeConfig :
    IsEquilibriumEdgeConfig deterministicPdRule.payoff (allC 3 3) :=
  isEquilibriumEdgeConfig_allC deterministicPdRule.payoff 3 3

/-- Benchmark: `allD 3 3` belongs to the equilibrium edge set for `deterministicPdRule.payoff`. -/
theorem allD_three_isEquilibriumEdgeConfig :
    IsEquilibriumEdgeConfig deterministicPdRule.payoff (allD 3 3) :=
  isEquilibriumEdgeConfig_allD deterministicPdRule.payoff 3 3

/-- Negative benchmark: `mixedThreeConfig` does not belong to the equilibrium edge set for
`deterministicPdRule.payoff`, since `(0, 0)` (cooperator) has payoff `0` while its neighbor
`(0, 1)` (defector) has payoff `14`. -/
theorem not_mixedThreeConfig_isEquilibriumEdgeConfig :
    ¬ IsEquilibriumEdgeConfig deterministicPdRule.payoff mixedThreeConfig := by
  intro heq
  have hadj : (SimpleGraph.toroidalGridGraph 3 3).Adj (0, 0) (0, 1) := by
    rw [SimpleGraph.toroidalGridGraph_adj]
    exact Or.inr ⟨rfl, SimpleGraph.cycleStep_add_one (by omega) 0⟩
  have hne : mixedThreeConfig (0, 0) ≠ mixedThreeConfig (0, 1) := by decide
  have hpay := isEquilibriumEdgeConfig_iff.mp heq (0, 0) (0, 1) hadj hne
  have h00 : coopNeighborCount mixedThreeConfig (0, 0) = 0 := by decide
  have h01 : coopNeighborCount mixedThreeConfig (0, 1) = 1 := by decide
  have hc00 : mixedThreeConfig (0, 0) = Strategy.C := by decide
  have hd01 : mixedThreeConfig (0, 1) = Strategy.D := by decide
  rw [payoff_coop _ _ _ hc00, payoff_defect _ _ _ hd01, h00, h01] at hpay
  norm_num at hpay

private lemma mixedThreeConfig_exists_cegStep_allD :
    ∃ c : Fin 3 × Fin 3 → Fin 3 × Fin 3,
      (∀ u, (SimpleGraph.toroidalGridGraph 3 3).Adj u (c u)) ∧
      fixedCegStep ⟨10, 0, 11, 1⟩ ∅ mixedThreeConfig c = allD 3 3 := by
  let c : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun u ↦ (u.1, u.2 + 1)
  have hc : ∀ u, (SimpleGraph.toroidalGridGraph 3 3).Adj u (c u) := fun u ↦ by
    rw [SimpleGraph.toroidalGridGraph_adj]
    exact Or.inr ⟨rfl, SimpleGraph.cycleStep_add_one (by omega) u.2⟩
  refine ⟨c, hc, funext fun u ↦ ?_⟩
  simp only [fixedCegStep_apply, Finset.notMem_empty, ite_false, allD_apply]
  by_cases hu : u = (0, 0)
  · subst hu
    have h00 : coopNeighborCount mixedThreeConfig (0, 0) = 0 := by decide
    have h01 : coopNeighborCount mixedThreeConfig (c (0, 0)) = 1 := by decide
    have hc00 : mixedThreeConfig (0, 0) = Strategy.C := by decide
    have hd01 : mixedThreeConfig (c (0, 0)) = Strategy.D := by decide
    have hlt : payoff ⟨10, 0, 11, 1⟩ mixedThreeConfig (0, 0) <
        payoff ⟨10, 0, 11, 1⟩ mixedThreeConfig (c (0, 0)) := by
      rw [payoff_coop _ _ _ hc00, payoff_defect _ _ _ hd01, h00, h01]; norm_num
    rw [cegNodeUpdate_of_lt _ _ hlt, hd01]
  · have hdu : mixedThreeConfig u = Strategy.D := by simp [mixedThreeConfig_apply, hu]
    by_cases hcu : c u = (0, 0)
    · have h00 : coopNeighborCount mixedThreeConfig (c u) = 0 := by rw [hcu]; decide
      have hc00 : mixedThreeConfig (c u) = Strategy.C := by rw [hcu]; decide
      have hge1 := one_le_coopNeighborCount_of_adj_coop mixedThreeConfig (hc u).symm hc00
      have hle4 := coopNeighborCount_le_four (by omega) (by omega) mixedThreeConfig u
      have hle : payoff ⟨10, 0, 11, 1⟩ mixedThreeConfig (c u) ≤
          payoff ⟨10, 0, 11, 1⟩ mixedThreeConfig u := by
        rw [payoff_coop _ _ _ hc00, payoff_defect _ _ _ hdu, h00]
        have : (1 : ℝ) ≤ coopNeighborCount mixedThreeConfig u := by exact_mod_cast hge1
        have : (coopNeighborCount mixedThreeConfig u : ℝ) ≤ 4 := by exact_mod_cast hle4
        simp only [Nat.cast_zero]; linarith
      rw [cegNodeUpdate_of_le _ _ hle, hdu]
    · have hdcu : mixedThreeConfig (c u) = Strategy.D := by simp [mixedThreeConfig_apply, hcu]
      rw [cegNodeUpdate_def]; split_ifs <;> assumption

/-- Non-vacuity benchmark for `segKernel` under `deterministicPdRule`: starting from
`mixedThreeConfig`, `allD 3 3` is reached in a single step with strictly positive probability. -/
theorem mixedThreeConfig_oneStep_to_allD :
    0 < segKernel deterministicPdRule (by omega) (by omega) 0 mixedThreeConfig {allD 3 3} := by
  obtain ⟨c, hc, hceg⟩ := mixedThreeConfig_exists_cegStep_allD
  have hge := fixedSegKernel_singleton_ge_of_cegStep deterministicPdRule
    (by omega) (by omega) ∅ 0 mixedThreeConfig c hc
  rw [deterministicPdRule_payoff, hceg] at hge
  exact lt_of_lt_of_le (segStepLowerBound_pos deterministicPdRule) hge

/-- Non-vacuity benchmark for `segKernel` under `stochasticPdRule` (`delta = 1 / 2`): starting
from `mixedThreeConfig`, `allD 3 3` is reached in a single step with strictly positive
probability. -/
theorem mixedThreeConfig_oneStep_to_allD_stochastic :
    0 < segKernel stochasticPdRule (by omega) (by omega) 0 mixedThreeConfig {allD 3 3} := by
  obtain ⟨c, hc, hceg⟩ := mixedThreeConfig_exists_cegStep_allD
  have hge := fixedSegKernel_singleton_ge_of_cegStep stochasticPdRule
    (by omega) (by omega) ∅ 0 mixedThreeConfig c hc
  rw [stochasticPdRule_payoff, hceg] at hge
  exact lt_of_lt_of_le (segStepLowerBound_pos stochasticPdRule) hge

end Witnesses

end Papers.arxiv_2306_16628
