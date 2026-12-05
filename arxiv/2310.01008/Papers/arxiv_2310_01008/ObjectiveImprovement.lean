module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Arthur Dumas, Sven
   Schewe, "An Objective Improvement Approach to Solving Discounted Payoff Games",
   arXiv:2310.01008, https://arxiv.org/abs/2310.01008, DOI:
   https://doi.org/10.4204/EPTCS.390.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01008.Polytope

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# General Objective Improvement Algorithm and Better-Strategy Theorems

This module formalizes Section 4 (`General Objective Improvement`, `sec:general`), Sections
5.1–5.3 (`Choosing Better Strategies`, `sec:choose`), and the biased-offset improvement theorem of
Section 5.4 (`ssec:sharpeing`) of Dell'Erba, Dumas, and Schewe,
*An Objective Improvement Approach to Solving Discounted Payoff Games* (`arXiv:2310.01008`).

## Main definitions

- `DiscountedPayoffGame.IsBetterStrategy`: Strategy $\sigma'$ is better than $\sigma$ iff its
  minimal objective value over $H$ is strictly smaller than that of $\sigma$.
- `DiscountedPayoffGame.algTrace`, `objectiveImprovementRun`: Algorithm 1 (Objective Improvement)
  parametrized by any valid LP solver and any strategy-improvement oracle.
- `DiscountedPayoffGame.HasNoLocalImprovement`: Absence of local improvements of $\sigma$ at
  valuation `val`.
- `DiscountedPayoffGame.staleEdges`, `IsAdequateStaleEdgeSet`, `defaultStaleEdgeSet`,
  `staleSubgame`: Stale edges $S_{\mathrm{val}}^\sigma$, adequate edge subsets
  $E_{\mathrm{val}}^\sigma$, and the restricted DPG $\mathcal{G}'$.

## Main results

- `DiscountedPayoffGame.obs_nonneg` (Observation 1): Non-negativity of
  $f_\sigma(\mathrm{val})$ at Line 6 of Algorithm 1.
- `DiscountedPayoffGame.obs_zero_strategy` (Observation 2):
  $f_\sigma(\mathrm{val}) = 0$ implies every $(v, \sigma(v))$ is sharp and `val` defines strategies
  for both players.
- `DiscountedPayoffGame.thm_main` (Theorem 1): Co-optimality implies
  $f_\sigma(\mathrm{val}) = 0$, and defining $\sigma$ at Line 6 implies $\sigma$ is co-optimal and
  $\mathrm{val} = \mathrm{val}(\mathcal{G})$.
- `DiscountedPayoffGame.cor_algorithm_terminates_correct` (Corollary 1, Section 4): Algorithm 1
  always terminates in finitely many steps with the exact game valuation $\mathrm{val}(\mathcal{G})$
  and a co-optimal strategy.
- `DiscountedPayoffGame.lem_better` (Lemma 1): Local/global improvement
  $f_{\sigma'}(\mathrm{val}) < f_\sigma(\mathrm{val})$ implies $\sigma'$ is better than $\sigma$.
- `DiscountedPayoffGame.obs_stalegame` (Observation 3): Restricting to an
  adequate stale edge set $E_{\mathrm{val}}^\sigma$ yields a valid DPG.
- `DiscountedPayoffGame.lem_stale` (Lemma 2): Without local improvements and
  before termination, a better strategy exists using only edges in $E_{\mathrm{val}}^\sigma$.
- `DiscountedPayoffGame.thm_improve` (Theorem 2) and
  `DiscountedPayoffGame.thm_biased_improve` (Theorem 3, Section 5.4): For improving DPGs (with
  uniform or positive biased offset weights $\alpha_e > 0$), a better strategy in
  $E_{\mathrm{val}}^\sigma$ strictly improves upon $f'_\sigma(\mathrm{val})$ at a neighbouring
  valuation $\mathrm{val}''$.
-/

public section

namespace Papers.arxiv_2310_01008

namespace DiscountedPayoffGame

variable {V : Type*} [Fintype V]

/-! ### Section 4: Observations 1–2, Theorem 1, Better Strategies, and Algorithm 1 -/

/-- Weighted version of Observation 1: at any solution of $H$ (in particular
at Line 6 of Algorithm 1), the biased objective value $f'_\sigma(\mathrm{val})$ is non-negative. -/
theorem obs_nonneg_weighted {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) (σ : G.JointStrategy) {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal α σ val) : 0 ≤ G.weightedObjFun α σ val :=
  G.weightedObjFun_nonneg (fun e he ↦ le_of_lt (hα e he)) σ hopt.isOptimal.satisfiesH

/-- **Observation 1**: At Line 6 of Algorithm 1, the value of
$f_\sigma(\mathrm{val})$ is non-negative. -/
theorem obs_nonneg {G : DiscountedPayoffGame V} (σ : G.JointStrategy) {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal (fun _ ↦ 1) σ val) : 0 ≤ G.objFun σ val := by
  simpa using obs_nonneg_weighted (fun _ _ ↦ zero_lt_one) σ hopt

/-- Weighted version of Observation 2: if $\mathrm{val}$ solves $H$ and
$f'_\sigma(\mathrm{val}) = 0$, then every edge $(v, \sigma(v))$ is sharp and $\mathrm{val}$
defines strategies for both players. -/
theorem obs_zero_strategy_weighted {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) (σ : G.JointStrategy) {val : V → ℝ}
    (hH : G.SatisfiesH val) (hzero : G.weightedObjFun α σ val = 0) :
    G.DefinesStrategy val σ ∧ G.DefinesStrategies val := by
  have hnonneg : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ G.weightedOffset α val (v, σ.toFun v) := by
    intro v _
    rw [weightedOffset_eq]
    exact mul_nonneg (le_of_lt (hα _ (σ.mem_edges v)))
      ((satisfiesH_iff G val).mp hH _ (σ.mem_edges v))
  rw [weightedObjFun_eq_sum] at hzero
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
  have hdef : G.DefinesStrategy val σ := by
    rw [definesStrategy_iff]
    intro v
    have hv0 := hall v (Finset.mem_univ v)
    exact (G.weightedOffset_eq_zero_iff (hα _ (σ.mem_edges v))).mp hv0
  exact ⟨hdef, (definesStrategies_iff_exists_definesStrategy G val).mpr ⟨σ, hdef⟩⟩

/-- **Observation 2**: If, for a solution $\mathrm{val}$ of $H$,
$f_\sigma(\mathrm{val}) = 0$ holds, then for every vertex $v \in V$ the inequation
$I_{(v, \sigma(v))}$ is sharp, and $\mathrm{val}$ defines strategies for both players (in
particular $\sigma$). -/
theorem obs_zero_strategy {G : DiscountedPayoffGame V} (σ : G.JointStrategy) {val : V → ℝ}
    (hH : G.SatisfiesH val) (hzero : G.objFun σ val = 0) :
    G.DefinesStrategy val σ ∧ G.DefinesStrategies val := by
  have hzero' : G.weightedObjFun (fun _ ↦ 1) σ val = 0 := by simpa using hzero
  exact obs_zero_strategy_weighted (fun _ _ ↦ zero_lt_one) σ hH hzero'

/-- Weighted version of Theorem 1. -/
theorem thm_main_weighted {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) (σ : G.JointStrategy) {val : V → ℝ}
    (hopt : G.IsOptimalVal α σ val) :
    (σ.IsCoOptimal → G.weightedObjFun α σ val = 0) ∧
    (G.DefinesStrategy val σ → σ.IsCoOptimal ∧ val = G.gameVal) := by
  constructor
  · intro hcoopt
    have hzero_game : G.weightedObjFun α σ G.gameVal = 0 := by
      rw [weightedObjFun_eq_sum]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [weightedOffset_eq, (isCoOptimal_iff_offset_eq_zero σ).mp hcoopt v, mul_zero]
    have hle : G.weightedObjFun α σ val ≤ G.weightedObjFun α σ G.gameVal :=
      hopt.le_of_satisfiesH G.gameVal_satisfiesH
    have hge : 0 ≤ G.weightedObjFun α σ val :=
      G.weightedObjFun_nonneg (fun e he ↦ le_of_lt (hα e he)) σ hopt.satisfiesH
    linarith
  · intro hdef
    have hval_eq : val = G.gameVal :=
      G.eq_gameVal_of_satisfiesH_of_definesStrategies hopt.satisfiesH
        ((definesStrategies_iff_exists_definesStrategy G val).mpr ⟨σ, hdef⟩)
    refine ⟨?_, hval_eq⟩
    rw [isCoOptimal_iff_offset_eq_zero]
    intro v
    rw [← hval_eq]
    exact (definesStrategy_iff G val σ).mp hdef v

/-- **Theorem 1**:
1. If $\sigma$ describes co-optimal strategies, then $f_\sigma(\mathrm{val}) = 0$ holds at Line 6
   of Algorithm 1.
2. If $\mathrm{val}$ defines strategies for both players joint in $\sigma$ at Line 6 of Algorithm 1,
   then $\sigma$ is co-optimal and $\mathrm{val}$ is the valuation of $\mathcal{G}$. -/
theorem thm_main {G : DiscountedPayoffGame V} (σ : G.JointStrategy) {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal (fun _ ↦ 1) σ val) :
    (σ.IsCoOptimal → G.objFun σ val = 0) ∧
    (G.DefinesStrategy val σ → σ.IsCoOptimal ∧ val = G.gameVal) := by
  simpa using thm_main_weighted (fun _ _ ↦ zero_lt_one) σ hopt.isOptimal

/-- Any two optimal valuations for the same objective $f'_\sigma$ on $H$ attain the same objective
value. -/
theorem IsOptimalVal.objFun_eq {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    {σ : G.JointStrategy} {val₁ val₂ : V → ℝ}
    (h₁ : G.IsOptimalVal α σ val₁) (h₂ : G.IsOptimalVal α σ val₂) :
    G.weightedObjFun α σ val₁ = G.weightedObjFun α σ val₂ :=
  le_antisymm (h₁.le_of_satisfiesH h₂.satisfiesH) (h₂.le_of_satisfiesH h₁.satisfiesH)

/-- The minimal objective value $\min \{ f'_\sigma(x) \mid x \in H \}$ associated to a strategy `σ`
and positive weights `α`. -/
noncomputable def minObjVal (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (hα : ∀ e ∈ G.edges, 0 < α e) (σ : G.JointStrategy) : ℝ :=
  G.weightedObjFun α σ (G.basisVal (G.exists_isBasicOptimalVal hα σ).choose
    (G.exists_isBasicOptimalVal hα σ).choose_spec.choose)

theorem minObjVal_eq_of_isOptimalVal {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) {σ : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsOptimalVal α σ val) :
    G.minObjVal α hα σ = G.weightedObjFun α σ val :=
  (G.exists_isBasicOptimalVal hα σ).choose_spec.choose_spec.objFun_eq hopt

/-- Strategy $\sigma'$ is **better** than $\sigma$ (Section 4, "Better strategies") iff the minimal
value of $f'_{\sigma'}$ on $H$ is strictly smaller than the minimal value of $f'_\sigma$ on $H$. -/
def IsBetterStrategy (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (σ' σ : G.JointStrategy) : Prop :=
  ∀ val val' : V → ℝ, G.IsOptimalVal α σ val → G.IsOptimalVal α σ' val' →
    G.weightedObjFun α σ' val' < G.weightedObjFun α σ val

theorem isBetterStrategy_iff_minObjVal_lt {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) (σ' σ : G.JointStrategy) :
    G.IsBetterStrategy α σ' σ ↔ G.minObjVal α hα σ' < G.minObjVal α hα σ := by
  constructor
  · intro hbetter
    exact hbetter _ _ (G.exists_isBasicOptimalVal hα σ).choose_spec.choose_spec
      (G.exists_isBasicOptimalVal hα σ').choose_spec.choose_spec
  · intro hlt val val' hopt hopt'
    rwa [← G.minObjVal_eq_of_isOptimalVal hα hopt, ← G.minObjVal_eq_of_isOptimalVal hα hopt']

/-- One step of the while loop of Algorithm 1: if $f'_\sigma(\mathrm{lp}(\sigma)) = 0$, keep
$\sigma$ fixed; otherwise advance to `chooseBetter σ`. -/
noncomputable def algNext (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (lp : G.JointStrategy → (V → ℝ)) (chooseBetter : G.JointStrategy → G.JointStrategy)
    (σ : G.JointStrategy) : G.JointStrategy := by
  classical
  exact if G.weightedObjFun α σ (lp σ) = 0 then σ else chooseBetter σ

/-- The sequence of strategies produced by iterating Algorithm 1 starting from `σ₀`. -/
noncomputable def algStrategySeq (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (lp : G.JointStrategy → (V → ℝ)) (chooseBetter : G.JointStrategy → G.JointStrategy)
    (σ₀ : G.JointStrategy) (n : ℕ) : G.JointStrategy :=
  (G.algNext α lp chooseBetter)^[n] σ₀

/-- Weighted version of Corollary 1 (Section 4): Algorithm 1 terminates within at most
`Fintype.card G.JointStrategy` iterations, returning the exact valuation `G.gameVal` and a
co-optimal strategy. -/
theorem cor_algorithm_terminates_correct_weighted {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e)
    (lp : G.JointStrategy → (V → ℝ))
    (hlp : ∀ σ, G.IsBasicOptimalVal α σ (lp σ))
    (chooseBetter : G.JointStrategy → G.JointStrategy)
    (hbetter : ∀ σ, G.weightedObjFun α σ (lp σ) ≠ 0 → G.IsBetterStrategy α (chooseBetter σ) σ)
    (σ₀ : G.JointStrategy) :
    ∃ n < Fintype.card G.JointStrategy,
      let σn := G.algStrategySeq α lp chooseBetter σ₀ n
      G.weightedObjFun α σn (lp σn) = 0 ∧ lp σn = G.gameVal ∧ σn.IsCoOptimal := by
  classical
  let seq := G.algStrategySeq α lp chooseBetter σ₀
  have hterm : ∃ n < Fintype.card G.JointStrategy, G.weightedObjFun α (seq n) (lp (seq n)) = 0 := by
    by_contra hno
    push Not at hno
    -- If it has not terminated before step `N = Fintype.card G.JointStrategy`, the objective
    -- values strictly decrease across `N + 1` steps, yielding `N + 1` distinct strategies.
    have hstep_lt : ∀ k < Fintype.card G.JointStrategy,
        G.weightedObjFun α (seq (k + 1)) (lp (seq (k + 1))) <
        G.weightedObjFun α (seq k) (lp (seq k)) := by
      intro k hk
      have hne : G.weightedObjFun α (seq k) (lp (seq k)) ≠ 0 := hno k hk
      have hnext : seq (k + 1) = chooseBetter (seq k) := by
        change (G.algNext α lp chooseBetter)^[k + 1] σ₀ = chooseBetter (seq k)
        rw [Function.iterate_succ_apply']
        have hne' : G.weightedObjFun α ((G.algNext α lp chooseBetter)^[k] σ₀)
            (lp ((G.algNext α lp chooseBetter)^[k] σ₀)) ≠ 0 := hne
        simp [algNext, seq, algStrategySeq, hne']
      rw [hnext]
      exact hbetter (seq k) hne (lp (seq k)) (lp (chooseBetter (seq k)))
        (hlp (seq k)).isOptimal (hlp (chooseBetter (seq k))).isOptimal
    have hstrict : ∀ i j, i < j → j ≤ Fintype.card G.JointStrategy →
        G.weightedObjFun α (seq j) (lp (seq j)) < G.weightedObjFun α (seq i) (lp (seq i)) := by
      intro i j hij hjle
      induction j with
      | zero => omega
      | succ j ih =>
        have hlt_step := hstep_lt j (by omega)
        by_cases heq : i = j
        · rwa [heq]
        · exact lt_trans hlt_step (ih (by omega) (by omega))
    have hinj : Function.Injective (fun i : Fin (Fintype.card G.JointStrategy + 1) ↦ seq i.1) := by
      intro i j hij
      dsimp only at hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hval := hstrict i.1 j.1 hlt (by omega)
        rw [hij] at hval
        exact lt_irrefl _ hval
      · have hval := hstrict j.1 i.1 hgt (by omega)
        rw [hij] at hval
        exact lt_irrefl _ hval
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨n, hn, hzero⟩ := hterm
  refine ⟨n, hn, hzero, ?_⟩
  have hdef := (obs_zero_strategy_weighted hα (seq n) (hlp (seq n)).isOptimal.satisfiesH hzero).1
  have hmain := (thm_main_weighted hα (seq n) (hlp (seq n)).isOptimal).2 hdef
  exact ⟨hmain.2, hmain.1⟩

/-- **Corollary 1** (Section 4): Algorithm 1 always terminates with the correct game valuation
$\mathrm{val}(\mathcal{G})$ (and a co-optimal strategy). -/
theorem cor_algorithm_terminates_correct {G : DiscountedPayoffGame V}
    (lp : G.JointStrategy → (V → ℝ))
    (hlp : ∀ σ, G.IsBasicOptimalVal (fun _ ↦ 1) σ (lp σ))
    (chooseBetter : G.JointStrategy → G.JointStrategy)
    (hbetter : ∀ σ, G.objFun σ (lp σ) ≠ 0 → G.IsBetterStrategy (fun _ ↦ 1) (chooseBetter σ) σ)
    (σ₀ : G.JointStrategy) :
    ∃ n < Fintype.card G.JointStrategy,
      let σn := G.algStrategySeq (fun _ ↦ 1) lp chooseBetter σ₀ n
      G.objFun σn (lp σn) = 0 ∧ lp σn = G.gameVal ∧ σn.IsCoOptimal := by
  have hbetter' : ∀ σ, G.weightedObjFun (fun _ ↦ 1) σ (lp σ) ≠ 0 →
      G.IsBetterStrategy (fun _ ↦ 1) (chooseBetter σ) σ := by
    intro σ hne
    exact hbetter σ (by simpa using hne)
  simpa using cor_algorithm_terminates_correct_weighted (fun _ _ ↦ zero_lt_one)
    lp hlp chooseBetter hbetter' σ₀

/-! ### Section 5.1: Local Improvements (Lemma 1) -/

/-- Weighted version of Lemma 1: if `val` is optimal for $f'_\sigma$ on $H$
and $f'_{\sigma'}(\mathrm{val}) < f'_\sigma(\mathrm{val})$, then $\sigma'$ is better than $\sigma$.
-/
theorem lem_better_weighted {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    {σ σ' : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsOptimalVal α σ val)
    (hlt : G.weightedObjFun α σ' val < G.weightedObjFun α σ val) :
    G.IsBetterStrategy α σ' σ := by
  intro val₁ val' hopt₁ hopt'
  calc G.weightedObjFun α σ' val'
      ≤ G.weightedObjFun α σ' val := hopt'.le_of_satisfiesH hopt.satisfiesH
    _ < G.weightedObjFun α σ val := hlt
    _ = G.weightedObjFun α σ val₁ := hopt.objFun_eq hopt₁

/-- **Lemma 1**: If $\mathrm{val}$ is an optimal valuation for the linear
programming problem at Line 5 of Algorithm 1 and $f_{\sigma'}(\mathrm{val}) <
f_\sigma(\mathrm{val})$, then $\sigma'$ is better than $\sigma$. -/
theorem lem_better {G : DiscountedPayoffGame V} {σ σ' : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal (fun _ ↦ 1) σ val)
    (hlt : G.objFun σ' val < G.objFun σ val) :
    G.IsBetterStrategy (fun _ ↦ 1) σ' σ :=
  lem_better_weighted hopt.isOptimal (by simpa using hlt)

/-! ### Section 5.2: No Local Improvements (Observation 3 and Lemma 2) -/

/-- Absence of local improvements of `σ` for `val` under offset weights `α` (Section 5.2):
every outgoing edge `(v, v') ∈ E` has offset at least that of `(v, σ v)`. -/
def HasNoLocalImprovement (G : DiscountedPayoffGame V) (α : V × V → ℝ) (σ : G.JointStrategy)
    (val : V → ℝ) : Prop :=
  ∀ v v' : V, (v, v') ∈ G.edges →
    G.weightedOffset α val (v, σ.toFun v) ≤ G.weightedOffset α val (v, v')

theorem hasNoLocalImprovement_iff (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (σ : G.JointStrategy) (val : V → ℝ) :
    G.HasNoLocalImprovement α σ val ↔
      ∀ v v' : V, (v, v') ∈ G.edges →
        G.weightedOffset α val (v, σ.toFun v) ≤ G.weightedOffset α val (v, v') := by
  rfl

/-- The set $S_{\mathrm{val}}^\sigma = \{ (v, v') \in E \mid \mathrm{offset}'(\mathrm{val},
(v, v')) = \mathrm{offset}'(\mathrm{val}, (v, \sigma(v))) \}$ of stale edges (Section 5.2). -/
noncomputable def staleEdges (G : DiscountedPayoffGame V) (α : V × V → ℝ) (σ : G.JointStrategy)
    (val : V → ℝ) : Finset (V × V) := by
  classical
  exact G.edges.filter fun e ↦
    G.weightedOffset α val e = G.weightedOffset α val (e.1, σ.toFun e.1)

theorem mem_staleEdges {G : DiscountedPayoffGame V} {α : V × V → ℝ} {σ : G.JointStrategy}
    {val : V → ℝ} {e : V × V} :
    e ∈ G.staleEdges α σ val ↔
      e ∈ G.edges ∧ G.weightedOffset α val e = G.weightedOffset α val (e.1, σ.toFun e.1) := by
  classical
  simp [staleEdges]

theorem staleEdges_subset (G : DiscountedPayoffGame V) (α : V × V → ℝ) (σ : G.JointStrategy)
    (val : V → ℝ) : G.staleEdges α σ val ⊆ G.edges := fun _ he ↦ (mem_staleEdges.mp he).1

theorem sharpEdges_subset_staleEdges {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) {σ : G.JointStrategy} {val : V → ℝ}
    (hH : G.SatisfiesH val) (hnoloc : G.HasNoLocalImprovement α σ val) :
    G.sharpEdges val ⊆ G.staleEdges α σ val := by
  intro e he
  have heE := (mem_sharpEdges.mp he).1
  have he0 := (mem_sharpEdges.mp he).2
  rw [mem_staleEdges]
  refine ⟨heE, ?_⟩
  have hle : G.weightedOffset α val (e.1, σ.toFun e.1) ≤ G.weightedOffset α val e :=
    hnoloc e.1 e.2 heE
  have hge : 0 ≤ G.weightedOffset α val (e.1, σ.toFun e.1) := by
    rw [weightedOffset_eq]
    exact mul_nonneg (le_of_lt (hα _ (σ.mem_edges e.1)))
      ((satisfiesH_iff G val).mp hH _ (σ.mem_edges e.1))
  have hw0 : G.weightedOffset α val e = 0 := by
    rw [weightedOffset_eq, he0, mul_zero]
  linarith

/-- An edge subset $E' = E_{\mathrm{val}}^\sigma$ is an adequate stale edge set (Section 5.2) if
$E_{\mathrm{val}} \subseteq E' \subseteq S_{\mathrm{val}}^\sigma$ and every vertex has at least
one outgoing edge in $E'$. -/
def IsAdequateStaleEdgeSet (G : DiscountedPayoffGame V) (α : V × V → ℝ) (σ : G.JointStrategy)
    (val : V → ℝ) (E' : Finset (V × V)) : Prop :=
  G.sharpEdges val ⊆ E' ∧ E' ⊆ G.staleEdges α σ val ∧ ∀ v : V, ∃ v' : V, (v, v') ∈ E'

/-- The canonical choice $E_{\mathrm{val}}^\sigma = E_{\mathrm{val}} \cup \{ (v, \sigma(v)) \mid
v \in V \}$ (Section 5.2). -/
noncomputable def defaultStaleEdgeSet (G : DiscountedPayoffGame V) (σ : G.JointStrategy)
    (val : V → ℝ) : Finset (V × V) := by
  classical
  exact G.sharpEdges val ∪ Finset.univ.image fun v ↦ (v, σ.toFun v)

theorem isAdequateStaleEdgeSet_default {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) {σ : G.JointStrategy} {val : V → ℝ}
    (hH : G.SatisfiesH val) (hnoloc : G.HasNoLocalImprovement α σ val) :
    G.IsAdequateStaleEdgeSet α σ val (G.defaultStaleEdgeSet σ val) := by
  classical
  refine ⟨Finset.subset_union_left, ?_, fun v ↦ ?_⟩
  · refine Finset.union_subset (G.sharpEdges_subset_staleEdges hα hH hnoloc) ?_
    intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_staleEdges.mpr ⟨σ.mem_edges v, rfl⟩
  · exact ⟨σ.toFun v, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)⟩

/-- **Observation 3**: Restricting `G` to any adequate stale edge set
$E_{\mathrm{val}}^\sigma$ produces a valid discounted payoff game
$\mathcal{G}' = (V_{\min}, V_{\max}, E_{\mathrm{val}}^\sigma, w, \lambda)$. -/
def obs_stalegame (G : DiscountedPayoffGame V) {α : V × V → ℝ} {σ : G.JointStrategy}
    {val : V → ℝ} {E' : Finset (V × V)} (hE' : G.IsAdequateStaleEdgeSet α σ val E') :
    DiscountedPayoffGame V where
  owner := G.owner
  edges := E'
  no_sinks := hE'.2.2
  weight := G.weight
  discount := G.discount
  discount_nonneg e he := G.discount_nonneg e (G.staleEdges_subset α σ val (hE'.2.1 he))
  discount_lt_one e he := G.discount_lt_one e (G.staleEdges_subset α σ val (hE'.2.1 he))

/-- Weighted version of Lemma 2: for any adequate stale edge set
$E_{\mathrm{val}}^\sigma$, when `val` does not define strategies for both players, there is a
better strategy $\sigma'$ using only edges in $E_{\mathrm{val}}^\sigma$. -/
theorem lem_stale_weighted {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) {σ : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsOptimalVal α σ val)
    (hnotdef : ¬ G.DefinesStrategies val) {E' : Finset (V × V)}
    (hE' : G.IsAdequateStaleEdgeSet α σ val E') :
    ∃ σ' : G.JointStrategy, G.IsBetterStrategy α σ' σ ∧ ∀ v : V, (v, σ'.toFun v) ∈ E' := by
  classical
  let G' : DiscountedPayoffGame V := G.obs_stalegame hE'
  have hE'_sub : E' ⊆ G.edges := Finset.Subset.trans hE'.2.1 (G.staleEdges_subset α σ val)
  -- Offset in `G'` agrees identically with offset in `G`.
  have hoff_eq : ∀ (x : V → ℝ) (e : V × V), G'.offset x e = G.offset x e := by
    intro x e
    cases hv : G.owner e.1
    · rw [G'.offset_of_min hv, G.offset_of_min hv]; rfl
    · rw [G'.offset_of_max hv, G.offset_of_max hv]; rfl
  obtain ⟨σ'₀, hσ'₀⟩ := G'.exists_isCoOptimal
  let val' : V → ℝ := G'.gameVal
  let σ' : G.JointStrategy := ⟨σ'₀.toFun, fun v ↦ hE'_sub (σ'₀.mem_edges v)⟩
  have hσ'_in_E' : ∀ v : V, (v, σ'.toFun v) ∈ E' := fun v ↦ σ'₀.mem_edges v
  -- `val'` satisfies all constraints in `E'`, and `val` satisfies all of `H`.
  have hval'_E' : ∀ e ∈ E', 0 ≤ G.offset val' e := by
    intro e he
    rw [← hoff_eq val' e]
    exact (satisfiesH_iff G' val').mp G'.gameVal_satisfiesH e he
  have hval_H : ∀ e ∈ G.edges, 0 ≤ G.offset val e := (satisfiesH_iff G val).mp hopt.satisfiesH
  -- All edges in `E \ E'` are strictly positive at `val` since `sharpEdges val ⊆ E'`.
  have hpos_outside : ∀ e ∈ G.edges \ E', 0 < G.offset val e := by
    intro e he
    have heE := (Finset.mem_sdiff.mp he).1
    have henotE' := (Finset.mem_sdiff.mp he).2
    refine lt_of_le_of_ne (hval_H e heE) (Ne.symm ?_)
    intro h0
    exact henotE' (hE'.1 (mem_sharpEdges.mpr ⟨heE, h0⟩))
  -- Choose `ε ∈ (0, 1]` so that `val_ε = ε • val' + (1 - ε) • val` satisfies `H`.
  let Bad := (G.edges \ E').filter fun e ↦ G.offset val' e < 0
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      G.SatisfiesH (fun v ↦ ε * val' v + (1 - ε) * val v) := by
    by_cases hBad : Bad.Nonempty
    · let r := Bad.inf' hBad fun e ↦ G.offset val e / (G.offset val e - G.offset val' e)
      have hr_pos : 0 < r := by
        rw [Finset.lt_inf'_iff]
        intro e he
        have heS := (Finset.mem_filter.mp he).1
        have hneg := (Finset.mem_filter.mp he).2
        have hpos := hpos_outside e heS
        exact div_pos hpos (by linarith)
      let ε := min 1 r
      have hε_pos : 0 < ε := lt_min zero_lt_one hr_pos
      have hε_le1 : ε ≤ 1 := min_le_left 1 r
      refine ⟨ε, hε_pos, hε_le1, (satisfiesH_iff G _).mpr fun e he ↦ ?_⟩
      rw [G.offset_convexComb]
      by_cases heE' : e ∈ E'
      · exact add_nonneg (mul_nonneg (le_of_lt hε_pos) (hval'_E' e heE'))
          (mul_nonneg (sub_nonneg.mpr hε_le1) (hval_H e he))
      · by_cases hneg : G.offset val' e < 0
        · have heBad : e ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, heE'⟩, hneg⟩
          have hpos := hpos_outside e (Finset.mem_sdiff.mpr ⟨he, heE'⟩)
          have hε_le : ε ≤ G.offset val e / (G.offset val e - G.offset val' e) :=
            le_trans (min_le_right 1 r) (Finset.inf'_le _ heBad)
          have hmul : ε * (G.offset val e - G.offset val' e) ≤ G.offset val e :=
            (le_div_iff₀ (by linarith)).mp hε_le
          linarith
        · have hge0 : 0 ≤ G.offset val' e := not_lt.mp hneg
          exact add_nonneg (mul_nonneg (le_of_lt hε_pos) hge0)
            (mul_nonneg (sub_nonneg.mpr hε_le1) (hval_H e he))
    · refine ⟨1, zero_lt_one, le_rfl, (satisfiesH_iff G _).mpr fun e he ↦ ?_⟩
      rw [G.offset_convexComb, one_mul, sub_self, zero_mul, add_zero]
      by_cases heE' : e ∈ E'
      · exact hval'_E' e heE'
      · by_contra hneg
        push Not at hneg
        exact hBad ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, heE'⟩, hneg⟩⟩
  obtain ⟨ε, hε_pos, _, hval_eps_H⟩ := hex_eps
  -- Compute `f'_{σ'}(val) = f'_σ(val) > 0` and `f'_{σ'}(val') = 0`.
  have hf_eq : G.weightedObjFun α σ' val = G.weightedObjFun α σ val := by
    rw [weightedObjFun_eq_sum, weightedObjFun_eq_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact (mem_staleEdges.mp (hE'.2.1 (hσ'_in_E' v))).2
  have hf_pos : 0 < G.weightedObjFun α σ val := by
    have hge := G.weightedObjFun_nonneg (fun e he ↦ le_of_lt (hα e he)) σ hopt.satisfiesH
    refine lt_of_le_of_ne hge (Ne.symm ?_)
    intro h0
    exact hnotdef (obs_zero_strategy_weighted hα σ hopt.satisfiesH h0).2
  have hf_val'_zero : G.weightedObjFun α σ' val' = 0 := by
    rw [weightedObjFun_eq_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [weightedOffset_eq]
    have h0 : G'.offset val' (v, σ'₀.toFun v) = 0 :=
      (isCoOptimal_iff_offset_eq_zero σ'₀).mp hσ'₀ v
    rw [hoff_eq] at h0
    change α (v, σ'₀.toFun v) * G.offset val' (v, σ'₀.toFun v) = 0
    rw [h0, mul_zero]
  -- Conclude `σ'` is better than `σ` using `val_ε ∈ H`.
  refine ⟨σ', fun val₁ val'' hopt₁ hopt'' ↦ ?_, hσ'_in_E'⟩
  have hlt_eps :
      G.weightedObjFun α σ' (fun v ↦ ε * val' v + (1 - ε) * val v) <
      G.weightedObjFun α σ val := by
    rw [G.weightedObjFun_convexComb, hf_val'_zero, hf_eq]
    nlinarith
  calc G.weightedObjFun α σ' val''
      ≤ G.weightedObjFun α σ' (fun v ↦ ε * val' v + (1 - ε) * val v) :=
        hopt''.le_of_satisfiesH hval_eps_H
    _ < G.weightedObjFun α σ val := hlt_eps
    _ = G.weightedObjFun α σ val₁ := hopt.objFun_eq hopt₁

/-- **Lemma 2**: Let $\mathcal{G}$ be a DPG, $\sigma$ a joint strategy,
$\mathrm{val}$ an optimal basic solution returned at Line 5 of Algorithm 1 for $f_\sigma$, and let
$E_{\mathrm{val}}^\sigma$ be an adequate stale edge set. If $\mathrm{val}$ does not define
strategies of both players, then there is a better strategy $\sigma'$ such that for all $v \in V$,
$(v, \sigma'(v)) \in E_{\mathrm{val}}^\sigma$. -/
theorem lem_stale {G : DiscountedPayoffGame V} {σ : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal (fun _ ↦ 1) σ val)
    (hnotdef : ¬ G.DefinesStrategies val) {E' : Finset (V × V)}
    (hE' : G.IsAdequateStaleEdgeSet (fun _ ↦ 1) σ val E') :
    ∃ σ' : G.JointStrategy, G.IsBetterStrategy (fun _ ↦ 1) σ' σ ∧
      ∀ v : V, (v, σ'.toFun v) ∈ E' :=
  lem_stale_weighted (fun _ _ ↦ zero_lt_one) hopt.isOptimal hnotdef hE'

/-- **Lemma 2** (`\label{lem:stale}`, canonical stale edge set): when there are no local
improvements of $\sigma$ for $\mathrm{val}$ and $\mathrm{val}$ does not define strategies of both
players, there is a better strategy $\sigma'$ using only edges in
$E_{\mathrm{val}} \cup \{ (v, \sigma(v)) \mid v \in V \}$. -/
theorem lem_stale_default {G : DiscountedPayoffGame V} {σ : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal (fun _ ↦ 1) σ val)
    (hnoloc : G.HasNoLocalImprovement (fun _ ↦ 1) σ val)
    (hnotdef : ¬ G.DefinesStrategies val) :
    ∃ σ' : G.JointStrategy, G.IsBetterStrategy (fun _ ↦ 1) σ' σ ∧
      ∀ v : V, (v, σ'.toFun v) ∈ G.defaultStaleEdgeSet σ val :=
  lem_stale hopt hnotdef
    (G.isAdequateStaleEdgeSet_default (fun _ _ ↦ zero_lt_one) hopt.isOptimal.satisfiesH hnoloc)

/-! ### Section 5.3 & 5.4: Improving DPGs (Theorems 2 and 3) -/

/-- **Theorem 3** (Section 5.4, biased offsets): Let $\mathcal{G}$ be an improving DPG for positive
offset weights $\{\alpha_e > 0 \mid e \in E\}$, $\sigma$ a joint strategy, $\mathrm{val}$ an
optimal basic valuation for $f'_\sigma$ not yet defining strategies for both players, and
$E_{\mathrm{val}}^\sigma$ an adequate stale edge set. Then there exist a neighbouring valuation
$\mathrm{val}''$ to $\mathrm{val}$ and a better strategy $\sigma'$ using only edges in
$E_{\mathrm{val}}^\sigma$ such that $f'_{\sigma'}(\mathrm{val}'') < f'_\sigma(\mathrm{val})$. -/
theorem thm_biased_improve {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) (himp : G.IsImproving α)
    {σ : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal α σ val)
    (hnotdef : ¬ G.DefinesStrategies val) {E' : Finset (V × V)}
    (hE' : G.IsAdequateStaleEdgeSet α σ val E') :
    ∃ (val'' : V → ℝ) (σ' : G.JointStrategy),
      G.IsNeighbourVal val val'' ∧
      G.IsBetterStrategy α σ' σ ∧
      G.weightedObjFun α σ' val'' < G.weightedObjFun α σ val ∧
      (∀ v : V, (v, σ'.toFun v) ∈ E') := by
  obtain ⟨σ', hbetter, hσ'_in_E'⟩ := G.lem_stale_weighted hα hopt.isOptimal hnotdef hE'
  obtain ⟨b, hb, hval_eq⟩ := hopt.exists_basis
  have hf_eq : G.weightedObjFun α σ' val = G.weightedObjFun α σ val := by
    rw [weightedObjFun_eq_sum, weightedObjFun_eq_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact (mem_staleEdges.mp (hE'.2.1 (hσ'_in_E' v))).2
  -- Since `σ'` is strictly better than `σ` and `f'_{σ'}(val) = f'_σ(val)`, `val` is not optimal
  -- for `f'_{σ'}` on `H`.
  have hnotopt' : ¬ G.IsOptimalVal α σ' (G.basisVal b hb) := by
    intro hopt_val
    obtain ⟨bOpt, hbOpt, hopt'⟩ := G.exists_isBasicOptimalVal hα σ'
    have hlt := hbetter val (G.basisVal bOpt hbOpt) hopt.isOptimal hopt'
    have heq := hopt_val.objFun_eq hopt'
    rw [← hval_eq, hf_eq] at heq
    linarith
  have hfeas : G.SatisfiesH (G.basisVal b hb) := hval_eq ▸ hopt.isOptimal.satisfiesH
  obtain ⟨b'', hb'', hfeas'', hnb, hlt''⟩ := himp.exists_neighbour_lt σ' hb hfeas hnotopt'
  refine ⟨G.basisVal b'' hb'', σ', ?_, hbetter, ?_, hσ'_in_E'⟩
  · rw [hval_eq]
    exact G.isNeighbourVal_of_basis hb hb'' hfeas hfeas'' hnb
  · rw [← hval_eq, hf_eq] at hlt''
    exact hlt''

/-- **Theorem 3** (Section 5.4, canonical stale edge set under no local improvements). -/
theorem thm_biased_improve_default {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) (himp : G.IsImproving α)
    {σ : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal α σ val) (hnoloc : G.HasNoLocalImprovement α σ val)
    (hnotdef : ¬ G.DefinesStrategies val) :
    ∃ (val'' : V → ℝ) (σ' : G.JointStrategy),
      G.IsNeighbourVal val val'' ∧
      G.IsBetterStrategy α σ' σ ∧
      G.weightedObjFun α σ' val'' < G.weightedObjFun α σ val ∧
      (∀ v : V, (v, σ'.toFun v) ∈ G.defaultStaleEdgeSet σ val) :=
  G.thm_biased_improve hα himp hopt hnotdef
    (G.isAdequateStaleEdgeSet_default hα hopt.isOptimal.satisfiesH hnoloc)

/-- **Theorem 2**: Let $\mathcal{G}$ be an improving DPG, $\sigma$ a joint
strategy, $\mathrm{val}$ an optimal basic solution returned at Line 5 of Algorithm 1 for $f_\sigma$,
not yet defining strategies for both players (standing assumption of Section 5.3), and
$E_{\mathrm{val}}^\sigma$ an adequate stale edge set. Then there exist a neighbouring valuation
$\mathrm{val}''$ to $\mathrm{val}$ and a better strategy $\sigma'$ using only edges in
$E_{\mathrm{val}}^\sigma$ such that $f_{\sigma'}(\mathrm{val}'') < f_\sigma(\mathrm{val})$. -/
theorem thm_improve {G : DiscountedPayoffGame V} (himp : G.IsImproving (fun _ ↦ 1))
    {σ : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal (fun _ ↦ 1) σ val)
    (hnotdef : ¬ G.DefinesStrategies val) {E' : Finset (V × V)}
    (hE' : G.IsAdequateStaleEdgeSet (fun _ ↦ 1) σ val E') :
    ∃ (val'' : V → ℝ) (σ' : G.JointStrategy),
      G.IsNeighbourVal val val'' ∧
      G.IsBetterStrategy (fun _ ↦ 1) σ' σ ∧
      G.objFun σ' val'' < G.objFun σ val ∧
      (∀ v : V, (v, σ'.toFun v) ∈ E') := by
  simpa using G.thm_biased_improve (fun _ _ ↦ zero_lt_one) himp hopt hnotdef hE'

/-- **Theorem 2** (`\label{theo:improve}`, canonical stale edge set under no local improvements). -/
theorem thm_improve_default {G : DiscountedPayoffGame V} (himp : G.IsImproving (fun _ ↦ 1))
    {σ : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsBasicOptimalVal (fun _ ↦ 1) σ val)
    (hnoloc : G.HasNoLocalImprovement (fun _ ↦ 1) σ val)
    (hnotdef : ¬ G.DefinesStrategies val) :
    ∃ (val'' : V → ℝ) (σ' : G.JointStrategy),
      G.IsNeighbourVal val val'' ∧
      G.IsBetterStrategy (fun _ ↦ 1) σ' σ ∧
      G.objFun σ' val'' < G.objFun σ val ∧
      (∀ v : V, (v, σ'.toFun v) ∈ G.defaultStaleEdgeSet σ val) := by
  simpa using G.thm_biased_improve_default (fun _ _ ↦ zero_lt_one) himp hopt hnoloc hnotdef

/-- Unconditional existence of a strictly better strategy whenever $f'_\sigma(\mathrm{val}) \neq 0$,
combining Lemma 1 (local improvement) and Lemma 2 (stale subgame). -/
theorem exists_isBetterStrategy_of_objFun_ne_zero {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) {σ : G.JointStrategy} {val : V → ℝ}
    (hopt : G.IsOptimalVal α σ val) (hne : G.weightedObjFun α σ val ≠ 0) :
    ∃ σ' : G.JointStrategy, G.IsBetterStrategy α σ' σ := by
  classical
  by_cases hloc : G.HasNoLocalImprovement α σ val
  · have hnotdef : ¬ G.DefinesStrategies val := by
      intro hdef
      have hzero : G.weightedObjFun α σ val = 0 := by
        rw [weightedObjFun_eq_sum]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        obtain ⟨v', hv'E, hv'0⟩ := (definesStrategies_iff G val).mp hdef v
        have hle := hloc v v' hv'E
        have hge : 0 ≤ G.weightedOffset α val (v, σ.toFun v) := by
          rw [weightedOffset_eq]
          exact mul_nonneg (le_of_lt (hα _ (σ.mem_edges v)))
            ((satisfiesH_iff G val).mp hopt.satisfiesH _ (σ.mem_edges v))
        have h0' : G.weightedOffset α val (v, v') = 0 := by
          rw [weightedOffset_eq, hv'0, mul_zero]
        linarith
      exact hne hzero
    obtain ⟨σ', hbetter, _⟩ := G.lem_stale_weighted hα hopt hnotdef
      (G.isAdequateStaleEdgeSet_default hα hopt.satisfiesH hloc)
    exact ⟨σ', hbetter⟩
  · unfold HasNoLocalImprovement at hloc
    push Not at hloc
    obtain ⟨v₀, v'₀, hv'₀E, hlt⟩ := hloc
    let σ' : G.JointStrategy :=
      ⟨fun v ↦ if v = v₀ then v'₀ else σ.toFun v, fun v ↦ by
        split_ifs with h
        · rwa [h]
        · exact σ.mem_edges v⟩
    refine ⟨σ', G.lem_better_weighted hopt ?_⟩
    rw [weightedObjFun_eq_sum, weightedObjFun_eq_sum]
    refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
    · dsimp only [σ']
      split_ifs with h
      · rw [h]; exact le_of_lt hlt
      · exact le_rfl
    · dsimp only [σ']
      simp [hlt]

end DiscountedPayoffGame

end Papers.arxiv_2310_01008
