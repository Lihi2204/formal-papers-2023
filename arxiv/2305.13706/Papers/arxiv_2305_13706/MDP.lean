module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiazheng Chen, Wanchun Liu, Daniel Quevedo,
   Yonghui Li, Branka Vucetic, "Semantic-aware Transmission Scheduling: a Monotonicity-driven
   Deep Reinforcement Learning Approach", arXiv:2305.13706 (v1),
   https://arxiv.org/abs/2305.13706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2305_13706.ChannelScheduling

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Semantic-Aware Transmission Scheduling MDP, Bellman Equations, and Value Monotonicity

Formalizes Section III (`\label{sec: problem}`, Problem 1 `\label{pro1}`, Eqs. 8–14) and
Lemma 1 (`\label{lemma:monotone V}`, Eq. 15) of Chen, Liu, Quevedo, Li, and Vucetic
(`arXiv:2305.13706v1`) under standard Lean axioms:
- Stationary deterministic scheduling policies `SchedulingPolicy N M hHat`, finite-horizon value
  functions `policyValFin`, `optValFin`, and `optQFin`, infinite-horizon policy value functions
  `policyV` and `policyQ`, and extended nonnegative infinite-horizon discounted cost-to-go
  `policyCostENN`, `infPolicyCostENN`, `infOptCostENN`, `problem1CostENN`, and `problem1OptENN`
  (`\label{pro1}`).
- Sub-geometric cost growth `SubgeometricCost c γ` (satisfied in particular by every bounded cost
  function when `0 ≤ γ < 1`), uniform finite-horizon bounds, horizon antitonicity of
  `policyValFin` and `optValFin`, and existence of the infinite-horizon optimal state-value
  function `optV`, action-value function `optQ`, and stationary optimal policy `optPolicy`
  (`\label{eq: def Q}`).
- Bellman relations linking `optQ`, `optV`, `policyV`, `policyQ`, and `optPolicy`
  (`\label{eq:Bellman_Q}`, `\label{eq:optimal Q}`), Problem 1 equivalence
  (`infPolicyCostENN_eq_ofReal_neg_policyV`, `infOptCostENN_eq_ofReal_neg_optV`,
  `optPolicy_minimizes_problem1CostENN`), and Bellman fixed-point uniqueness
  (`bellman_fixedPoint_unique`, `optV_unique_of_bellman`, `optV_unique_of_bellman_of_bdd`,
  `policyV_unique_of_bellman`).
- Lemma 1 (`\label{lemma:monotone V}`): antitonicity of `optValFin` and `optV` in the AoI vector
  and in single-device AoI updates `updateAoI`.
- Sampled DDPG transitions `Transition`, TD targets `tdTarget`, and squared temporal difference
  errors `tdErrorSq` (`\label{eq:TD}`).

## Main declarations

- `Papers.«arxiv-2305.13706».SchedulingPolicy`, `Papers.«arxiv-2305.13706».policyValFin`,
  `Papers.«arxiv-2305.13706».optValFin`, `Papers.«arxiv-2305.13706».optQFin`,
  `Papers.«arxiv-2305.13706».policyV`, `Papers.«arxiv-2305.13706».policyQ`.
- `Papers.«arxiv-2305.13706».policyCostENN`, `Papers.«arxiv-2305.13706».infPolicyCostENN`,
  `Papers.«arxiv-2305.13706».infOptCostENN`, `Papers.«arxiv-2305.13706».problem1CostENN`,
  `Papers.«arxiv-2305.13706».problem1OptENN`.
- `Papers.«arxiv-2305.13706».SubgeometricCost`, `Papers.«arxiv-2305.13706».optV`,
  `Papers.«arxiv-2305.13706».optQ`, `Papers.«arxiv-2305.13706».optPolicy`,
  `Papers.«arxiv-2305.13706».optQ_eq_bellman`, `Papers.«arxiv-2305.13706».optV_eq_sup_optQ`,
  `Papers.«arxiv-2305.13706».optQ_bellman_optimality`,
  `Papers.«arxiv-2305.13706».policyV_eq_optV_optPolicy`,
  `Papers.«arxiv-2305.13706».optV_eq_iSup_policyV`,
  `Papers.«arxiv-2305.13706».optPolicy_minimizes_problem1CostENN`,
  `Papers.«arxiv-2305.13706».bellman_fixedPoint_unique`,
  `Papers.«arxiv-2305.13706».optV_unique_of_bellman`,
  `Papers.«arxiv-2305.13706».optV_unique_of_bellman_of_bdd`,
  `Papers.«arxiv-2305.13706».policyV_unique_of_bellman`.
- `Papers.«arxiv-2305.13706».optValFin_antitone_aoi`,
  `Papers.«arxiv-2305.13706».optV_antitone_aoi`, `Papers.«arxiv-2305.13706».optV_updateAoI_le`.
- `Papers.«arxiv-2305.13706».Transition`, `Papers.«arxiv-2305.13706».tdTarget`,
  `Papers.«arxiv-2305.13706».tdErrorSq`, `Papers.«arxiv-2305.13706».tdErrorSq_eq_zero_of_bellman`.
-/

public section

namespace Papers.arxiv_2305_13706

open Finset Filter Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Policies, finite-horizon value functions, and extended nonnegative cost -/

section ValueDefinitions

variable {N M hHat : ℕ}

/-- Stationary deterministic scheduling policy mapping MDP states to scheduling actions
(`\label{sec: problem}`). -/
abbrev SchedulingPolicy (N M hHat : ℕ) := SchedulingState N M hHat → SchedulingAction N M

/-- Finite-horizon expected discounted reward under stationary policy `π`. -/
@[expose] noncomputable def policyValFin (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) (π : SchedulingPolicy N M hHat) : ℕ → SchedulingState N M hHat → ℝ
  | 0, _ => 0
  | T + 1, s => c.reward s + γ * env.stateExpectation s (π s) (policyValFin env c γ π T)

lemma policyValFin_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    (π : SchedulingPolicy N M hHat) :
    policyValFin env c γ π = fun
      | 0, _ => 0
      | T + 1, s => c.reward s + γ * env.stateExpectation s (π s) (policyValFin env c γ π T) := by
  ext T s
  cases T <;> rfl

@[simp, grind =]
lemma policyValFin_zero (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) :
    policyValFin env c γ π 0 s = 0 := rfl

@[simp, grind =]
lemma policyValFin_succ (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    (π : SchedulingPolicy N M hHat) (T : ℕ) (s : SchedulingState N M hHat) :
    policyValFin env c γ π (T + 1) s =
      c.reward s + γ * env.stateExpectation s (π s) (policyValFin env c γ π T) := rfl

/-- Finite-horizon optimal state-value function obtained by backward induction. -/
@[expose] noncomputable def optValFin (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) [Nonempty (SchedulingAction N M)] : ℕ → SchedulingState N M hHat → ℝ
  | 0, _ => 0
  | T + 1, s =>
    c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a (optValFin env c γ T))

lemma optValFin_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] :
    optValFin env c γ = fun
      | 0, _ => 0
      | T + 1, s =>
        c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ env.stateExpectation s a (optValFin env c γ T)) := by
  ext T s
  cases T <;> rfl

@[simp, grind =]
lemma optValFin_zero (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat) :
    optValFin env c γ 0 s = 0 := rfl

@[simp, grind =]
lemma optValFin_succ (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (T : ℕ) (s : SchedulingState N M hHat) :
    optValFin env c γ (T + 1) s =
      c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ env.stateExpectation s a (optValFin env c γ T)) := rfl

/-- Finite-horizon optimal action-value function with remaining continuation horizon. -/
@[expose] noncomputable def optQFin (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) [Nonempty (SchedulingAction N M)] (T : ℕ) (s : SchedulingState N M hHat)
    (a : SchedulingAction N M) : ℝ :=
  c.reward s + γ * env.stateExpectation s a (optValFin env c γ T)

lemma optQFin_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (T : ℕ) :
    optQFin env c γ T = fun s a ↦
      c.reward s + γ * env.stateExpectation s a (optValFin env c γ T) := rfl

@[simp, grind =]
lemma optQFin_apply (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (T : ℕ) (s : SchedulingState N M hHat)
    (a : SchedulingAction N M) :
    optQFin env c γ T s a =
      c.reward s + γ * env.stateExpectation s a (optValFin env c γ T) := rfl

theorem optValFin_succ_eq_sup_optQFin (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ : 0 ≤ γ) [Nonempty (SchedulingAction N M)] (T : ℕ)
    (s : SchedulingState N M hHat) :
    optValFin env c γ (T + 1) s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optQFin env c γ T s a) := by
  rw [optValFin_succ]
  apply le_antisymm
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a (optValFin env c γ T))
    rw [ha₀]
    exact Finset.le_sup' (fun a ↦ optQFin env c γ T s a) (Finset.mem_univ a₀)
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [optQFin_apply]
    gcongr
    exact Finset.le_sup' (fun a' ↦ env.stateExpectation s a' (optValFin env c γ T))
      (Finset.mem_univ a)

/-- Extended nonnegative finite-horizon expected discounted cost-to-go under policy `π`
(`\label{pro1}`). -/
@[expose] noncomputable def policyCostENN (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ≥0) (π : SchedulingPolicy N M hHat) : ℕ → SchedulingState N M hHat → ℝ≥0∞
  | 0, _ => 0
  | T + 1, s =>
    c.totalCostENN s.1 + (γ : ℝ≥0∞) *
      ∑' s', env.stateTransitionPMF s (π s) s' * policyCostENN env c γ π T s'

lemma policyCostENN_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0)
    (π : SchedulingPolicy N M hHat) :
    policyCostENN env c γ π = fun
      | 0, _ => 0
      | T + 1, s =>
        c.totalCostENN s.1 + (γ : ℝ≥0∞) *
          ∑' s', env.stateTransitionPMF s (π s) s' * policyCostENN env c γ π T s' := by
  ext T s
  cases T <;> rfl

@[simp, grind =]
lemma policyCostENN_zero (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0)
    (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) :
    policyCostENN env c γ π 0 s = 0 := rfl

@[simp, grind =]
lemma policyCostENN_succ (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0)
    (π : SchedulingPolicy N M hHat) (T : ℕ) (s : SchedulingState N M hHat) :
    policyCostENN env c γ π (T + 1) s =
      c.totalCostENN s.1 + (γ : ℝ≥0∞) *
        ∑' s', env.stateTransitionPMF s (π s) s' * policyCostENN env c γ π T s' := rfl

/-- Monotonicity of finite-horizon extended nonnegative cost-to-go in the horizon. -/
theorem policyCostENN_mono_horizon (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ≥0) (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) :
    Monotone (fun T : ℕ ↦ policyCostENN env c γ π T s) := by
  refine monotone_nat_of_le_succ fun T ↦ ?_
  induction T generalizing s with
  | zero => simp
  | succ T ih =>
    rw [policyCostENN_succ, policyCostENN_succ]
    gcongr
    exact ih _

/-- Extended nonnegative infinite-horizon expected discounted cost-to-go under policy `π`
(`\label{pro1}`). -/
@[expose] noncomputable def infPolicyCostENN (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ≥0) (π : SchedulingPolicy N M hHat)
    (s : SchedulingState N M hHat) : ℝ≥0∞ :=
  ⨆ T : ℕ, policyCostENN env c γ π T s

lemma infPolicyCostENN_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0)
    (π : SchedulingPolicy N M hHat) :
    infPolicyCostENN env c γ π = fun s ↦ ⨆ T : ℕ, policyCostENN env c γ π T s := rfl

@[simp, grind =]
lemma infPolicyCostENN_apply (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0)
    (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) :
    infPolicyCostENN env c γ π s = ⨆ T : ℕ, policyCostENN env c γ π T s := rfl

theorem tendsto_policyCostENN_infPolicyCostENN (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ≥0) (π : SchedulingPolicy N M hHat)
    (s : SchedulingState N M hHat) :
    Filter.Tendsto (fun T : ℕ ↦ policyCostENN env c γ π T s) Filter.atTop
      (nhds (infPolicyCostENN env c γ π s)) :=
  tendsto_atTop_iSup (policyCostENN_mono_horizon env c γ π s)

/-- Optimal infinite-horizon expected discounted cost-to-go over all policies (`\label{pro1}`). -/
@[expose] noncomputable def infOptCostENN (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ≥0) (s : SchedulingState N M hHat) : ℝ≥0∞ :=
  ⨅ π : SchedulingPolicy N M hHat, infPolicyCostENN env c γ π s

lemma infOptCostENN_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0) :
    infOptCostENN env c γ = fun s ↦
      ⨅ π : SchedulingPolicy N M hHat, infPolicyCostENN env c γ π s := rfl

@[simp, grind =]
lemma infOptCostENN_apply (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0)
    (s : SchedulingState N M hHat) :
    infOptCostENN env c γ s = ⨅ π : SchedulingPolicy N M hHat, infPolicyCostENN env c γ π s := rfl

/-- Infinite-horizon Problem 1 objective under policy `π` with initial `t = 1` discount factor
`\gamma` (`\label{pro1}`, Eq. 8). -/
@[expose] noncomputable def problem1CostENN (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ≥0) (π : SchedulingPolicy N M hHat)
    (s : SchedulingState N M hHat) : ℝ≥0∞ :=
  (γ : ℝ≥0∞) * infPolicyCostENN env c γ π s

lemma problem1CostENN_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0)
    (π : SchedulingPolicy N M hHat) :
    problem1CostENN env c γ π = fun s ↦ (γ : ℝ≥0∞) * infPolicyCostENN env c γ π s := rfl

@[simp, grind =]
lemma problem1CostENN_apply (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0)
    (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) :
    problem1CostENN env c γ π s = (γ : ℝ≥0∞) * infPolicyCostENN env c γ π s := rfl

/-- Optimal infinite-horizon Problem 1 objective value (`\label{pro1}`, Eq. 8). -/
@[expose] noncomputable def problem1OptENN (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ≥0) (s : SchedulingState N M hHat) : ℝ≥0∞ :=
  (γ : ℝ≥0∞) * infOptCostENN env c γ s

lemma problem1OptENN_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0) :
    problem1OptENN env c γ = fun s ↦ (γ : ℝ≥0∞) * infOptCostENN env c γ s := rfl

@[simp, grind =]
lemma problem1OptENN_apply (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ≥0)
    (s : SchedulingState N M hHat) :
    problem1OptENN env c γ s = (γ : ℝ≥0∞) * infOptCostENN env c γ s := rfl

theorem problem1OptENN_eq_iInf (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ≥0) [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat) :
    problem1OptENN env c γ s =
      ⨅ π : SchedulingPolicy N M hHat, problem1CostENN env c γ π s := by
  rw [problem1OptENN_apply, infOptCostENN_apply,
    ENNReal.mul_iInf (fun h ↦ (ENNReal.coe_ne_top h).elim)]
  rfl

end ValueDefinitions

/-! ### 2. Expectation monotonicity, open-loop AoI bounds, and sub-geometric cost growth -/

section ExpectationAndBounds

variable {N M hHat : ℕ}

private lemma sum_receptionPMF_toReal (env : ChannelEnvironment N M hHat)
    (H : ChannelState N M hHat) (a : SchedulingAction N M) :
    (∑ rx : Fin N → Bool, (env.receptionPMF H a rx).toReal) = 1 := by
  have htsum : (∑ rx : Fin N → Bool, env.receptionPMF H a rx) = 1 := by
    simpa [tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)] using
      (env.receptionPMF H a).tsum_coe
  have htoReal : (∑ rx : Fin N → Bool, env.receptionPMF H a rx).toReal =
      ∑ rx : Fin N → Bool, (env.receptionPMF H a rx).toReal :=
    ENNReal.toReal_sum fun rx _ ↦ PMF.apply_ne_top _ rx
  rw [← htoReal, htsum, ENNReal.toReal_one]

private lemma sum_channelPMF_toReal (env : ChannelEnvironment N M hHat) :
    (∑ H' : ChannelState N M hHat, (env.channelPMF H').toReal) = 1 := by
  have htsum : (∑ H' : ChannelState N M hHat, env.channelPMF H') = 1 := by
    simpa [tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)] using
      env.channelPMF.tsum_coe
  have htoReal : (∑ H' : ChannelState N M hHat, env.channelPMF H').toReal =
      ∑ H' : ChannelState N M hHat, (env.channelPMF H').toReal :=
    ENNReal.toReal_sum fun H' _ ↦ PMF.apply_ne_top _ H'
  rw [← htoReal, htsum, ENNReal.toReal_one]

private lemma stateExpectation_const (env : ChannelEnvironment N M hHat)
    (s : SchedulingState N M hHat) (a : SchedulingAction N M) (C : ℝ) :
    env.stateExpectation s a (fun _ ↦ C) = C := by
  rw [ChannelEnvironment.stateExpectation_def]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_receptionPMF_toReal, sum_channelPMF_toReal]
  ring

private lemma stateExpectation_mono (env : ChannelEnvironment N M hHat)
    (s : SchedulingState N M hHat) (a : SchedulingAction N M)
    {f g : SchedulingState N M hHat → ℝ} (hfg : ∀ s', f s' ≤ g s') :
    env.stateExpectation s a f ≤ env.stateExpectation s a g := by
  rw [ChannelEnvironment.stateExpectation_def, ChannelEnvironment.stateExpectation_def]
  refine Finset.sum_le_sum fun rx _ ↦ Finset.sum_le_sum fun H' _ ↦ ?_
  have hw : 0 ≤ (env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_left (hfg _) hw

private lemma stateExpectation_nonpos (env : ChannelEnvironment N M hHat)
    (s : SchedulingState N M hHat) (a : SchedulingAction N M)
    {f : SchedulingState N M hHat → ℝ} (hf : ∀ s', f s' ≤ 0) :
    env.stateExpectation s a f ≤ 0 := by
  simpa only [stateExpectation_const] using stateExpectation_mono env s a hf

private lemma stateExpectation_antitone_aoi (env : ChannelEnvironment N M hHat)
    {τ₁ τ₂ : AoIState N} (H : ChannelState N M hHat) (a : SchedulingAction N M)
    (hτ : τ₁ ≤ τ₂) {f : SchedulingState N M hHat → ℝ}
    (hf : ∀ {τ τ' : AoIState N} (H' : ChannelState N M hHat), τ ≤ τ' → f (τ', H') ≤ f (τ, H')) :
    env.stateExpectation (τ₂, H) a f ≤ env.stateExpectation (τ₁, H) a f := by
  rw [ChannelEnvironment.stateExpectation_def, ChannelEnvironment.stateExpectation_def]
  refine Finset.sum_le_sum fun rx _ ↦ Finset.sum_le_sum fun H' _ ↦ ?_
  have hw : 0 ≤ (env.receptionPMF H a rx).toReal * (env.channelPMF H').toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_left (hf H' (nextAoI_mono hτ rx)) hw

/-- Sub-geometric cost growth condition ensuring finite infinite-horizon discounted total cost
for discount factor `γ` (`\label{pro1}`). -/
@[expose] def SubgeometricCost (c : SemanticCost N) (γ : ℝ) : Prop :=
  ∀ (n : Fin N) (τ₀ : ℕ+),
    Summable (fun t : ℕ ↦ γ ^ t * c.cost n ⟨τ₀.1 + t, Nat.add_pos_left τ₀.2 t⟩)

lemma SubgeometricCost_def (c : SemanticCost N) (γ : ℝ) :
    SubgeometricCost c γ ↔
      ∀ (n : Fin N) (τ₀ : ℕ+),
        Summable (fun t : ℕ ↦ γ ^ t * c.cost n ⟨τ₀.1 + t, Nat.add_pos_left τ₀.2 t⟩) :=
  Iff.rfl

/-- Every uniformly bounded semantic cost function satisfies `SubgeometricCost`
for `0 ≤ γ < 1`. -/
theorem SubgeometricCost.of_le_const {c : SemanticCost N} {B γ : ℝ}
    (hB : ∀ n τ, c.cost n τ ≤ B) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    SubgeometricCost c γ := by
  intro n τ₀
  have hgeom : Summable (fun t : ℕ ↦ max B 0 * γ ^ t) :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (max B 0)
  refine Summable.of_nonneg_of_le (fun t ↦ ?_) (fun t ↦ ?_) hgeom
  · exact mul_nonneg (pow_nonneg hγ₀ t) (c.cost_pos n _).le
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB n _).trans (le_max_left B 0)) (pow_nonneg hγ₀ t)

theorem SubgeometricCost.of_bddAbove {c : SemanticCost N} {γ : ℝ}
    (hbdd : ∃ B, ∀ n τ, c.cost n τ ≤ B) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    SubgeometricCost c γ := by
  obtain ⟨B, hB⟩ := hbdd
  exact SubgeometricCost.of_le_const hB hγ₀ hγ₁

private def worstAoI (τ : AoIState N) (t : ℕ) : AoIState N :=
  fun n ↦ ⟨(τ n).1 + t, Nat.add_pos_left (τ n).2 t⟩

private lemma worstAoI_zero (τ : AoIState N) : worstAoI τ 0 = τ :=
  funext fun n ↦ Subtype.ext (Nat.add_zero (τ n).1)

private lemma worstAoI_nextAoI_le (τ : AoIState N) (rx : Fin N → Bool) (t : ℕ) :
    worstAoI (nextAoI τ rx) t ≤ worstAoI τ (t + 1) := by
  intro n
  change (nextAoI τ rx n).1 + t ≤ (τ n).1 + (t + 1)
  have hpos : 1 ≤ (τ n).1 := (τ n).2
  rw [nextAoI_apply]
  split_ifs with h
  · change 1 + t ≤ (τ n).1 + (t + 1)
    omega
  · change ((τ n).1 + 1) + t ≤ (τ n).1 + (t + 1)
    omega

private noncomputable def openLoopCostFin (c : SemanticCost N) (γ : ℝ) (T : ℕ)
    (τ : AoIState N) : ℝ :=
  ∑ t ∈ Finset.range T, γ ^ t * c.totalCost (worstAoI τ t)

private lemma neg_openLoopCostFin_le_policyValFin (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : SchedulingPolicy N M hHat)
    (T : ℕ) (s : SchedulingState N M hHat) :
    -openLoopCostFin c γ T s.1 ≤ policyValFin env c γ π T s := by
  induction T generalizing s with
  | zero =>
    simp [openLoopCostFin]
  | succ T ih =>
    rw [policyValFin_succ, SemanticCost.reward_def]
    have hsplit : openLoopCostFin c γ (T + 1) s.1 =
        c.totalCost s.1 +
          γ * ∑ t ∈ Finset.range T, γ ^ t * c.totalCost (worstAoI s.1 (t + 1)) := by
      rw [openLoopCostFin, Finset.sum_range_succ', pow_zero, one_mul, worstAoI_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsplit]
    have hstep : -(∑ t ∈ Finset.range T, γ ^ t * c.totalCost (worstAoI s.1 (t + 1))) ≤
        env.stateExpectation s (π s) (policyValFin env c γ π T) := by
      rw [← stateExpectation_const env s (π s)
        (-(∑ t ∈ Finset.range T, γ ^ t * c.totalCost (worstAoI s.1 (t + 1))))]
      rw [ChannelEnvironment.stateExpectation_def, ChannelEnvironment.stateExpectation_def]
      refine Finset.sum_le_sum fun rx _ ↦ Finset.sum_le_sum fun H' _ ↦ ?_
      have hw : 0 ≤ (env.receptionPMF s.2 (π s) rx).toReal * (env.channelPMF H').toReal :=
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      refine mul_le_mul_of_nonneg_left ?_ hw
      refine le_trans ?_ (ih (nextAoI s.1 rx, H'))
      refine neg_le_neg (Finset.sum_le_sum fun t _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left (c.totalCost_mono (worstAoI_nextAoI_le s.1 rx t))
        (pow_nonneg hγ₀ t)
    linarith [mul_le_mul_of_nonneg_left hstep hγ₀]

/-- Under every stationary policy `π`, the finite-horizon discounted reward is nonpositive and
bounded below by the open-loop worst-case infinite-horizon discounted cost. -/
theorem policyValFin_nonpos (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : SchedulingPolicy N M hHat) (T : ℕ)
    (s : SchedulingState N M hHat) :
    policyValFin env c γ π T s ≤ 0 := by
  induction T generalizing s with
  | zero => simp
  | succ T ih =>
    rw [policyValFin_succ]
    have hexp : env.stateExpectation s (π s) (policyValFin env c γ π T) ≤ 0 :=
      stateExpectation_nonpos env s (π s) ih
    linarith [c.reward_nonpos (M := M) (hHat := hHat) s, mul_nonpos_of_nonneg_of_nonpos hγ₀ hexp]

theorem neg_tsum_le_policyValFin (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) (π : SchedulingPolicy N M hHat)
    (T : ℕ) (s : SchedulingState N M hHat) :
    -(∑ n : Fin N, ∑' t : ℕ, γ ^ t * c.cost n ⟨(s.1 n).1 + t, Nat.add_pos_left (s.1 n).2 t⟩) ≤
      policyValFin env c γ π T s := by
  refine le_trans ?_ (neg_openLoopCostFin_le_policyValFin env c hγ₀ π T s)
  refine neg_le_neg ?_
  rw [openLoopCostFin]
  simp_rw [SemanticCost.totalCost_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  exact (hc n (s.1 n)).sum_le_tsum (Finset.range T)
    (fun t _ ↦ mul_nonneg (pow_nonneg hγ₀ t) (c.cost_pos n _).le)

theorem policyCostENN_eq_ofReal_neg_policyValFin (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ≥0) (π : SchedulingPolicy N M hHat) (T : ℕ)
    (s : SchedulingState N M hHat) :
    policyCostENN env c γ π T s = ENNReal.ofReal (-policyValFin env c (γ : ℝ) π T s) := by
  induction T generalizing s with
  | zero => simp
  | succ T ih =>
    rw [policyCostENN_succ, policyValFin_succ, SemanticCost.reward_def]
    have hrew : -(-c.totalCost s.1 + (γ : ℝ) * env.stateExpectation s (π s)
        (policyValFin env c (γ : ℝ) π T)) =
        c.totalCost s.1 + (γ : ℝ) * env.stateExpectation s (π s)
          (fun s' ↦ -policyValFin env c (γ : ℝ) π T s') := by
      rw [ChannelEnvironment.stateExpectation_def, ChannelEnvironment.stateExpectation_def]
      simp_rw [mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hrew]
    have hnonneg : ∀ s', 0 ≤ -policyValFin env c (γ : ℝ) π T s' :=
      fun s' ↦ neg_nonneg.mpr (policyValFin_nonpos env c γ.coe_nonneg π T s')
    have hexp_nonneg : 0 ≤ env.stateExpectation s (π s)
        (fun s' ↦ -policyValFin env c (γ : ℝ) π T s') := by
      rw [← stateExpectation_const env s (π s) 0]
      exact stateExpectation_mono env s (π s) hnonneg
    rw [ENNReal.ofReal_add (c.totalCost_nonneg s.1) (mul_nonneg γ.coe_nonneg hexp_nonneg),
      ENNReal.ofReal_mul γ.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      env.stateExpectation_eq_tsum s (π s) hnonneg,
      ENNReal.ofReal_toReal]
    · simp_rw [ih]
      rfl
    · rw [env.tsum_stateTransitionPMF_mul s.1 s.2 (π s)]
      exact ENNReal.sum_ne_top.mpr fun rx _ ↦ ENNReal.sum_ne_top.mpr fun H' _ ↦
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          ENNReal.ofReal_ne_top

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma stateExpectation_sub (env : ChannelEnvironment N M hHat)
    (s : SchedulingState N M hHat) (a : SchedulingAction N M)
    (f g : SchedulingState N M hHat → ℝ) :
    env.stateExpectation s a f - env.stateExpectation s a g =
      env.stateExpectation s a (fun s' ↦ f s' - g s') := by
  rw [ChannelEnvironment.stateExpectation_def, ChannelEnvironment.stateExpectation_def,
    ChannelEnvironment.stateExpectation_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun rx _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun H' _ ↦ by ring

private lemma abs_stateExpectation_le (env : ChannelEnvironment N M hHat)
    (s : SchedulingState N M hHat) (a : SchedulingAction N M)
    (f : SchedulingState N M hHat → ℝ) :
    |env.stateExpectation s a f| ≤ env.stateExpectation s a (fun s' ↦ |f s'|) := by
  rw [abs_le]
  constructor
  · have hneg : -env.stateExpectation s a (fun s' ↦ |f s'|) =
        env.stateExpectation s a (fun s' ↦ -|f s'|) := by
      rw [ChannelEnvironment.stateExpectation_def, ChannelEnvironment.stateExpectation_def,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun rx _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun H' _ ↦ by ring
    rw [hneg]
    exact stateExpectation_mono env s a fun s' ↦ neg_abs_le (f s')
  · exact stateExpectation_mono env s a fun s' ↦ le_abs_self (f s')

private noncomputable def subgeoTail (c : SemanticCost N) (γ : ℝ) (T : ℕ)
    (τ : AoIState N) : ℝ :=
  ∑ n : Fin N, ∑' k : ℕ,
    γ ^ (T + k) * c.cost n ⟨(τ n).1 + (T + k), Nat.add_pos_left (τ n).2 (T + k)⟩

private lemma summable_subgeo_shift (c : SemanticCost N) {γ : ℝ} (hc : SubgeometricCost c γ)
    (n : Fin N) (τ₀ : ℕ+) (T : ℕ) :
    Summable (fun k : ℕ ↦
      γ ^ (T + k) * c.cost n ⟨τ₀.1 + (T + k), Nat.add_pos_left τ₀.2 (T + k)⟩) := by
  have hs := (summable_nat_add_iff T).mpr (hc n τ₀)
  refine hs.congr fun k ↦ ?_
  have hpow : γ ^ (k + T) = γ ^ (T + k) := by rw [Nat.add_comm]
  have hidx : (⟨τ₀.1 + (k + T), Nat.add_pos_left τ₀.2 (k + T)⟩ : ℕ+) =
      ⟨τ₀.1 + (T + k), Nat.add_pos_left τ₀.2 (T + k)⟩ :=
    Subtype.ext (congrArg (τ₀.1 + ·) (Nat.add_comm k T))
  rw [hpow, hidx]

private lemma subgeoTail_nonneg (c : SemanticCost N) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (T : ℕ) (τ : AoIState N) :
    0 ≤ subgeoTail c γ T τ := by
  refine Finset.sum_nonneg fun n _ ↦ ?_
  exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hγ₀ _) (c.cost_pos n _).le

private lemma subgeoTail_succ_le (c : SemanticCost N) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hc : SubgeometricCost c γ) (τ : AoIState N) (rx : Fin N → Bool) (T : ℕ) :
    γ * subgeoTail c γ T (nextAoI τ rx) ≤ subgeoTail c γ (T + 1) τ := by
  rw [subgeoTail, subgeoTail, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have h1 := summable_subgeo_shift c hc n (nextAoI τ rx n) T
  let τ₁ : ℕ+ := ⟨(τ n).1 + 1, Nat.succ_pos _⟩
  have h2 := summable_subgeo_shift c hc n τ₁ T
  have hle : (∑' k : ℕ, γ ^ (T + k) * c.cost n ⟨(nextAoI τ rx n).1 + (T + k),
        Nat.add_pos_left (nextAoI τ rx n).2 (T + k)⟩) ≤
      ∑' k : ℕ, γ ^ (T + k) * c.cost n ⟨τ₁.1 + (T + k),
        Nat.add_pos_left τ₁.2 (T + k)⟩ := by
    refine h1.tsum_le_tsum (fun k ↦ ?_) h2
    refine mul_le_mul_of_nonneg_left (c.cost_mono n ?_) (pow_nonneg hγ₀ _)
    change (nextAoI τ rx n).1 + (T + k) ≤ (τ n).1 + 1 + (T + k)
    have hpos : 1 ≤ (τ n).1 := (τ n).2
    have hnext : (nextAoI τ rx n).1 ≤ (τ n).1 + 1 := by
      rw [nextAoI_apply]
      split_ifs
      · change 1 ≤ (τ n).1 + 1; omega
      · change (τ n).1 + 1 ≤ (τ n).1 + 1; omega
    omega
  refine (mul_le_mul_of_nonneg_left hle hγ₀).trans_eq ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hval : τ₁.1 + (T + k) = (τ n).1 + (T + 1 + k) := by
    change (τ n).1 + 1 + (T + k) = (τ n).1 + (T + 1 + k)
    omega
  have hpow : γ * γ ^ (T + k) = γ ^ (T + 1 + k) := by
    rw [← pow_succ', show T + k + 1 = T + 1 + k by omega]
  rw [← mul_assoc, hpow]
  congr 2
  exact Subtype.ext hval

private lemma tendsto_subgeoTail_zero (c : SemanticCost N) (γ : ℝ) (τ : AoIState N) :
    Filter.Tendsto (fun T : ℕ ↦ subgeoTail c γ T τ) Filter.atTop (nhds 0) := by
  have hzero : (0 : ℝ) = ∑ _n : Fin N, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finset_sum_real Finset.univ _ _ fun n _ ↦ ?_
  have ht := tendsto_sum_nat_add (fun t : ℕ ↦
    γ ^ t * c.cost n ⟨(τ n).1 + t, Nat.add_pos_left (τ n).2 t⟩)
  refine ht.congr fun T ↦ ?_
  refine tsum_congr fun k ↦ ?_
  have hpow : γ ^ (k + T) = γ ^ (T + k) := by rw [Nat.add_comm]
  have hidx : (⟨(τ n).1 + (k + T), Nat.add_pos_left (τ n).2 (k + T)⟩ : ℕ+) =
      ⟨(τ n).1 + (T + k), Nat.add_pos_left (τ n).2 (T + k)⟩ :=
    Subtype.ext (congrArg ((τ n).1 + ·) (Nat.add_comm k T))
  rw [hpow, hidx]

private lemma bellman_diff_le_subgeoTail (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ)
    {D : SchedulingState N M hHat → ℝ}
    (hstep : ∀ s, ∃ a, D s ≤ γ * env.stateExpectation s a D)
    {C B : ℝ} (hC : 0 ≤ C) (hbase : ∀ s, D s ≤ C * subgeoTail c γ 0 s.1 + B) :
    ∀ (T : ℕ) (s : SchedulingState N M hHat),
      D s ≤ C * subgeoTail c γ T s.1 + γ ^ T * B := by
  intro T
  induction T with
  | zero =>
    intro s
    simpa only [pow_zero, one_mul] using hbase s
  | succ T ih =>
    intro s
    obtain ⟨a, ha⟩ := hstep s
    refine ha.trans ?_
    rw [ChannelEnvironment.stateExpectation_def, Finset.mul_sum]
    have hconst := stateExpectation_const env s a (C * subgeoTail c γ (T + 1) s.1 + γ ^ (T + 1) * B)
    rw [ChannelEnvironment.stateExpectation_def] at hconst
    refine le_trans (Finset.sum_le_sum fun rx _ ↦ ?_) hconst.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun H' _ ↦ ?_
    have hw : 0 ≤ (env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hmul : γ * ((env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal *
        D (nextAoI s.1 rx, H')) =
        (env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal *
          (γ * D (nextAoI s.1 rx, H')) := by ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ hw
    have hle := mul_le_mul_of_nonneg_left (ih (nextAoI s.1 rx, H')) hγ₀
    refine hle.trans ?_
    have htail := subgeoTail_succ_le c hγ₀ hc s.1 rx T
    have hpow : γ * (γ ^ T * B) = γ ^ (T + 1) * B := by rw [← mul_assoc, ← pow_succ']
    nlinarith [mul_le_mul_of_nonneg_left htail hC]

end ExpectationAndBounds

/-! ### 3. Optimal infinite-horizon value functions and Bellman equations -/

section OptimalValueAndBellman

variable {N M hHat : ℕ}

theorem policyValFin_le_optValFin (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)]
    (π : SchedulingPolicy N M hHat) (T : ℕ) (s : SchedulingState N M hHat) :
    policyValFin env c γ π T s ≤ optValFin env c γ T s := by
  induction T generalizing s with
  | zero => simp
  | succ T ih =>
    rw [policyValFin_succ, optValFin_succ]
    gcongr
    refine (stateExpectation_mono env s (π s) ih).trans ?_
    exact Finset.le_sup' (fun a ↦ env.stateExpectation s a (optValFin env c γ T))
      (Finset.mem_univ (π s))

/-- `T ↦ policyValFin env c γ π T s` is antitone in the horizon `T`. -/
theorem policyValFin_antitone_horizon (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) :
    Antitone (fun T : ℕ ↦ policyValFin env c γ π T s) := by
  refine antitone_nat_of_succ_le fun T ↦ ?_
  induction T generalizing s with
  | zero =>
    simpa only [policyValFin_zero] using policyValFin_nonpos env c hγ₀ π 1 s
  | succ T ih =>
    rw [policyValFin_succ, policyValFin_succ]
    have hexp : env.stateExpectation s (π s) (policyValFin env c γ π (T + 1)) ≤
        env.stateExpectation s (π s) (policyValFin env c γ π T) :=
      stateExpectation_mono env s (π s) ih
    linarith [mul_le_mul_of_nonneg_left hexp hγ₀]

theorem policyValFin_bddBelow (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) (π : SchedulingPolicy N M hHat)
    (s : SchedulingState N M hHat) :
    BddBelow (Set.range (fun T : ℕ ↦ policyValFin env c γ π T s)) := by
  refine ⟨-(∑ n : Fin N, ∑' t : ℕ,
    γ ^ t * c.cost n ⟨(s.1 n).1 + t, Nat.add_pos_left (s.1 n).2 t⟩), ?_⟩
  rintro _ ⟨T, rfl⟩
  exact neg_tsum_le_policyValFin env c hγ₀ hc π T s

/-- Infinite-horizon state-value function `V^\pi(s) = \inf_{T \ge 0} V_T^\pi(s)` under
stationary policy `\pi` (`\label{sec: problem}`). -/
@[expose] noncomputable def policyV (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) : ℝ :=
  ⨅ T : ℕ, policyValFin env c γ π T s

lemma policyV_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    (π : SchedulingPolicy N M hHat) :
    policyV env c γ π = fun s ↦ ⨅ T : ℕ, policyValFin env c γ π T s := rfl

@[simp, grind =]
lemma policyV_apply (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) :
    policyV env c γ π s = ⨅ T : ℕ, policyValFin env c γ π T s := rfl

theorem tendsto_policyValFin_policyV (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) (π : SchedulingPolicy N M hHat)
    (s : SchedulingState N M hHat) :
    Filter.Tendsto (fun T : ℕ ↦ policyValFin env c γ π T s) Filter.atTop
      (nhds (policyV env c γ π s)) :=
  tendsto_atTop_ciInf (policyValFin_antitone_horizon env c hγ₀ π s)
    (policyValFin_bddBelow env c hγ₀ hc π s)

theorem policyV_nonpos (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) (π : SchedulingPolicy N M hHat)
    (s : SchedulingState N M hHat) :
    policyV env c γ π s ≤ 0 := by
  rw [policyV_apply]
  exact (ciInf_le (policyValFin_bddBelow env c hγ₀ hc π s) 0).trans_eq
    (policyValFin_zero env c γ π s)

theorem policyV_eq_bellman (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) (π : SchedulingPolicy N M hHat)
    (s : SchedulingState N M hHat) :
    policyV env c γ π s =
      c.reward s + γ * env.stateExpectation s (π s) (policyV env c γ π) := by
  have hL : Filter.Tendsto (fun T : ℕ ↦ policyValFin env c γ π (T + 1) s) Filter.atTop
      (nhds (policyV env c γ π s)) :=
    (tendsto_policyValFin_policyV env c hγ₀ hc π s).comp (Filter.tendsto_add_atTop_nat 1)
  have hR : Filter.Tendsto (fun T : ℕ ↦
      c.reward s + γ * env.stateExpectation s (π s) (policyValFin env c γ π T)) Filter.atTop
      (nhds (c.reward s + γ * env.stateExpectation s (π s) (policyV env c γ π))) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    simp only [ChannelEnvironment.stateExpectation_def]
    refine tendsto_finset_sum_real _ _ _ fun rx _ ↦ tendsto_finset_sum_real _ _ _ fun H' _ ↦ ?_
    exact tendsto_const_nhds.mul
      (tendsto_policyValFin_policyV env c hγ₀ hc π (nextAoI s.1 rx, H'))
  exact tendsto_nhds_unique hL hR

/-- Infinite-horizon action-value function `Q^\pi(s, a)` under stationary policy `\pi`
(`\label{eq: def Q}`). -/
@[expose] noncomputable def policyQ (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat)
    (a : SchedulingAction N M) : ℝ :=
  c.reward s + γ * env.stateExpectation s a (policyV env c γ π)

lemma policyQ_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    (π : SchedulingPolicy N M hHat) :
    policyQ env c γ π = fun s a ↦
      c.reward s + γ * env.stateExpectation s a (policyV env c γ π) := rfl

@[simp, grind =]
lemma policyQ_apply (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat)
    (a : SchedulingAction N M) :
    policyQ env c γ π s a =
      c.reward s + γ * env.stateExpectation s a (policyV env c γ π) := rfl

theorem policyQ_self (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) (π : SchedulingPolicy N M hHat)
    (s : SchedulingState N M hHat) :
    policyQ env c γ π s (π s) = policyV env c γ π s := by
  rw [policyQ_apply, ← policyV_eq_bellman env c hγ₀ hc π s]

theorem optValFin_nonpos (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)] (T : ℕ)
    (s : SchedulingState N M hHat) :
    optValFin env c γ T s ≤ 0 := by
  induction T generalizing s with
  | zero => simp
  | succ T ih =>
    rw [optValFin_succ]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ env.stateExpectation s a (optValFin env c γ T)) ≤ 0 :=
      Finset.sup'_le _ _ fun a _ ↦ stateExpectation_nonpos env s a ih
    linarith [c.reward_nonpos (M := M) (hHat := hHat) s, mul_nonpos_of_nonneg_of_nonpos hγ₀ hsup]

theorem neg_tsum_le_optValFin (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (T : ℕ) (s : SchedulingState N M hHat) :
    -(∑ n : Fin N, ∑' t : ℕ, γ ^ t * c.cost n ⟨(s.1 n).1 + t, Nat.add_pos_left (s.1 n).2 t⟩) ≤
      optValFin env c γ T s := by
  let π : SchedulingPolicy N M hHat := fun _ ↦ Classical.arbitrary (SchedulingAction N M)
  exact (neg_tsum_le_policyValFin env c hγ₀ hc π T s).trans
    (policyValFin_le_optValFin env c hγ₀ π T s)

/-- `T ↦ optValFin env c γ T s` is antitone in the horizon `T`. -/
theorem optValFin_antitone_horizon (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    Antitone (fun T : ℕ ↦ optValFin env c γ T s) := by
  refine antitone_nat_of_succ_le fun T ↦ ?_
  induction T generalizing s with
  | zero =>
    simpa only [optValFin_zero] using optValFin_nonpos env c hγ₀ 1 s
  | succ T ih =>
    rw [optValFin_succ, optValFin_succ]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ env.stateExpectation s a (optValFin env c γ (T + 1))) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ env.stateExpectation s a (optValFin env c γ T)) := by
      refine Finset.sup'_le _ _ fun a _ ↦ ?_
      exact (stateExpectation_mono env s a ih).trans
        (Finset.le_sup' (fun a' ↦ env.stateExpectation s a' (optValFin env c γ T))
          (Finset.mem_univ a))
    linarith [mul_le_mul_of_nonneg_left hsup hγ₀]

/-- Optimal infinite-horizon state-value function `V(s) = \inf_{T \ge 0} V_T(s)`
(`\label{sec: problem}`). -/
@[expose] noncomputable def optV (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat) : ℝ :=
  ⨅ T : ℕ, optValFin env c γ T s

lemma optV_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] :
    optV env c γ = fun s ↦ ⨅ T : ℕ, optValFin env c γ T s := rfl

@[simp, grind =]
lemma optV_apply (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat) :
    optV env c γ s = ⨅ T : ℕ, optValFin env c γ T s := rfl

/-- Optimal infinite-horizon action-value function `Q(s, a)` (`\label{eq: def Q}`,
`\label{eq:Bellman_Q}`). -/
@[expose] noncomputable def optQ (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat)
    (a : SchedulingAction N M) : ℝ :=
  c.reward s + γ * env.stateExpectation s a (optV env c γ)

lemma optQ_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] :
    optQ env c γ = fun s a ↦ c.reward s + γ * env.stateExpectation s a (optV env c γ) := rfl

@[simp, grind =]
lemma optQ_apply (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat)
    (a : SchedulingAction N M) :
    optQ env c γ s a = c.reward s + γ * env.stateExpectation s a (optV env c γ) := rfl

private lemma optValFin_bddBelow (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    BddBelow (Set.range (fun T : ℕ ↦ optValFin env c γ T s)) := by
  refine ⟨-(∑ n : Fin N, ∑' t : ℕ,
    γ ^ t * c.cost n ⟨(s.1 n).1 + t, Nat.add_pos_left (s.1 n).2 t⟩), ?_⟩
  rintro _ ⟨T, rfl⟩
  exact neg_tsum_le_optValFin env c hγ₀ hc T s

/-- Convergence of finite-horizon optimal values `V_T(s)` to `V(s)` as `T → ∞`. -/
theorem tendsto_optValFin_optV (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    Filter.Tendsto (fun T : ℕ ↦ optValFin env c γ T s) Filter.atTop
      (nhds (optV env c γ s)) :=
  tendsto_atTop_ciInf (optValFin_antitone_horizon env c hγ₀ s)
    (optValFin_bddBelow env c hγ₀ hc s)

theorem optV_nonpos (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    optV env c γ s ≤ 0 := by
  rw [optV_apply]
  exact (ciInf_le (optValFin_bddBelow env c hγ₀ hc s) 0).trans_eq (optValFin_zero env c γ s)

theorem optQ_nonpos (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) (a : SchedulingAction N M) :
    optQ env c γ s a ≤ 0 := by
  rw [optQ_apply]
  have hexp : env.stateExpectation s a (optV env c γ) ≤ 0 :=
    stateExpectation_nonpos env s a (optV_nonpos env c hγ₀ hc)
  linarith [c.reward_nonpos (M := M) (hHat := hHat) s, mul_nonpos_of_nonneg_of_nonpos hγ₀ hexp]

/-- Bellman relation between `Q` and `V` (`\label{eq:Bellman_Q}`). -/
theorem optQ_eq_bellman (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat)
    (a : SchedulingAction N M) :
    optQ env c γ s a = c.reward s + γ * env.stateExpectation s a (optV env c γ) := rfl

/-- Transition-PMF series form of the Bellman relation (`\label{eq:Bellman_Q}`). -/
theorem optQ_eq_reward_sub_tsum (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) (a : SchedulingAction N M) :
    optQ env c γ s a =
      c.reward s - γ *
        (∑' s', env.stateTransitionPMF s a s' * ENNReal.ofReal (-optV env c γ s')).toReal := by
  rw [optQ_apply]
  have hexp : env.stateExpectation s a (optV env c γ) =
      -env.stateExpectation s a (fun s' ↦ -optV env c γ s') := by
    rw [ChannelEnvironment.stateExpectation_def, ChannelEnvironment.stateExpectation_def]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    ring
  rw [hexp, env.stateExpectation_eq_tsum s a
    (fun s' ↦ neg_nonneg.mpr (optV_nonpos env c hγ₀ hc s'))]
  ring

theorem policyV_le_optV (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) :
    policyV env c γ π s ≤ optV env c γ s :=
  le_of_tendsto_of_tendsto (tendsto_policyValFin_policyV env c hγ₀ hc π s)
    (tendsto_optValFin_optV env c hγ₀ hc s)
    (Filter.Eventually.of_forall fun T ↦ policyValFin_le_optValFin env c hγ₀ π T s)

theorem policyQ_le_optQ (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat)
    (a : SchedulingAction N M) :
    policyQ env c γ π s a ≤ optQ env c γ s a := by
  rw [policyQ_apply, optQ_apply]
  gcongr
  exact stateExpectation_mono env s a (policyV_le_optV env c hγ₀ hc π)

theorem tendsto_optQFin_optQ (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) (a : SchedulingAction N M) :
    Filter.Tendsto (fun T : ℕ ↦ optQFin env c γ T s a) Filter.atTop
      (nhds (optQ env c γ s a)) := by
  simp only [optQFin_apply, optQ_apply, ChannelEnvironment.stateExpectation_def]
  refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
  refine tendsto_finset_sum_real _ _ _ fun rx _ ↦ tendsto_finset_sum_real _ _ _ fun H' _ ↦ ?_
  exact tendsto_const_nhds.mul (tendsto_optValFin_optV env c hγ₀ hc (nextAoI s.1 rx, H'))

/-- Optimal value identity `V(s) = \max_{a \in \mathcal{A}} Q(s, a)` (`\label{eq:optimal Q}`). -/
theorem optV_eq_sup_optQ (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    optV env c γ s = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optQ env c γ s a) := by
  apply le_antisymm
  · let pick : ℕ → SchedulingAction N M := fun T ↦
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ optQFin env c γ T s a)).choose
    obtain ⟨a₀, ha₀_inf⟩ := Finite.exists_infinite_fiber pick
    have hfreq : ∃ᶠ T in Filter.atTop, optValFin env c γ (T + 1) s = optQFin env c γ T s a₀ := by
      rw [Filter.frequently_atTop]
      intro T₀
      have hnot_bdd : ¬BddAbove (pick ⁻¹' {a₀}) :=
        (Set.infinite_coe_iff.mp ha₀_inf).not_bddAbove
      rw [not_bddAbove_iff] at hnot_bdd
      obtain ⟨T, hT, hge⟩ := hnot_bdd T₀
      refine ⟨T, hge.le, ?_⟩
      rw [optValFin_succ_eq_sup_optQFin env c hγ₀ T s]
      have hspec := (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a ↦ optQFin env c γ T s a)).choose_spec.2
      change pick T = a₀ at hT
      exact hspec.trans (congrArg (optQFin env c γ T s) hT)
    have hV_shift : Filter.Tendsto (fun T : ℕ ↦ optValFin env c γ (T + 1) s) Filter.atTop
        (nhds (optV env c γ s)) :=
      (tendsto_optValFin_optV env c hγ₀ hc s).comp (Filter.tendsto_add_atTop_nat 1)
    have heq : optV env c γ s = optQ env c γ s a₀ :=
      tendsto_nhds_unique_of_frequently_eq hV_shift (tendsto_optQFin_optQ env c hγ₀ hc s a₀) hfreq
    rw [heq]
    exact Finset.le_sup' (fun a ↦ optQ env c γ s a) (Finset.mem_univ a₀)
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    have hV_shift : Filter.Tendsto (fun T : ℕ ↦ optValFin env c γ (T + 1) s) Filter.atTop
        (nhds (optV env c γ s)) :=
      (tendsto_optValFin_optV env c hγ₀ hc s).comp (Filter.tendsto_add_atTop_nat 1)
    refine le_of_tendsto_of_tendsto (tendsto_optQFin_optQ env c hγ₀ hc s a) hV_shift
      (Filter.Eventually.of_forall fun T ↦ ?_)
    dsimp only
    rw [optValFin_succ_eq_sup_optQFin env c hγ₀ T s]
    exact Finset.le_sup' (fun a' ↦ optQFin env c γ T s a') (Finset.mem_univ a)

/-- Bellman optimality equation for `Q` (`\label{eq:optimal Q}`). -/
theorem optQ_bellman_optimality (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) (a : SchedulingAction N M) :
    optQ env c γ s a =
      c.reward s + γ * env.stateExpectation s a
        (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ optQ env c γ s' a')) := by
  rw [optQ_apply]
  simp_rw [← optV_eq_sup_optQ env c hγ₀ hc]

private lemma optV_eq_bellman (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    optV env c γ s =
      c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ env.stateExpectation s a (optV env c γ)) := by
  rw [optV_eq_sup_optQ env c hγ₀ hc s]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [optQ_apply]
    gcongr
    exact Finset.le_sup' (fun a' ↦ env.stateExpectation s a' (optV env c γ)) (Finset.mem_univ a)
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a (optV env c γ))
    rw [ha₀]
    exact Finset.le_sup' (fun a ↦ optQ env c γ s a) (Finset.mem_univ a₀)

private lemma neg_subgeoTail_le_optV (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    -subgeoTail c γ 0 s.1 ≤ optV env c γ s := by
  rw [optV_apply]
  refine le_ciInf fun T ↦ ?_
  simpa only [subgeoTail, zero_add] using neg_tsum_le_optValFin env c hγ₀ hc T s

/-- Stationary optimal scheduling policy `\pi^*(s) \in \arg\max_{a \in \mathcal{A}} Q(s, a)`
(Section III-A/B). -/
@[expose] noncomputable def optPolicy (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat) :
    SchedulingAction N M :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ optQ env c γ s a)).choose

lemma optPolicy_def (env : ChannelEnvironment N M hHat) (c : SemanticCost N) (γ : ℝ)
    [Nonempty (SchedulingAction N M)] :
    optPolicy env c γ = fun s ↦
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ optQ env c γ s a)).choose := rfl

theorem optQ_optPolicy (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    optQ env c γ s (optPolicy env c γ s) = optV env c γ s := by
  rw [optV_eq_sup_optQ env c hγ₀ hc s]
  exact (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ optQ env c γ s a)).choose_spec.2.symm

theorem optV_eq_bellman_optPolicy (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    optV env c γ s =
      c.reward s + γ * env.stateExpectation s (optPolicy env c γ s) (optV env c γ) := by
  rw [← optQ_optPolicy env c hγ₀ hc s, optQ_apply]

private lemma bellman_opt_diff_step (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)]
    {V₁ V₂ : SchedulingState N M hHat → ℝ}
    (h₁ : ∀ s, V₁ s = c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a V₁))
    (h₂ : ∀ s, V₂ s = c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a V₂))
    (s : SchedulingState N M hHat) :
    ∃ a, |V₁ s - V₂ s| ≤ γ * env.stateExpectation s a (fun s' ↦ |V₁ s' - V₂ s'|) := by
  rcases le_total (V₁ s) (V₂ s) with hle | hle
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a V₂)
    refine ⟨a, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, h₁ s, h₂ s, ha]
    have hle1 : env.stateExpectation s a V₁ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ env.stateExpectation s a' V₁) :=
      Finset.le_sup' (fun a' ↦ env.stateExpectation s a' V₁) (Finset.mem_univ a)
    have hdiff : env.stateExpectation s a V₂ - env.stateExpectation s a V₁ ≤
        env.stateExpectation s a (fun s' ↦ |V₁ s' - V₂ s'|) := by
      rw [stateExpectation_sub]
      exact stateExpectation_mono env s a fun s' ↦ (neg_sub (V₁ s') (V₂ s')).symm ▸ neg_le_abs _
    nlinarith [mul_le_mul_of_nonneg_left hle1 hγ₀, mul_le_mul_of_nonneg_left hdiff hγ₀]
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a V₁)
    refine ⟨a, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hle), h₁ s, h₂ s, ha]
    have hle2 : env.stateExpectation s a V₂ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ env.stateExpectation s a' V₂) :=
      Finset.le_sup' (fun a' ↦ env.stateExpectation s a' V₂) (Finset.mem_univ a)
    have hdiff : env.stateExpectation s a V₁ - env.stateExpectation s a V₂ ≤
        env.stateExpectation s a (fun s' ↦ |V₁ s' - V₂ s'|) := by
      rw [stateExpectation_sub]
      exact stateExpectation_mono env s a fun s' ↦ le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_left hle2 hγ₀, mul_le_mul_of_nonneg_left hdiff hγ₀]

theorem bellman_fixedPoint_unique (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    {V₁ V₂ : SchedulingState N M hHat → ℝ}
    (h₁ : ∀ s, V₁ s = c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a V₁))
    (h₂ : ∀ s, V₂ s = c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a V₂))
    (hBdd : ∃ C : ℝ, ∀ s, |V₁ s - V₂ s| ≤
      C * ∑ n : Fin N, ∑' t : ℕ,
        γ ^ t * c.cost n ⟨(s.1 n).1 + t, Nat.add_pos_left (s.1 n).2 t⟩) :
    V₁ = V₂ := by
  obtain ⟨C, hC⟩ := hBdd
  have hbound : ∀ (T : ℕ) (s : SchedulingState N M hHat),
      |V₁ s - V₂ s| ≤ max C 0 * subgeoTail c γ T s.1 + γ ^ T * 0 :=
    bellman_diff_le_subgeoTail env c hγ₀ hc (bellman_opt_diff_step env c hγ₀ h₁ h₂)
      (le_max_right C 0) fun s ↦ by
      rw [add_zero]
      have hsub : subgeoTail c γ 0 s.1 = ∑ n : Fin N, ∑' t : ℕ,
          γ ^ t * c.cost n ⟨(s.1 n).1 + t, Nat.add_pos_left (s.1 n).2 t⟩ := by
        simp [subgeoTail]
      refine (hC s).trans ?_
      rw [← hsub]
      exact mul_le_mul_of_nonneg_right (le_max_left C 0) (subgeoTail_nonneg c hγ₀ 0 s.1)
  ext s
  have hle0 : |V₁ s - V₂ s| ≤ 0 := by
    have ht : Filter.Tendsto (fun T : ℕ ↦ max C 0 * subgeoTail c γ T s.1 + γ ^ T * 0)
        Filter.atTop (nhds (max C 0 * 0 + 0)) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.mul (tendsto_subgeoTail_zero c γ s.1)
    have hzero : |V₁ s - V₂ s| ≤ max C 0 * 0 + 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ht
        (Filter.Eventually.of_forall fun T ↦ hbound T s)
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

theorem optV_unique_of_bellman (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    {V : SchedulingState N M hHat → ℝ}
    (hV : ∀ s, V s = c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a V))
    (hBdd : ∃ C : ℝ, ∀ s, |V s| ≤
      C * ∑ n : Fin N, ∑' t : ℕ,
        γ ^ t * c.cost n ⟨(s.1 n).1 + t, Nat.add_pos_left (s.1 n).2 t⟩) :
    V = optV env c γ := by
  obtain ⟨C, hC⟩ := hBdd
  refine bellman_fixedPoint_unique env c hγ₀ hc hV (optV_eq_bellman env c hγ₀ hc)
    ⟨C + 1, fun s ↦ ?_⟩
  have hopt_abs : |optV env c γ s| ≤ subgeoTail c γ 0 s.1 := by
    rw [abs_of_nonpos (optV_nonpos env c hγ₀ hc s)]
    exact neg_le.mp (neg_subgeoTail_le_optV env c hγ₀ hc s)
  have h1 := (abs_sub (V s) (optV env c γ s)).trans (add_le_add (hC s) hopt_abs)
  simpa only [subgeoTail, zero_add, add_mul, one_mul] using h1

theorem optV_unique_of_bellman_of_bdd (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hc : SubgeometricCost c γ)
    [Nonempty (SchedulingAction N M)] {V : SchedulingState N M hHat → ℝ}
    (hV : ∀ s, V s = c.reward s + γ * Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ env.stateExpectation s a V))
    (hBdd : ∃ B : ℝ, ∀ s, |V s| ≤ B) :
    V = optV env c γ := by
  obtain ⟨B, hB⟩ := hBdd
  have hbound : ∀ (T : ℕ) (s : SchedulingState N M hHat),
      |V s - optV env c γ s| ≤ 1 * subgeoTail c γ T s.1 + γ ^ T * max B 0 :=
    bellman_diff_le_subgeoTail env c hγ₀ hc
      (bellman_opt_diff_step env c hγ₀ hV (optV_eq_bellman env c hγ₀ hc))
      zero_le_one fun s ↦ by
      have hopt_abs : |optV env c γ s| ≤ subgeoTail c γ 0 s.1 := by
        rw [abs_of_nonpos (optV_nonpos env c hγ₀ hc s)]
        exact neg_le.mp (neg_subgeoTail_le_optV env c hγ₀ hc s)
      rw [one_mul, add_comm]
      exact (abs_sub (V s) (optV env c γ s)).trans
        (add_le_add ((hB s).trans (le_max_left B 0)) hopt_abs)
  ext s
  have hle0 : |V s - optV env c γ s| ≤ 0 := by
    have ht : Filter.Tendsto (fun T : ℕ ↦ 1 * subgeoTail c γ T s.1 + γ ^ T * max B 0)
        Filter.atTop (nhds (1 * 0 + 0 * max B 0)) :=
      (tendsto_const_nhds.mul (tendsto_subgeoTail_zero c γ s.1)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul tendsto_const_nhds)
    have hzero : |V s - optV env c γ s| ≤ 1 * 0 + 0 * max B 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ht
        (Filter.Eventually.of_forall fun T ↦ hbound T s)
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

theorem policyV_unique_of_bellman (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) (π : SchedulingPolicy N M hHat)
    {V : SchedulingState N M hHat → ℝ}
    (hV : ∀ s, V s = c.reward s + γ * env.stateExpectation s (π s) V)
    (hBdd : ∃ C : ℝ, ∀ s, |V s| ≤
      C * ∑ n : Fin N, ∑' t : ℕ,
        γ ^ t * c.cost n ⟨(s.1 n).1 + t, Nat.add_pos_left (s.1 n).2 t⟩) :
    V = policyV env c γ π := by
  obtain ⟨C, hC⟩ := hBdd
  have hstep : ∀ s, ∃ a, |V s - policyV env c γ π s| ≤
      γ * env.stateExpectation s a (fun s' ↦ |V s' - policyV env c γ π s'|) := by
    intro s
    refine ⟨π s, ?_⟩
    rw [hV s, policyV_eq_bellman env c hγ₀ hc π s]
    have hsub : c.reward s + γ * env.stateExpectation s (π s) V -
        (c.reward s + γ * env.stateExpectation s (π s) (policyV env c γ π)) =
        γ * env.stateExpectation s (π s) (fun s' ↦ V s' - policyV env c γ π s') := by
      rw [← stateExpectation_sub]
      ring
    rw [hsub, abs_mul, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (abs_stateExpectation_le env s (π s) _) hγ₀
  have hpi_abs : ∀ s, |policyV env c γ π s| ≤ subgeoTail c γ 0 s.1 := by
    intro s
    rw [abs_of_nonpos (policyV_nonpos env c hγ₀ hc π s), neg_le, policyV_apply]
    refine le_ciInf fun T ↦ ?_
    simpa only [subgeoTail, zero_add] using neg_tsum_le_policyValFin env c hγ₀ hc π T s
  have hbound : ∀ (T : ℕ) (s : SchedulingState N M hHat),
      |V s - policyV env c γ π s| ≤ max (C + 1) 0 * subgeoTail c γ T s.1 + γ ^ T * 0 :=
    bellman_diff_le_subgeoTail env c hγ₀ hc hstep (le_max_right (C + 1) 0) fun s ↦ by
      rw [add_zero]
      have hsub : subgeoTail c γ 0 s.1 = ∑ n : Fin N, ∑' t : ℕ,
          γ ^ t * c.cost n ⟨(s.1 n).1 + t, Nat.add_pos_left (s.1 n).2 t⟩ := by
        simp [subgeoTail]
      have htri : |V s - policyV env c γ π s| ≤ C * subgeoTail c γ 0 s.1 + subgeoTail c γ 0 s.1 :=
        (abs_sub (V s) (policyV env c γ π s)).trans
          (add_le_add ((hC s).trans_eq (by rw [hsub])) (hpi_abs s))
      have hrew : C * subgeoTail c γ 0 s.1 + subgeoTail c γ 0 s.1 =
          (C + 1) * subgeoTail c γ 0 s.1 := by ring
      rw [hrew] at htri
      exact htri.trans (mul_le_mul_of_nonneg_right (le_max_left (C + 1) 0)
        (subgeoTail_nonneg c hγ₀ 0 s.1))
  ext s
  have hle0 : |V s - policyV env c γ π s| ≤ 0 := by
    have ht : Filter.Tendsto (fun T : ℕ ↦ max (C + 1) 0 * subgeoTail c γ T s.1 + γ ^ T * 0)
        Filter.atTop (nhds (max (C + 1) 0 * 0 + 0)) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.mul (tendsto_subgeoTail_zero c γ s.1)
    have hzero : |V s - policyV env c γ π s| ≤ max (C + 1) 0 * 0 + 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ht
        (Filter.Eventually.of_forall fun T ↦ hbound T s)
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

theorem policyV_eq_optV_optPolicy (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    policyV env c γ (optPolicy env c γ) s = optV env c γ s := by
  have heq : optV env c γ = policyV env c γ (optPolicy env c γ) := by
    refine policyV_unique_of_bellman env c hγ₀ hc (optPolicy env c γ)
      (optV_eq_bellman_optPolicy env c hγ₀ hc) ⟨1, fun s' ↦ ?_⟩
    rw [one_mul, abs_of_nonpos (optV_nonpos env c hγ₀ hc s')]
    simpa only [subgeoTail, zero_add] using neg_le.mp (neg_subgeoTail_le_optV env c hγ₀ hc s')
  exact (congrFun heq s).symm

theorem optQ_eq_policyQ_optPolicy (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) (a : SchedulingAction N M) :
    optQ env c γ s a = policyQ env c γ (optPolicy env c γ) s a := by
  rw [optQ_apply, policyQ_apply]
  exact congrArg (fun V ↦ c.reward s + γ * env.stateExpectation s a V)
    (funext fun s' ↦ (policyV_eq_optV_optPolicy env c hγ₀ hc s').symm)

theorem optV_eq_iSup_policyV (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (s : SchedulingState N M hHat) :
    optV env c γ s = ⨆ π : SchedulingPolicy N M hHat, policyV env c γ π s := by
  apply le_antisymm
  · rw [← policyV_eq_optV_optPolicy env c hγ₀ hc s]
    refine le_ciSup (f := fun π ↦ policyV env c γ π s) ?_ (optPolicy env c γ)
    exact ⟨0, Set.forall_mem_range.mpr fun π ↦ policyV_nonpos env c hγ₀ hc π s⟩
  · exact ciSup_le fun π ↦ policyV_le_optV env c hγ₀ hc π s

theorem infPolicyCostENN_eq_ofReal_neg_policyV (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ≥0) (hc : SubgeometricCost c (γ : ℝ))
    (π : SchedulingPolicy N M hHat) (s : SchedulingState N M hHat) :
    infPolicyCostENN env c γ π s = ENNReal.ofReal (-policyV env c (γ : ℝ) π s) := by
  have h1 := tendsto_policyCostENN_infPolicyCostENN env c γ π s
  have h2 : Filter.Tendsto (fun T : ℕ ↦ ENNReal.ofReal (-policyValFin env c (γ : ℝ) π T s))
      Filter.atTop (nhds (ENNReal.ofReal (-policyV env c (γ : ℝ) π s))) :=
    (ENNReal.continuous_ofReal.comp continuous_neg).continuousAt.tendsto.comp
      (tendsto_policyValFin_policyV env c γ.coe_nonneg hc π s)
  have h2' : Filter.Tendsto (fun T : ℕ ↦ policyCostENN env c γ π T s) Filter.atTop
      (nhds (ENNReal.ofReal (-policyV env c (γ : ℝ) π s))) :=
    h2.congr fun T ↦ (policyCostENN_eq_ofReal_neg_policyValFin env c γ π T s).symm
  exact tendsto_nhds_unique h1 h2'

theorem infOptCostENN_eq_ofReal_neg_optV (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ≥0) (hc : SubgeometricCost c (γ : ℝ))
    [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat) :
    infOptCostENN env c γ s = ENNReal.ofReal (-optV env c (γ : ℝ) s) := by
  apply le_antisymm
  · rw [infOptCostENN_apply]
    refine (iInf_le _ (optPolicy env c (γ : ℝ))).trans_eq ?_
    rw [infPolicyCostENN_eq_ofReal_neg_policyV env c γ hc,
      policyV_eq_optV_optPolicy env c γ.coe_nonneg hc s]
  · rw [infOptCostENN_apply]
    refine le_iInf fun π ↦ ?_
    rw [infPolicyCostENN_eq_ofReal_neg_policyV env c γ hc]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (policyV_le_optV env c γ.coe_nonneg hc π s))

theorem optPolicy_minimizes_infPolicyCostENN (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ≥0) (hc : SubgeometricCost c (γ : ℝ))
    [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat) :
    infPolicyCostENN env c γ (optPolicy env c (γ : ℝ)) s = infOptCostENN env c γ s := by
  rw [infPolicyCostENN_eq_ofReal_neg_policyV env c γ hc,
    policyV_eq_optV_optPolicy env c γ.coe_nonneg hc s,
    infOptCostENN_eq_ofReal_neg_optV env c γ hc]

theorem optPolicy_minimizes_problem1CostENN (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ≥0) (hc : SubgeometricCost c (γ : ℝ))
    [Nonempty (SchedulingAction N M)] (s : SchedulingState N M hHat) :
    problem1CostENN env c γ (optPolicy env c (γ : ℝ)) s = problem1OptENN env c γ s := by
  rw [problem1CostENN_apply, problem1OptENN_apply,
    optPolicy_minimizes_infPolicyCostENN env c γ hc s]

end OptimalValueAndBellman

/-! ### 4. Lemma 1: Monotonicity of V with respect to AoI states -/

section MonotoneV

variable {N M hHat : ℕ}

/-- Finite-horizon version of Lemma 1: `V_T(τ₂, H) ≤ V_T(τ₁, H)` whenever `τ₁ ≤ τ₂`. -/
theorem optValFin_antitone_aoi (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) [Nonempty (SchedulingAction N M)] (T : ℕ)
    {τ₁ τ₂ : AoIState N} (H : ChannelState N M hHat) (hτ : τ₁ ≤ τ₂) :
    optValFin env c γ T (τ₂, H) ≤ optValFin env c γ T (τ₁, H) := by
  induction T generalizing τ₁ τ₂ H with
  | zero => simp
  | succ T ih =>
    rw [optValFin_succ, optValFin_succ]
    have hrew : c.reward (M := M) (hHat := hHat) (τ₂, H) ≤ c.reward (τ₁, H) :=
      c.reward_antitone H hτ
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ env.stateExpectation (τ₂, H) a (optValFin env c γ T)) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ env.stateExpectation (τ₁, H) a (optValFin env c γ T)) := by
      refine Finset.sup'_le _ _ fun a _ ↦ ?_
      refine (stateExpectation_antitone_aoi env H a hτ
        (fun H' hτ' ↦ ih H' hτ')).trans ?_
      exact Finset.le_sup' (fun a' ↦ env.stateExpectation (τ₁, H) a' (optValFin env c γ T))
        (Finset.mem_univ a)
    linarith [mul_le_mul_of_nonneg_left hsup hγ₀]

/-- Antitonicity of the optimal infinite-horizon value function `V` with respect to the AoI
vector (`\label{lemma:monotone V}`). -/
theorem optV_antitone_aoi (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    {τ₁ τ₂ : AoIState N} (H : ChannelState N M hHat) (hτ : τ₁ ≤ τ₂) :
    optV env c γ (τ₂, H) ≤ optV env c γ (τ₁, H) :=
  le_of_tendsto_of_tendsto (tendsto_optValFin_optV env c hγ₀ hc (τ₂, H))
    (tendsto_optValFin_optV env c hγ₀ hc (τ₁, H))
    (Filter.Eventually.of_forall fun T ↦ optValFin_antitone_aoi env c hγ₀ T H hτ)

/-- Lemma 1 (`\label{lemma:monotone V}`): monotonicity of the optimal state-value function `V`
with respect to a single device's AoI coordinate. -/
theorem optV_updateAoI_le (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hc : SubgeometricCost c γ) [Nonempty (SchedulingAction N M)]
    (τ : AoIState N) (H : ChannelState N M hHat) (n : Fin N) {τn' : ℕ+}
    (hτn : τ n ≤ τn') :
    optV env c γ (updateAoI τ n τn', H) ≤ optV env c γ (τ, H) :=
  optV_antitone_aoi env c hγ₀ hc H (le_updateAoI τ n hτn)

end MonotoneV

/-! ### 5. DDPG transitions and temporal difference error -/

section DDPGTransition

variable {N M hHat : ℕ}

/-- Sampled MDP transition tuple `\mathcal{T}_i = (\mathbf{s}_i, \mathbf{a}_i, r_i,
\mathbf{s}_{i+1})` used in DDPG training (Section III-C). -/
@[ext]
structure Transition (N M hHat : ℕ) where
  /-- Current MDP state `\mathbf{s}_i`. -/
  s : SchedulingState N M hHat
  /-- Executed scheduling action `\mathbf{a}_i`. -/
  a : SchedulingAction N M
  /-- Observed immediate reward `r_i`. -/
  r : ℝ
  /-- Next MDP state `\mathbf{s}_{i+1}`. -/
  sNext : SchedulingState N M hHat

/-- Temporal difference target
`y_i = r_i + \gamma \max_{\mathbf{a}_{i+1}} Q(\mathbf{s}_{i+1}, \mathbf{a}_{i+1})`
(`\label{eq:TD}`). -/
@[expose] noncomputable def tdTarget
    (Q : SchedulingState N M hHat → SchedulingAction N M → ℝ) [Nonempty (SchedulingAction N M)]
    (γ : ℝ) (tr : Transition N M hHat) : ℝ :=
  tr.r + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q tr.sNext a')

lemma tdTarget_def
    (Q : SchedulingState N M hHat → SchedulingAction N M → ℝ) [Nonempty (SchedulingAction N M)]
    (γ : ℝ) :
    tdTarget Q γ = fun tr ↦
      tr.r + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q tr.sNext a') := rfl

@[simp, grind =]
lemma tdTarget_apply
    (Q : SchedulingState N M hHat → SchedulingAction N M → ℝ) [Nonempty (SchedulingAction N M)]
    (γ : ℝ) (tr : Transition N M hHat) :
    tdTarget Q γ tr =
      tr.r + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q tr.sNext a') := rfl

/-- Squared temporal difference error `\mathsf{TD}_i^2 = (y_i - Q(\mathbf{s}_i, \mathbf{a}_i))^2`
(`\label{eq:TD}`). -/
@[expose] noncomputable def tdErrorSq
    (Q : SchedulingState N M hHat → SchedulingAction N M → ℝ) [Nonempty (SchedulingAction N M)]
    (γ : ℝ) (tr : Transition N M hHat) : ℝ :=
  (tdTarget Q γ tr - Q tr.s tr.a) ^ 2

lemma tdErrorSq_def
    (Q : SchedulingState N M hHat → SchedulingAction N M → ℝ) [Nonempty (SchedulingAction N M)]
    (γ : ℝ) :
    tdErrorSq Q γ = fun tr ↦ (tdTarget Q γ tr - Q tr.s tr.a) ^ 2 := rfl

@[simp, grind =]
lemma tdErrorSq_apply
    (Q : SchedulingState N M hHat → SchedulingAction N M → ℝ) [Nonempty (SchedulingAction N M)]
    (γ : ℝ) (tr : Transition N M hHat) :
    tdErrorSq Q γ tr = (tdTarget Q γ tr - Q tr.s tr.a) ^ 2 := rfl

theorem tdErrorSq_nonneg
    (Q : SchedulingState N M hHat → SchedulingAction N M → ℝ) [Nonempty (SchedulingAction N M)]
    (γ : ℝ) (tr : Transition N M hHat) :
    0 ≤ tdErrorSq Q γ tr :=
  sq_nonneg _

/-- When `Q` satisfies the Bellman equation (`\label{eq:optimal Q}`) and `sNext` realizes the
expected optimal continuation value, the squared TD error vanishes (`\label{eq:TD}`). -/
theorem tdErrorSq_eq_zero_of_bellman (env : ChannelEnvironment N M hHat) (c : SemanticCost N)
    (γ : ℝ) [Nonempty (SchedulingAction N M)]
    (Q : SchedulingState N M hHat → SchedulingAction N M → ℝ)
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a
      (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')))
    (s sNext : SchedulingState N M hHat) (a : SchedulingAction N M)
    (hNext : Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q sNext a') =
      env.stateExpectation s a
        (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))) :
    tdErrorSq Q γ ⟨s, a, c.reward s, sNext⟩ = 0 := by
  rw [tdErrorSq_apply, tdTarget_apply, hNext, ← hBellman s a, sub_self, sq, mul_zero]

/-- In expectation over `sNext`, a Bellman-consistent `Q` has zero mean TD residual
(`\label{eq:optimal Q}`, `\label{eq:TD}`). -/
theorem expected_tdResidual_eq_zero_of_bellman (env : ChannelEnvironment N M hHat)
    (c : SemanticCost N) (γ : ℝ) [Nonempty (SchedulingAction N M)]
    (Q : SchedulingState N M hHat → SchedulingAction N M → ℝ)
    (hBellman : ∀ s a, Q s a = c.reward s + γ * env.stateExpectation s a
      (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')))
    (s : SchedulingState N M hHat) (a : SchedulingAction N M) :
    env.stateExpectation s a
      (fun sNext ↦ tdTarget Q γ ⟨s, a, c.reward s, sNext⟩ - Q s a) = 0 := by
  rw [ChannelEnvironment.stateExpectation_def]
  have hsum : (∑ rx : Fin N → Bool, ∑ H' : ChannelState N M hHat,
      (env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal *
        (tdTarget Q γ ⟨s, a, c.reward s, (nextAoI s.1 rx, H')⟩ - Q s a)) =
      (c.reward s + γ * env.stateExpectation s a
        (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))) - Q s a := by
    simp_rw [tdTarget_apply, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
    have hconst1 : (∑ rx : Fin N → Bool, ∑ H' : ChannelState N M hHat,
        (env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal * c.reward s) =
        c.reward s := stateExpectation_const env s a (c.reward s)
    have hconst2 : (∑ rx : Fin N → Bool, ∑ H' : ChannelState N M hHat,
        (env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal * Q s a) =
        Q s a := stateExpectation_const env s a (Q s a)
    have hmid : (∑ rx : Fin N → Bool, ∑ H' : ChannelState N M hHat,
        (env.receptionPMF s.2 a rx).toReal * (env.channelPMF H').toReal *
          (γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ Q (nextAoI s.1 rx, H') a'))) =
        γ * env.stateExpectation s a
          (fun s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')) := by
      rw [ChannelEnvironment.stateExpectation_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rx _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H' _ ↦ by ring
    rw [hconst1, hconst2, hmid]
  rw [hsum, ← hBellman s a, sub_self]

end DDPGTransition

end Papers.arxiv_2305_13706
