module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Betül Durak, Kim Laine, Simon Langowski,
   Radames Cruz Moreno, Robert Sim, Shrey Jain, "Sandi: A System for Accountability and
   Applications in Direct Communication (Extended Abstract)", arXiv:2311.04861,
   https://arxiv.org/abs/2311.04861. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2311_04861.ScoreUpdate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sender Optimality in Sandi (Section 4, Theorem 1)

Formalizes the stochastic sender decision model and Theorem 1 (informal)
(`th:optimality_informal`, `main.tex:358-399`) of Durak et al. (`arXiv:2311.04861`).

Within each epoch, a sender with reputation `y = rep sc` repeatedly chooses whether to wait for
the next epoch or send a message `m`, earning expected reward `q(m, y) * reward(m)` and incurring
a report with probability `p(m, y) > 0`. Sending a fixed message `m` until receiving one report
has geometric waiting time and exact expected reward `(q(m, y) / p(m, y)) * reward(m)`
(`tsum_geomExpectedReward`), which upper-bounds every adaptive within-epoch decision tree
(`epochValue_le_of_bellman`).

Across `n` epochs under any admissible score update `upd` (in particular `sandiUpd`), we prove
three complementary formulations of Theorem 1:

1. **Continuation-value `n`-epoch optimality** (`exists_optimal_threshold_strategy_of_admissible`,
   `sandi_optimality_with_continuation`): for any monotone terminal value `V₀` satisfying the
   marginal score-value bound `d * scoreEfficiency sc ≤ V₀ sc - V₀ (sc - d)` (canonically
   `V₀ sc = sc * scoreEfficiency M`), an optimal strategy sends efficiency-maximizing messages
   until receiving `x* ≤ k` reports in **every** epoch.
2. **Budgeted finite-horizon optimality with `V₀ = 0`**
   (`sandi_budgeted_optimality_nonfinal_le_tolerance`): with zero terminal value and any finite
   report budget `B`, an optimal strategy takes `x* ≤ min k B ≤ k` reports in **every non-final
   epoch**, pushing excess reports to the final epoch (`main.tex:212`).
3. **Infinite-horizon long-run average optimality with `V₀ = 0`**
   (`sandi_longRunAverage_upper_bound`, `sandi_longRunAverage_optimal_threshold`): every
   bounded-debt policy has long-run average expected reward at most `k * scoreEfficiency M`,
   achieved by a stationary `≤ k`-report efficiency-maximizing strategy.

We also prove boundary results showing why a terminal value, budget, or average-reward objective
is mathematically necessary (`unbounded_finiteHorizon_without_terminal_or_budget`) and why
`b > 1` permits a pump-and-dump oscillation exceeding `k` reports per epoch
(`pump_and_dump_beats_tolerance_of_one_lt_b`).

## Main definitions

* `Papers.arxiv_2311_04861.SenderEnv`: sender reward/report model `(rep, q, reward, p)`.
* `Papers.arxiv_2311_04861.EpochStrat`, `Papers.arxiv_2311_04861.GameStrat`: finite-depth
  adaptive within-epoch and multi-epoch sender strategies.
* `Papers.arxiv_2311_04861.ThresholdStrat`: send-until-`target`-reports threshold strategies
  and `ThresholdStrat.IsGreedyBounded`.
* `Papers.arxiv_2311_04861.bellmanVal`, `Papers.arxiv_2311_04861.budgetBellmanVal`: exact
  Bellman value functions.

## Main results

* `Papers.arxiv_2311_04861.tsum_geomExpectedReward`: geometric-series expected reward per
  report equals `(q(m, y) / p(m, y)) * reward(m)`.
* `Papers.arxiv_2311_04861.epochValue_le_of_bellman`: supermartingale dominance over all
  adaptive within-epoch strategies.
* `Papers.arxiv_2311_04861.exists_optimal_threshold_strategy_of_admissible`: general Theorem 1
  for any admissible score update function (`main.tex:394-399`).
* `Papers.arxiv_2311_04861.sandi_optimality_with_continuation`: Theorem 1 specialized to
  `sandiUpd` with canonical continuation value `sc * scoreEfficiency M`.
* `Papers.arxiv_2311_04861.sandi_budgeted_optimality_nonfinal_le_tolerance`: budgeted `V₀ = 0`
  Theorem 1 pushing excess reports to the last epoch (`main.tex:212`).
* `Papers.arxiv_2311_04861.sandi_longRunAverage_optimal_threshold`: infinite-horizon average
  optimality of a `≤ k`-report greedy-ratio strategy.
-/

public section

namespace Papers.arxiv_2311_04861

open Filter Topology

universe u v

/-- The sender's reward and reporting environment (`main.tex:318-319, 363-375`):
a monotone reputation function `rep : ℝ → Rep` into a totally ordered reputation space `Rep`,
reward probability `q(m, y)` increasing in `y`, nonnegative reward value `reward(m)`, and
positive report probability `p(m, y)` decreasing in `y`. -/
structure SenderEnv (Msg : Type u) (Rep : Type v) [LinearOrder Rep] where
  /-- Monotonically increasing coarsened reputation function `y(·)` (`main.tex:319`). -/
  rep : ℝ → Rep
  /-- Reputation is monotonically increasing in the score. -/
  rep_mono : Monotone rep
  /-- Receiver reward probability `q(m, y)` (`main.tex:366`). -/
  q : Msg → Rep → ℝ
  /-- Mutual-benefit reward value `Reward(m)` (`main.tex:366`). -/
  reward : Msg → ℝ
  /-- Receiver report probability `p(m, y)` (`main.tex:367`). -/
  p : Msg → Rep → ℝ
  /-- Reward probabilities are nonnegative. -/
  q_nonneg : ∀ m y, 0 ≤ q m y
  /-- Reward probabilities are at most `1`. -/
  q_le_one : ∀ m y, q m y ≤ 1
  /-- For fixed `m`, `q(m, ·)` is monotonically increasing (`main.tex:371`). -/
  q_mono : ∀ m, Monotone (q m)
  /-- Message rewards are nonnegative. -/
  reward_nonneg : ∀ m, 0 ≤ reward m
  /-- Report probabilities are strictly positive (so the efficiency ratio `q / p` is finite). -/
  p_pos : ∀ m y, 0 < p m y
  /-- Report probabilities are at most `1`. -/
  p_le_one : ∀ m y, p m y ≤ 1
  /-- For fixed `m`, `p(m, ·)` is monotonically decreasing (`main.tex:371`). -/
  p_anti : ∀ m, Antitone (p m)
  /-- At each reputation `y`, the ratio `(q(m, y) / p(m, y)) * reward(m)` attains a maximum
  (`main.tex:397`). -/
  exists_max_efficiency : ∀ y : Rep, ∃ mStar : Msg,
    ∀ m : Msg, (q m y / p m y) * reward m ≤ (q mStar y / p mStar y) * reward mStar

/-- Construct a `SenderEnv` on any nonempty finite message space `Msg`, discharging
`exists_max_efficiency` automatically via `Finset.exists_max_image`. -/
def SenderEnv.ofFintype {Msg : Type u} {Rep : Type v} [Fintype Msg] [Nonempty Msg]
    [LinearOrder Rep]
    (rep : ℝ → Rep) (rep_mono : Monotone rep)
    (q : Msg → Rep → ℝ) (reward : Msg → ℝ) (p : Msg → Rep → ℝ)
    (q_nonneg : ∀ m y, 0 ≤ q m y) (q_le_one : ∀ m y, q m y ≤ 1)
    (q_mono : ∀ m, Monotone (q m)) (reward_nonneg : ∀ m, 0 ≤ reward m)
    (p_pos : ∀ m y, 0 < p m y) (p_le_one : ∀ m y, p m y ≤ 1)
    (p_anti : ∀ m, Antitone (p m)) : SenderEnv Msg Rep where
  rep := rep
  rep_mono := rep_mono
  q := q
  reward := reward
  p := p
  q_nonneg := q_nonneg
  q_le_one := q_le_one
  q_mono := q_mono
  reward_nonneg := reward_nonneg
  p_pos := p_pos
  p_le_one := p_le_one
  p_anti := p_anti
  exists_max_efficiency y := by
    obtain ⟨mStar, _, hm⟩ :=
      Finset.exists_max_image Finset.univ (fun m ↦ (q m y / p m y) * reward m) Finset.univ_nonempty
    exact ⟨mStar, fun m ↦ hm m (Finset.mem_univ m)⟩

section EnvAPI

variable {Msg : Type u} {Rep : Type v} [LinearOrder Rep] (env : SenderEnv Msg Rep)

/-- Expected immediate reward `q(m, y) * Reward(m)` from sending message `m` at reputation `y`
(`main.tex:366`). -/
def SenderEnv.expectedReward (m : Msg) (y : Rep) : ℝ :=
  env.q m y * env.reward m

/-- Reward-to-report efficiency ratio `(q(m, y) / p(m, y)) * Reward(m)` (`main.tex:397`). -/
noncomputable def SenderEnv.efficiency (m : Msg) (y : Rep) : ℝ :=
  (env.q m y / env.p m y) * env.reward m

/-- A message maximizing the efficiency ratio at reputation `y`. -/
noncomputable def SenderEnv.bestMsg (y : Rep) : Msg :=
  (env.exists_max_efficiency y).choose

/-- Maximal efficiency ratio attainable at reputation `y`. -/
noncomputable def SenderEnv.maxEfficiency (y : Rep) : ℝ :=
  env.efficiency (env.bestMsg y) y

/-- Maximal efficiency ratio as a function of the sender's current score `sc`. -/
noncomputable def SenderEnv.scoreEfficiency (sc : ℝ) : ℝ :=
  env.maxEfficiency (env.rep sc)

/-- Immediate expected reward is nonnegative. -/
theorem SenderEnv.expectedReward_nonneg (m : Msg) (y : Rep) :
    0 ≤ env.expectedReward m y :=
  mul_nonneg (env.q_nonneg m y) (env.reward_nonneg m)

/-- Efficiency ratio is nonnegative. -/
theorem SenderEnv.efficiency_nonneg (m : Msg) (y : Rep) :
    0 ≤ env.efficiency m y :=
  mul_nonneg (div_nonneg (env.q_nonneg m y) (env.p_pos m y).le) (env.reward_nonneg m)

/-- Immediate expected reward equals `p(m, y) * efficiency(m, y)`. -/
theorem SenderEnv.expectedReward_eq_p_mul_efficiency (m : Msg) (y : Rep) :
    env.expectedReward m y = env.p m y * env.efficiency m y := by
  have hp : env.p m y ≠ 0 := (env.p_pos m y).ne'
  simp only [SenderEnv.expectedReward, SenderEnv.efficiency]
  field_simp [hp]

/-- For fixed `m`, efficiency is monotonically increasing in reputation `y`. -/
theorem SenderEnv.efficiency_mono (m : Msg) : Monotone (env.efficiency m) := by
  intro y₁ y₂ hy
  simp only [SenderEnv.efficiency]
  refine mul_le_mul_of_nonneg_right ?_ (env.reward_nonneg m)
  exact div_le_div₀ (env.q_nonneg m y₂) (env.q_mono m hy) (env.p_pos m y₂) (env.p_anti m hy)

/-- Every message has efficiency at most `maxEfficiency y`. -/
theorem SenderEnv.efficiency_le_maxEfficiency (m : Msg) (y : Rep) :
    env.efficiency m y ≤ env.maxEfficiency y :=
  (env.exists_max_efficiency y).choose_spec m

/-- `bestMsg y` attains `maxEfficiency y`. -/
theorem SenderEnv.efficiency_bestMsg (y : Rep) :
    env.efficiency (env.bestMsg y) y = env.maxEfficiency y := by
  rfl

/-- Maximal efficiency is nonnegative. -/
theorem SenderEnv.maxEfficiency_nonneg (y : Rep) :
    0 ≤ env.maxEfficiency y :=
  env.efficiency_nonneg (env.bestMsg y) y

/-- Score efficiency is nonnegative. -/
theorem SenderEnv.scoreEfficiency_nonneg (sc : ℝ) :
    0 ≤ env.scoreEfficiency sc :=
  env.maxEfficiency_nonneg (env.rep sc)

/-- Maximal efficiency is monotonically increasing in reputation `y`. -/
theorem SenderEnv.maxEfficiency_mono : Monotone env.maxEfficiency := by
  intro y₁ y₂ hy
  calc env.maxEfficiency y₁
      = env.efficiency (env.bestMsg y₁) y₁ := rfl
    _ ≤ env.efficiency (env.bestMsg y₁) y₂ := env.efficiency_mono (env.bestMsg y₁) hy
    _ ≤ env.maxEfficiency y₂ := env.efficiency_le_maxEfficiency (env.bestMsg y₁) y₂

/-- Score efficiency `sc ↦ maxEfficiency (rep sc)` is monotonically increasing in `sc`. -/
theorem SenderEnv.scoreEfficiency_mono : Monotone env.scoreEfficiency :=
  env.maxEfficiency_mono.comp env.rep_mono

/-- Immediate expected reward is at most `p(m, y) * maxEfficiency y`. -/
theorem SenderEnv.expectedReward_le_p_mul_maxEfficiency (m : Msg) (y : Rep) :
    env.expectedReward m y ≤ env.p m y * env.maxEfficiency y := by
  rw [env.expectedReward_eq_p_mul_efficiency]
  exact mul_le_mul_of_nonneg_left (env.efficiency_le_maxEfficiency m y) (env.p_pos m y).le

/-! ### Geometric waiting-time expectation per report (`tsum`) -/

/-- Sending `m` repeatedly until the first report produces a valid geometric distribution over
the number `k` of unreported sends before the first report. -/
theorem SenderEnv.hasSum_geomReportProb (m : Msg) (y : Rep) :
    HasSum (fun k : ℕ ↦ (1 - env.p m y) ^ k * env.p m y) 1 := by
  have hp0 : 0 < env.p m y := env.p_pos m y
  have hp1 : env.p m y ≤ 1 := env.p_le_one m y
  have hgeom :=
    (hasSum_geometric_of_lt_one (r := 1 - env.p m y) (by linarith) (by linarith)).mul_right
      (env.p m y)
  have hval : (1 - (1 - env.p m y))⁻¹ * env.p m y = 1 := by
    have hpne : env.p m y ≠ 0 := hp0.ne'
    field_simp [hpne]
    ring
  rwa [hval] at hgeom

/-- Expected number of sends until the first report when repeatedly sending `m` equals
`1 / p(m, y)`. -/
theorem SenderEnv.hasSum_geomExpectedSends (m : Msg) (y : Rep) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * ((1 - env.p m y) ^ k * env.p m y)) (env.p m y)⁻¹ := by
  have hp0 : 0 < env.p m y := env.p_pos m y
  have hp1 : env.p m y ≤ 1 := env.p_le_one m y
  have hpne : env.p m y ≠ 0 := hp0.ne'
  set r : ℝ := 1 - env.p m y
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    exact hr1
  have h1 : HasSum (fun k : ℕ ↦ (k : ℝ) * (r ^ k * env.p m y)) ((r / (1 - r) ^ 2) * env.p m y) := by
    simpa [mul_assoc] using (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (env.p m y)
  have h2 : HasSum (fun k : ℕ ↦ r ^ k * env.p m y) 1 := env.hasSum_geomReportProb m y
  have hsum := h1.add h2
  have hfn : (fun k : ℕ ↦ (k : ℝ) * (r ^ k * env.p m y) + r ^ k * env.p m y) =
      (fun k : ℕ ↦ ((k : ℝ) + 1) * (r ^ k * env.p m y)) := by
    funext k
    ring
  have hval : (r / (1 - r) ^ 2) * env.p m y + 1 = (env.p m y)⁻¹ := by
    have h1r : 1 - r = env.p m y := by simp [r]
    rw [h1r]
    field_simp [hpne]
    simp [r]
  rw [hfn, hval] at hsum
  exact hsum

/-- Exact expected reward earned before receiving the first report when repeatedly sending `m`
equals the efficiency ratio `(q(m, y) / p(m, y)) * Reward(m)`. -/
theorem SenderEnv.tsum_geomExpectedReward (m : Msg) (y : Rep) :
    ∑' k : ℕ, (((k : ℝ) + 1) * env.expectedReward m y) * ((1 - env.p m y) ^ k * env.p m y) =
      env.efficiency m y := by
  have hs := (env.hasSum_geomExpectedSends m y).mul_left (env.expectedReward m y)
  have hfn : (fun k : ℕ ↦ env.expectedReward m y *
      (((k : ℝ) + 1) * ((1 - env.p m y) ^ k * env.p m y))) =
      (fun k : ℕ ↦ (((k : ℝ) + 1) * env.expectedReward m y) *
        ((1 - env.p m y) ^ k * env.p m y)) := by
    funext k
    ring
  rw [hfn] at hs
  rw [hs.tsum_eq]
  simp only [SenderEnv.expectedReward, SenderEnv.efficiency]
  ring

end EnvAPI

/-! ### Adaptive within-epoch and multi-epoch stochastic decision trees -/

/-- A finite-depth adaptive within-epoch sender strategy: either `wait` (end the epoch) or
`send m onNoReport onReport`, branching on whether the receiver reports `m`. -/
inductive EpochStrat (Msg : Type u) : Type u where
  /-- Stop sending messages and wait for the next epoch. -/
  | wait
  /-- Send `m`, continuing with `onNoReport` if unreported and `onReport` if reported. -/
  | send (m : Msg) (onNoReport : EpochStrat Msg) (onReport : EpochStrat Msg)

/-- Send `m` repeatedly until receiving `rem` additional reports or reaching depth `H`. -/
def sendUntilTrunc {Msg : Type u} (m : Msg) : ℕ → ℕ → EpochStrat Msg
  | 0, _ => .wait
  | _ + 1, 0 => .wait
  | H + 1, rem + 1 => .send m (sendUntilTrunc m H (rem + 1)) (sendUntilTrunc m H rem)

/-- Exact expected within-epoch payoff (immediate expected rewards plus expected continuation
value `U`) when executing `s : EpochStrat Msg` at reputation `y` starting from `c` reports. -/
noncomputable def SenderEnv.epochValue {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (y : Rep) (U : ℕ → ℝ) : EpochStrat Msg → ℕ → ℝ
  | .wait, c => U c
  | .send m sNo sRep, c =>
      env.expectedReward m y +
        (1 - env.p m y) * env.epochValue y U sNo c +
        env.p m y * env.epochValue y U sRep (c + 1)

/-- Evaluation of `epochValue` on `EpochStrat.wait`. -/
@[simp]
theorem SenderEnv.epochValue_wait {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (y : Rep) (U : ℕ → ℝ) (c : ℕ) :
    env.epochValue y U .wait c = U c := by
  rfl

/-- Evaluation of `epochValue` on `EpochStrat.send`. -/
@[simp]
theorem SenderEnv.epochValue_send {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (y : Rep) (U : ℕ → ℝ)
    (m : Msg) (sNo sRep : EpochStrat Msg) (c : ℕ) :
    env.epochValue y U (.send m sNo sRep) c =
      env.expectedReward m y +
        (1 - env.p m y) * env.epochValue y U sNo c +
        env.p m y * env.epochValue y U sRep (c + 1) := by
  rfl

/-- Monotonicity of `epochValue` in the continuation payoff `U`. -/
theorem SenderEnv.epochValue_mono_cont {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (y : Rep) {U₁ U₂ : ℕ → ℝ} (hU : ∀ c, U₁ c ≤ U₂ c)
    (s : EpochStrat Msg) (c : ℕ) :
    env.epochValue y U₁ s c ≤ env.epochValue y U₂ s c := by
  induction s generalizing c with
  | wait => exact hU c
  | send m sNo sRep ihNo ihRep =>
    simp only [SenderEnv.epochValue_send]
    have h1 : 0 ≤ 1 - env.p m y := sub_nonneg.mpr (env.p_le_one m y)
    have h2 : 0 ≤ env.p m y := (env.p_pos m y).le
    have hNo := ihNo c
    have hRep := ihRep (c + 1)
    nlinarith

/-- Single-epoch supermartingale dominance: if `W` satisfies the Bellman inequalities
`U c ≤ W c` and `maxEfficiency y + W (c + 1) ≤ W c`, then EVERY adaptive within-epoch strategy
`s : EpochStrat Msg` achieves expected payoff at most `W c`. -/
theorem SenderEnv.epochValue_le_of_bellman {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (y : Rep) (U W : ℕ → ℝ)
    (hstop : ∀ c, U c ≤ W c)
    (hstep : ∀ c, env.maxEfficiency y + W (c + 1) ≤ W c)
    (s : EpochStrat Msg) (c : ℕ) :
    env.epochValue y U s c ≤ W c := by
  induction s generalizing c with
  | wait => exact hstop c
  | send m sNo sRep ihNo ihRep =>
    simp only [SenderEnv.epochValue_send]
    have hp0 : 0 < env.p m y := env.p_pos m y
    have hp1 : 0 ≤ 1 - env.p m y := sub_nonneg.mpr (env.p_le_one m y)
    have hrew := env.expectedReward_le_p_mul_maxEfficiency m y
    have hNo := ihNo c
    have hRep := ihRep (c + 1)
    have hst := hstep c
    nlinarith

/-- Helper contraction lemma: if `e (H + 1) ≤ (1 - p) * e H + p * d H` with `0 < p ≤ 1` and
`d H → 0`, then `e H → 0`. -/
private theorem tendsto_zero_of_contraction {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {e d : ℕ → ℝ} (he0 : ∀ H, 0 ≤ e H)
    (hrec : ∀ H, e (H + 1) ≤ (1 - p) * e H + p * d H)
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hd ⊢
  intro ε hε
  obtain ⟨H₀, hH₀⟩ := hd (ε / 2) (by linarith)
  have h1p0 : 0 ≤ 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hpow : Tendsto (fun t : ℕ ↦ (1 - p) ^ t * e H₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1p0 h1p1).mul_const (e H₀)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨T, hT⟩ := hpow (ε / 2) (by linarith)
  refine ⟨H₀ + T, fun H hH ↦ ?_⟩
  have hbound : ∀ t : ℕ, e (H₀ + t) ≤ (1 - p) ^ t * e H₀ + ε / 2 := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ t iht =>
      have hdt : d (H₀ + t) < ε / 2 := by
        have hdist := hH₀ (H₀ + t) (by omega)
        rw [Real.dist_eq, sub_zero] at hdist
        exact lt_of_le_of_lt (le_abs_self _) hdist
      have hstep := hrec (H₀ + t)
      have hidx : H₀ + (t + 1) = (H₀ + t) + 1 := by omega
      rw [hidx]
      calc e ((H₀ + t) + 1)
          ≤ (1 - p) * e (H₀ + t) + p * d (H₀ + t) := hstep
        _ ≤ (1 - p) * ((1 - p) ^ t * e H₀ + ε / 2) + p * (ε / 2) := by nlinarith
        _ = (1 - p) ^ (t + 1) * e H₀ + ε / 2 := by rw [pow_succ']; ring
  have hEq : H = H₀ + (H - H₀) := by omega
  have hle := hbound (H - H₀)
  rw [← hEq] at hle
  have hpowLt : (1 - p) ^ (H - H₀) * e H₀ < ε / 2 := by
    have hdist := hT (H - H₀) (by omega)
    rw [Real.dist_eq, sub_zero] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 H)]
  linarith

/-- Finite-depth truncations of "repeatedly send `m` until `rem` reports" converge to the exact
payoff `rem * efficiency(m, y) + U(c + rem)` as the depth bound `H → ∞`. -/
theorem SenderEnv.tendsto_epochValue_sendUntilTrunc {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (y : Rep) (U : ℕ → ℝ) (m : Msg) (rem c : ℕ) :
    Tendsto (fun H ↦ env.epochValue y U (sendUntilTrunc m H rem) c)
      atTop (𝓝 ((rem : ℝ) * env.efficiency m y + U (c + rem))) := by
  induction rem generalizing c with
  | zero =>
    have hconst : ∀ H, env.epochValue y U (sendUntilTrunc m H 0) c = U c := by
      intro H
      cases H <;> rfl
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_zero]
    exact tendsto_const_nhds.congr (fun H ↦ (hconst H).symm)
  | succ rem ih =>
    set L : ℝ := ((rem + 1 : ℕ) : ℝ) * env.efficiency m y + U (c + (rem + 1))
    set L' : ℝ := (rem : ℝ) * env.efficiency m y + U ((c + 1) + rem)
    have hidx : (c + 1) + rem = c + (rem + 1) := by omega
    have hLL' : env.expectedReward m y + (1 - env.p m y) * L + env.p m y * L' = L := by
      have hrew := env.expectedReward_eq_p_mul_efficiency m y
      have hL : L = env.efficiency m y + L' := by
        simp only [L, L', hidx]
        push_cast
        ring
      rw [hrew, hL]
      ring
    set e : ℕ → ℝ := fun H ↦ |env.epochValue y U (sendUntilTrunc m H (rem + 1)) c - L|
    set d : ℕ → ℝ := fun H ↦ |env.epochValue y U (sendUntilTrunc m H rem) (c + 1) - L'|
    have hd : Tendsto d atTop (𝓝 0) := by
      have hsub := (ih (c + 1)).sub (tendsto_const_nhds (x := L'))
      simpa [d, L', sub_self] using hsub.abs
    have hrec : ∀ H, e (H + 1) ≤ (1 - env.p m y) * e H + env.p m y * d H := by
      intro H
      simp only [e, d, sendUntilTrunc, SenderEnv.epochValue_send]
      have hdiff : env.expectedReward m y +
          (1 - env.p m y) * env.epochValue y U (sendUntilTrunc m H (rem + 1)) c +
          env.p m y * env.epochValue y U (sendUntilTrunc m H rem) (c + 1) - L =
          (1 - env.p m y) * (env.epochValue y U (sendUntilTrunc m H (rem + 1)) c - L) +
          env.p m y * (env.epochValue y U (sendUntilTrunc m H rem) (c + 1) - L') := by
        linarith [hLL']
      rw [hdiff]
      have h1 : 0 ≤ 1 - env.p m y := sub_nonneg.mpr (env.p_le_one m y)
      have h2 : 0 ≤ env.p m y := (env.p_pos m y).le
      calc |(1 - env.p m y) * (env.epochValue y U (sendUntilTrunc m H (rem + 1)) c - L) +
              env.p m y * (env.epochValue y U (sendUntilTrunc m H rem) (c + 1) - L')|
          ≤ |(1 - env.p m y) * (env.epochValue y U (sendUntilTrunc m H (rem + 1)) c - L)| +
              |env.p m y * (env.epochValue y U (sendUntilTrunc m H rem) (c + 1) - L')| :=
            abs_add_le _ _
        _ = (1 - env.p m y) * |env.epochValue y U (sendUntilTrunc m H (rem + 1)) c - L| +
              env.p m y * |env.epochValue y U (sendUntilTrunc m H rem) (c + 1) - L'| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
    have he : Tendsto e atTop (𝓝 0) :=
      tendsto_zero_of_contraction (env.p_pos m y) (env.p_le_one m y) (fun _ ↦ abs_nonneg _)
        hrec hd
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs, e, L] using he

/-- A multi-epoch adaptive sender strategy for `n` epochs: at each epoch (given current score `sc`),
it runs an arbitrary adaptive `EpochStrat Msg` and then continues with the remaining `n - 1`
epochs. -/
inductive GameStrat (Msg : Type u) : ℕ → Type u where
  /-- Game ended (`0` epochs remaining). -/
  | done : GameStrat Msg 0
  /-- Run adaptive within-epoch strategy `epoch sc`, then continue with `next`. -/
  | step {n : ℕ} (epoch : ℝ → EpochStrat Msg) (next : GameStrat Msg n) : GameStrat Msg (n + 1)

/-- Exact expected total payoff of an adaptive multi-epoch strategy `σ : GameStrat Msg n`
under score update `upd` and terminal continuation value `V₀`. -/
noncomputable def SenderEnv.gameValue {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) :
    {n : ℕ} → GameStrat Msg n → ℝ → ℝ
  | 0, .done, sc => V₀ sc
  | _ + 1, .step ep rest, sc =>
      env.epochValue (env.rep sc) (fun x ↦ env.gameValue upd V₀ rest (upd sc x)) (ep sc) 0

/-- A threshold sender strategy for `n` epochs: in each epoch (given current score `sc`), the
sender repeatedly sends `msg sc` until receiving `target sc` reports, then waits for the next
epoch (`main.tex:397`). -/
inductive ThresholdStrat (Msg : Type u) : ℕ → Type u where
  /-- Game ended (`0` epochs remaining). -/
  | done : ThresholdStrat Msg 0
  /-- Repeatedly send `msg sc` until receiving `target sc` reports, then continue with `next`. -/
  | step {n : ℕ} (msg : ℝ → Msg) (target : ℝ → ℕ) (next : ThresholdStrat Msg n) :
      ThresholdStrat Msg (n + 1)

/-- Exact expected total payoff of a threshold strategy `τ : ThresholdStrat Msg n` under `upd`
and terminal continuation value `V₀`, using the geometric expected reward per report
(`tsum_geomExpectedReward`). -/
noncomputable def SenderEnv.thresholdValue {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) :
    {n : ℕ} → ThresholdStrat Msg n → ℝ → ℝ
  | 0, .done, sc => V₀ sc
  | _ + 1, .step msg target rest, sc =>
      (target sc : ℝ) * env.efficiency (msg sc) (env.rep sc) +
        env.thresholdValue upd V₀ rest (upd sc (target sc))

/-- Finite-depth truncation of a threshold strategy to a finite adaptive `GameStrat`. -/
def ThresholdStrat.truncate {Msg : Type u} (H : ℕ) :
    {n : ℕ} → ThresholdStrat Msg n → GameStrat Msg n
  | 0, .done => .done
  | _ + 1, .step msg target rest =>
      .step (fun sc ↦ sendUntilTrunc (msg sc) H (target sc)) (rest.truncate H)

/-- A threshold strategy is in *greedy-ratio `≤ k` form* on `(-∞, M]` when in every epoch and at
every score `sc ≤ M`, it sends a message maximizing `(q(m, y) / p(m, y)) * Reward(m)` until
receiving a number of reports at most `k`, then waits for the next epoch (`main.tex:396-399`). -/
def ThresholdStrat.IsGreedyBounded {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (M : ℝ) (k : ℕ) :
    {n : ℕ} → ThresholdStrat Msg n → Prop
  | 0, .done => True
  | _ + 1, .step msg target rest =>
      (∀ sc ≤ M, (∀ m, env.efficiency m (env.rep sc) ≤ env.efficiency (msg sc) (env.rep sc)) ∧
        target sc ≤ k) ∧ rest.IsGreedyBounded env M k

/-- Evaluation of `gameValue` on `GameStrat.done`. -/
@[simp]
theorem SenderEnv.gameValue_done {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) (sc : ℝ) :
    env.gameValue upd V₀ .done sc = V₀ sc := by
  rfl

/-- Evaluation of `gameValue` on `GameStrat.step`. -/
@[simp]
theorem SenderEnv.gameValue_step {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) {n : ℕ}
    (ep : ℝ → EpochStrat Msg) (rest : GameStrat Msg n) (sc : ℝ) :
    env.gameValue upd V₀ (.step ep rest) sc =
      env.epochValue (env.rep sc) (fun x ↦ env.gameValue upd V₀ rest (upd sc x)) (ep sc) 0 := by
  rfl

/-- Evaluation of `thresholdValue` on `ThresholdStrat.done`. -/
@[simp]
theorem SenderEnv.thresholdValue_done {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) (sc : ℝ) :
    env.thresholdValue upd V₀ .done sc = V₀ sc := by
  rfl

/-- Evaluation of `thresholdValue` on `ThresholdStrat.step`. -/
@[simp]
theorem SenderEnv.thresholdValue_step {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) {n : ℕ}
    (msg : ℝ → Msg) (target : ℝ → ℕ) (rest : ThresholdStrat Msg n) (sc : ℝ) :
    env.thresholdValue upd V₀ (.step msg target rest) sc =
      (target sc : ℝ) * env.efficiency (msg sc) (env.rep sc) +
        env.thresholdValue upd V₀ rest (upd sc (target sc)) := by
  rfl

/-- Perturbing the continuation payoff by at most `δ` on report counts `≤ c + rem` changes the
expected payoff of `sendUntilTrunc m H rem` by at most `δ`. -/
private theorem SenderEnv.epochValue_sendUntilTrunc_sub_abs_le
    {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (y : Rep) {U₁ U₂ : ℕ → ℝ} {δ : ℝ}
    (m : Msg) (H rem c : ℕ) (hU : ∀ x ≤ c + rem, |U₁ x - U₂ x| ≤ δ) :
    |env.epochValue y U₁ (sendUntilTrunc m H rem) c -
      env.epochValue y U₂ (sendUntilTrunc m H rem) c| ≤ δ := by
  induction H generalizing rem c with
  | zero =>
    exact hU c (by omega)
  | succ H ih =>
    cases rem with
    | zero =>
      exact hU c (by omega)
    | succ rem =>
      simp only [sendUntilTrunc, SenderEnv.epochValue_send]
      have hdiff : env.expectedReward m y +
          (1 - env.p m y) * env.epochValue y U₁ (sendUntilTrunc m H (rem + 1)) c +
          env.p m y * env.epochValue y U₁ (sendUntilTrunc m H rem) (c + 1) -
          (env.expectedReward m y +
            (1 - env.p m y) * env.epochValue y U₂ (sendUntilTrunc m H (rem + 1)) c +
            env.p m y * env.epochValue y U₂ (sendUntilTrunc m H rem) (c + 1)) =
          (1 - env.p m y) * (env.epochValue y U₁ (sendUntilTrunc m H (rem + 1)) c -
            env.epochValue y U₂ (sendUntilTrunc m H (rem + 1)) c) +
          env.p m y * (env.epochValue y U₁ (sendUntilTrunc m H rem) (c + 1) -
            env.epochValue y U₂ (sendUntilTrunc m H rem) (c + 1)) := by ring
      rw [hdiff]
      have h1 : 0 ≤ 1 - env.p m y := sub_nonneg.mpr (env.p_le_one m y)
      have h2 : 0 ≤ env.p m y := (env.p_pos m y).le
      have hNo := ih (rem + 1) c hU
      have hRep := ih rem (c + 1) (fun x hx ↦ hU x (by omega))
      calc |(1 - env.p m y) * (env.epochValue y U₁ (sendUntilTrunc m H (rem + 1)) c -
              env.epochValue y U₂ (sendUntilTrunc m H (rem + 1)) c) +
            env.p m y * (env.epochValue y U₁ (sendUntilTrunc m H rem) (c + 1) -
              env.epochValue y U₂ (sendUntilTrunc m H rem) (c + 1))|
          ≤ |(1 - env.p m y) * (env.epochValue y U₁ (sendUntilTrunc m H (rem + 1)) c -
              env.epochValue y U₂ (sendUntilTrunc m H (rem + 1)) c)| +
            |env.p m y * (env.epochValue y U₁ (sendUntilTrunc m H rem) (c + 1) -
              env.epochValue y U₂ (sendUntilTrunc m H rem) (c + 1))| := abs_add_le _ _
        _ = (1 - env.p m y) * |env.epochValue y U₁ (sendUntilTrunc m H (rem + 1)) c -
              env.epochValue y U₂ (sendUntilTrunc m H (rem + 1)) c| +
            env.p m y * |env.epochValue y U₁ (sendUntilTrunc m H rem) (c + 1) -
              env.epochValue y U₂ (sendUntilTrunc m H rem) (c + 1)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
        _ ≤ (1 - env.p m y) * δ + env.p m y * δ := by nlinarith
        _ = δ := by ring

/-- Multi-epoch truncation convergence: the finite-depth adaptive truncations `τ.truncate H` of
any threshold strategy `τ : ThresholdStrat Msg n` have exact expected payoffs converging to
`env.thresholdValue upd V₀ τ sc` as `H → ∞`. -/
theorem SenderEnv.tendsto_gameValue_truncate {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ)
    {n : ℕ} (τ : ThresholdStrat Msg n) (sc : ℝ) :
    Tendsto (fun H ↦ env.gameValue upd V₀ (τ.truncate H) sc)
      atTop (𝓝 (env.thresholdValue upd V₀ τ sc)) := by
  induction τ generalizing sc with
  | done =>
    exact tendsto_const_nhds
  | step msg target rest ih =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hfin : ∀ᶠ H in atTop, ∀ x ∈ Finset.range (target sc + 1),
        |env.gameValue upd V₀ (rest.truncate H) (upd sc x) -
          env.thresholdValue upd V₀ rest (upd sc x)| < ε / 2 := by
      rw [Filter.eventually_all_finset]
      intro x _
      have hx := Metric.tendsto_atTop.mp (ih (upd sc x)) (ε / 2) (by linarith)
      exact Filter.eventually_atTop.mpr (by
        obtain ⟨N, hN⟩ := hx
        exact ⟨N, fun H hH ↦ by simpa [Real.dist_eq] using hN H hH⟩)
    obtain ⟨H₁, hH₁⟩ := Filter.eventually_atTop.mp hfin
    have hlim := Metric.tendsto_atTop.mp
      (env.tendsto_epochValue_sendUntilTrunc (env.rep sc)
        (fun x ↦ env.thresholdValue upd V₀ rest (upd sc x)) (msg sc) (target sc) 0)
      (ε / 2) (by linarith)
    obtain ⟨H₂, hH₂⟩ := hlim
    refine ⟨max H₁ H₂, fun H hH ↦ ?_⟩
    rw [Real.dist_eq]
    simp only [ThresholdStrat.truncate, SenderEnv.gameValue_step, SenderEnv.thresholdValue_step]
    have hpert := env.epochValue_sendUntilTrunc_sub_abs_le (env.rep sc)
      (msg sc) H (target sc) 0 (fun x hx ↦
        (hH₁ H (le_trans (le_max_left _ _) hH) x
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega)))).le)
    have hbase := hH₂ H (le_trans (le_max_right _ _) hH)
    rw [Real.dist_eq, zero_add] at hbase
    have htri := abs_sub_le
      (env.epochValue (env.rep sc) (fun x ↦ env.gameValue upd V₀ (rest.truncate H) (upd sc x))
        (sendUntilTrunc (msg sc) H (target sc)) 0)
      (env.epochValue (env.rep sc) (fun x ↦ env.thresholdValue upd V₀ rest (upd sc x))
        (sendUntilTrunc (msg sc) H (target sc)) 0)
      ((target sc : ℝ) * env.efficiency (msg sc) (env.rep sc) +
        env.thresholdValue upd V₀ rest (upd sc (target sc)))
    linarith

/-! ### Theorem 1A: Multi-epoch optimality with continuation value (general admissible `upd`) -/

/-- Exact `n`-epoch Bellman value function over report thresholds `0 ≤ x ≤ k`. -/
noncomputable def SenderEnv.bellmanVal {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) (k : ℕ) : ℕ → ℝ → ℝ
  | 0, sc => V₀ sc
  | n + 1, sc =>
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun x ↦ (x : ℝ) * env.scoreEfficiency sc + env.bellmanVal upd V₀ k n (upd sc x))

/-- Base equation for `bellmanVal`. -/
@[simp]
theorem SenderEnv.bellmanVal_zero {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) (k : ℕ) (sc : ℝ) :
    env.bellmanVal upd V₀ k 0 sc = V₀ sc := by
  rfl

/-- Recursive equation for `bellmanVal`. -/
theorem SenderEnv.bellmanVal_succ {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) (k n : ℕ) (sc : ℝ) :
    env.bellmanVal upd V₀ k (n + 1) sc =
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
        (fun x ↦ (x : ℝ) * env.scoreEfficiency sc + env.bellmanVal upd V₀ k n (upd sc x)) := by
  rfl

section ContinuationOptimality

variable {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
variable (env : SenderEnv Msg Rep) {upd : ℝ → ℕ → ℝ} {V₀ : ℝ → ℝ} {M : ℝ} {k : ℕ}

/-- Excess-report decomposition for an admissible score update when `k ≤ x`. -/
private theorem above_tolerance_sub_eq {upd : ℝ → ℕ → ℝ} {M sc : ℝ} {k x : ℕ}
    (hupd : IsAdmissibleScoreUpdate upd M k) (hsc : sc ≤ M) (hge : k ≤ x) :
    (x : ℝ) = (k : ℝ) + ((x - k : ℕ) : ℝ) ∧ upd sc x = sc - ((x - k : ℕ) : ℝ) := by
  have hx_eq : (x : ℝ) = (k : ℝ) + ((x - k : ℕ) : ℝ) := by
    have : x = k + (x - k) := by omega
    exact_mod_cast this
  refine ⟨hx_eq, ?_⟩
  rw [hupd.above_tolerance hsc hge, hx_eq]
  ring

/-- Single-step full-`ℕ` Bellman dominance from the slope invariant at horizon `n`. -/
private theorem bellmanVal_step_full_le
    (hupd : IsAdmissibleScoreUpdate upd M k)
    (n : ℕ) (hslope : ∀ ⦃sc⦄, sc ≤ M → ∀ d : ℕ,
      (d : ℝ) * env.scoreEfficiency sc ≤
        env.bellmanVal upd V₀ k n sc - env.bellmanVal upd V₀ k n (sc - d))
    {sc : ℝ} (hsc : sc ≤ M) (x : ℕ) :
    (x : ℝ) * env.scoreEfficiency sc + env.bellmanVal upd V₀ k n (upd sc x) ≤
      env.bellmanVal upd V₀ k (n + 1) sc := by
  rw [SenderEnv.bellmanVal_succ]
  by_cases hxk : x ≤ k
  · exact Finset.le_sup'
      (f := fun (r : ℕ) ↦ (r : ℝ) * env.scoreEfficiency sc +
        env.bellmanVal upd V₀ k n (upd sc r))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hxk))
  · obtain ⟨hx_eq, hupd_eq⟩ := above_tolerance_sub_eq hupd hsc (Nat.le_of_not_ge hxk)
    have hsl := hslope hsc (x - k)
    have hk_le : (k : ℝ) * env.scoreEfficiency sc + env.bellmanVal upd V₀ k n (upd sc k) ≤
        (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
          (fun (r : ℕ) ↦ (r : ℝ) * env.scoreEfficiency sc +
            env.bellmanVal upd V₀ k n (upd sc r)) :=
      Finset.le_sup'
        (f := fun (r : ℕ) ↦ (r : ℝ) * env.scoreEfficiency sc +
          env.bellmanVal upd V₀ k n (upd sc r))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    rw [hupd.fixed_at_tolerance hsc] at hk_le
    rw [hupd_eq, hx_eq]
    linarith

/-- Joint Bellman inductive invariant: for any admissible score update `upd` and monotone terminal
value `V₀` satisfying the marginal score-value slope condition, `bellmanVal` preserves
monotonicity on `(-∞, M]`, preserves the marginal slope bound, and satisfies the full-`ℕ`
Bellman optimality inequality for ALL `x : ℕ` (not just `x ≤ k`). -/
theorem SenderEnv.bellmanVal_invariants
    (hupd : IsAdmissibleScoreUpdate upd M k)
    (hV₀_mono : ∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → s₂ ≤ M → V₀ s₁ ≤ V₀ s₂)
    (hV₀_slope : ∀ ⦃sc⦄, sc ≤ M → ∀ d : ℕ, (d : ℝ) * env.scoreEfficiency sc ≤ V₀ sc - V₀ (sc - d))
    (n : ℕ) :
    (∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → s₂ ≤ M →
      env.bellmanVal upd V₀ k n s₁ ≤ env.bellmanVal upd V₀ k n s₂) ∧
    (∀ ⦃sc⦄, sc ≤ M → ∀ d : ℕ,
      (d : ℝ) * env.scoreEfficiency sc ≤
        env.bellmanVal upd V₀ k n sc - env.bellmanVal upd V₀ k n (sc - d)) := by
  induction n with
  | zero =>
    exact ⟨hV₀_mono, hV₀_slope⟩
  | succ n ih =>
    obtain ⟨ih_mono, ih_slope⟩ := ih
    have hfull := fun ⦃sc⦄ (hsc : sc ≤ M) (x : ℕ) ↦
      bellmanVal_step_full_le env hupd n ih_slope hsc x
    refine ⟨?_, ?_⟩
    · intro s₁ s₂ h12 h2M
      rw [SenderEnv.bellmanVal_succ, SenderEnv.bellmanVal_succ]
      refine Finset.sup'_le _ _ fun x hx ↦ ?_
      have hg : env.scoreEfficiency s₁ ≤ env.scoreEfficiency s₂ := env.scoreEfficiency_mono h12
      have hu : upd s₁ x ≤ upd s₂ x := hupd.mono_score h12 h2M x
      have hv : env.bellmanVal upd V₀ k n (upd s₁ x) ≤ env.bellmanVal upd V₀ k n (upd s₂ x) :=
        ih_mono hu (hupd.upper_bound h2M x)
      have hterm : (x : ℝ) * env.scoreEfficiency s₁ + env.bellmanVal upd V₀ k n (upd s₁ x) ≤
          (x : ℝ) * env.scoreEfficiency s₂ + env.bellmanVal upd V₀ k n (upd s₂ x) := by
        have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
        nlinarith
      exact le_trans hterm (Finset.le_sup'
        (f := fun (r : ℕ) ↦ (r : ℝ) * env.scoreEfficiency s₂ +
          env.bellmanVal upd V₀ k n (upd s₂ r)) hx)
    · intro sc hsc d
      have hsub_le : env.bellmanVal upd V₀ k (n + 1) (sc - d) + (d : ℝ) * env.scoreEfficiency sc ≤
          env.bellmanVal upd V₀ k (n + 1) sc := by
        rw [SenderEnv.bellmanVal_succ (sc := sc - d)]
        have hstep : ∀ x ∈ Finset.range (k + 1),
            (x : ℝ) * env.scoreEfficiency (sc - d) +
              env.bellmanVal upd V₀ k n (upd (sc - d) x) +
              (d : ℝ) * env.scoreEfficiency sc ≤
              env.bellmanVal upd V₀ k (n + 1) sc := by
          intro x _
          have hg : env.scoreEfficiency (sc - d) ≤ env.scoreEfficiency sc :=
            env.scoreEfficiency_mono (by linarith [Nat.cast_nonneg (α := ℝ) d])
          have hsh : upd (sc - d) x ≤ upd sc (x + d) := hupd.shift_le hsc x d
          have hv : env.bellmanVal upd V₀ k n (upd (sc - d) x) ≤
              env.bellmanVal upd V₀ k n (upd sc (x + d)) :=
            ih_mono hsh (hupd.upper_bound hsc (x + d))
          have hfx := hfull hsc (x + d)
          have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
          have hcast : ((x + d : ℕ) : ℝ) = (x : ℝ) + (d : ℝ) := by push_cast; rfl
          rw [hcast] at hfx
          nlinarith
        have hsup : (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
            (fun x ↦ (x : ℝ) * env.scoreEfficiency (sc - d) +
              env.bellmanVal upd V₀ k n (upd (sc - d) x)) ≤
            env.bellmanVal upd V₀ k (n + 1) sc - (d : ℝ) * env.scoreEfficiency sc :=
          Finset.sup'_le _ _ fun x hx ↦ by linarith [hstep x hx]
        linarith
      linarith

/-- Full-`ℕ` Bellman inequality: for any admissible score update `upd`, no report count `x : ℕ`
(even `x > k`) improves upon `bellmanVal (n + 1) sc`. -/
theorem SenderEnv.bellmanVal_full_le
    (hupd : IsAdmissibleScoreUpdate upd M k)
    (hV₀_mono : ∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → s₂ ≤ M → V₀ s₁ ≤ V₀ s₂)
    (hV₀_slope : ∀ ⦃sc⦄, sc ≤ M → ∀ d : ℕ, (d : ℝ) * env.scoreEfficiency sc ≤ V₀ sc - V₀ (sc - d))
    (n : ℕ) {sc : ℝ} (hsc : sc ≤ M) (x : ℕ) :
    (x : ℝ) * env.scoreEfficiency sc + env.bellmanVal upd V₀ k n (upd sc x) ≤
      env.bellmanVal upd V₀ k (n + 1) sc :=
  bellmanVal_step_full_le env hupd n
    (env.bellmanVal_invariants hupd hV₀_mono hV₀_slope n).2 hsc x

/-- Every adaptive multi-epoch strategy `σ : GameStrat Msg n` achieves expected total payoff at
most `bellmanVal n sc`. -/
theorem SenderEnv.gameValue_le_bellmanVal
    (hupd : IsAdmissibleScoreUpdate upd M k)
    (hV₀_mono : ∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → s₂ ≤ M → V₀ s₁ ≤ V₀ s₂)
    (hV₀_slope : ∀ ⦃sc⦄, sc ≤ M → ∀ d : ℕ, (d : ℝ) * env.scoreEfficiency sc ≤ V₀ sc - V₀ (sc - d))
    {n : ℕ} (σ : GameStrat Msg n) {sc : ℝ} (hsc : sc ≤ M) :
    env.gameValue upd V₀ σ sc ≤ env.bellmanVal upd V₀ k n sc := by
  induction σ generalizing sc with
  | done =>
    exact le_rfl
  | @step m ep rest ih =>
    simp only [SenderEnv.gameValue_step]
    have hmono : env.epochValue (env.rep sc) (fun x ↦ env.gameValue upd V₀ rest (upd sc x))
          (ep sc) 0 ≤
        env.epochValue (env.rep sc) (fun x ↦ env.bellmanVal upd V₀ k m (upd sc x)) (ep sc) 0 :=
      env.epochValue_mono_cont (env.rep sc) (fun x ↦ ih (hupd.upper_bound hsc x)) (ep sc) 0
    set W : ℕ → ℝ := fun c ↦ env.bellmanVal upd V₀ k (m + 1) sc - (c : ℝ) * env.scoreEfficiency sc
    have hdom : env.epochValue (env.rep sc) (fun x ↦ env.bellmanVal upd V₀ k m (upd sc x))
          (ep sc) 0 ≤ W 0 := by
      refine env.epochValue_le_of_bellman (env.rep sc)
        (fun x ↦ env.bellmanVal upd V₀ k m (upd sc x)) W ?_ ?_ (ep sc) 0
      · intro c
        have hfull := env.bellmanVal_full_le hupd hV₀_mono hV₀_slope m hsc c
        simp only [W]
        linarith
      · intro c
        simp only [W, SenderEnv.scoreEfficiency]
        push_cast
        linarith
    have hW0 : W 0 = env.bellmanVal upd V₀ k (m + 1) sc := by simp [W]
    rw [hW0] at hdom
    exact le_trans hmono hdom

/-- Every threshold strategy `τ : ThresholdStrat Msg n` (even allowing `target > k` or
suboptimal messages) achieves expected total payoff at most `bellmanVal n sc`. -/
theorem SenderEnv.thresholdValue_le_bellmanVal
    (hupd : IsAdmissibleScoreUpdate upd M k)
    (hV₀_mono : ∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → s₂ ≤ M → V₀ s₁ ≤ V₀ s₂)
    (hV₀_slope : ∀ ⦃sc⦄, sc ≤ M → ∀ d : ℕ, (d : ℝ) * env.scoreEfficiency sc ≤ V₀ sc - V₀ (sc - d))
    {n : ℕ} (τ : ThresholdStrat Msg n) {sc : ℝ} (hsc : sc ≤ M) :
    env.thresholdValue upd V₀ τ sc ≤ env.bellmanVal upd V₀ k n sc := by
  induction τ generalizing sc with
  | done =>
    exact le_rfl
  | @step m msg target rest ih =>
    simp only [SenderEnv.thresholdValue_step]
    have heff : env.efficiency (msg sc) (env.rep sc) ≤ env.scoreEfficiency sc :=
      env.efficiency_le_maxEfficiency (msg sc) (env.rep sc)
    have hrest := ih (hupd.upper_bound hsc (target sc))
    have hfull := env.bellmanVal_full_le hupd hV₀_mono hV₀_slope m hsc (target sc)
    have ht0 : (0 : ℝ) ≤ (target sc : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Construct an explicit greedy-ratio `≤ k` threshold strategy attaining `bellmanVal`. -/
noncomputable def SenderEnv.optThresholdStrat (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ) (k : ℕ) :
    (n : ℕ) → ThresholdStrat Msg n
  | 0 => .done
  | n + 1 =>
      .step
        (fun sc ↦ env.bestMsg (env.rep sc))
        (fun sc ↦
          (Finset.exists_mem_eq_sup' (s := Finset.range (k + 1)) Finset.nonempty_range_add_one
            (fun x ↦ (x : ℝ) * env.scoreEfficiency sc +
              env.bellmanVal upd V₀ k n (upd sc x))).choose)
        (optThresholdStrat upd V₀ k n)

/-- `optThresholdStrat` is in greedy-ratio `≤ k` form in every epoch. -/
theorem SenderEnv.optThresholdStrat_isGreedyBounded (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ)
    (M : ℝ) (k n : ℕ) :
    (env.optThresholdStrat upd V₀ k n).IsGreedyBounded env M k := by
  induction n with
  | zero =>
    simp only [SenderEnv.optThresholdStrat, ThresholdStrat.IsGreedyBounded]
  | succ n ih =>
    simp only [SenderEnv.optThresholdStrat, ThresholdStrat.IsGreedyBounded]
    refine ⟨fun sc _ ↦ ⟨?_, ?_⟩, ih⟩
    · intro m
      exact env.efficiency_le_maxEfficiency m (env.rep sc)
    · have hmem := (Finset.exists_mem_eq_sup' (s := Finset.range (k + 1))
        Finset.nonempty_range_add_one
        (fun x ↦ (x : ℝ) * env.scoreEfficiency sc +
          env.bellmanVal upd V₀ k n (upd sc x))).choose_spec.1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)

/-- `optThresholdStrat` attains the exact Bellman value `bellmanVal n sc`. -/
theorem SenderEnv.thresholdValue_optThresholdStrat (upd : ℝ → ℕ → ℝ) (V₀ : ℝ → ℝ)
    (k n : ℕ) (sc : ℝ) :
    env.thresholdValue upd V₀ (env.optThresholdStrat upd V₀ k n) sc =
      env.bellmanVal upd V₀ k n sc := by
  induction n generalizing sc with
  | zero =>
    simp only [SenderEnv.optThresholdStrat, SenderEnv.thresholdValue_done,
      SenderEnv.bellmanVal_zero]
  | succ n ih =>
    simp only [SenderEnv.optThresholdStrat, SenderEnv.thresholdValue_step]
    rw [ih]
    have hspec := (Finset.exists_mem_eq_sup' (s := Finset.range (k + 1))
      Finset.nonempty_range_add_one
      (fun x ↦ (x : ℝ) * env.scoreEfficiency sc +
        env.bellmanVal upd V₀ k n (upd sc x))).choose_spec.2
    rw [SenderEnv.bellmanVal_succ]
    exact hspec.symm

/-- **Theorem 1 (general admissible score update, `main.tex:394-399`)**: for ANY score update
function `upd` satisfying `IsAdmissibleScoreUpdate upd M k` and any monotone terminal value `V₀`
satisfying the marginal slope bound `d * scoreEfficiency sc ≤ V₀ sc - V₀ (sc - d)`, there exists
an optimal `n`-epoch strategy in greedy-ratio `≤ k` form: in every epoch it sends messages
maximizing `(q(m, y) / p(m, y)) * Reward(m)` until receiving a target `≤ k` reports, achieving
at least the expected total payoff of every adaptive `GameStrat` and every `ThresholdStrat`. -/
theorem exists_optimal_threshold_strategy_of_admissible
    (hupd : IsAdmissibleScoreUpdate upd M k)
    (hV₀_mono : ∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → s₂ ≤ M → V₀ s₁ ≤ V₀ s₂)
    (hV₀_slope : ∀ ⦃sc⦄, sc ≤ M → ∀ d : ℕ, (d : ℝ) * env.scoreEfficiency sc ≤ V₀ sc - V₀ (sc - d))
    (n : ℕ) :
    ∃ τ : ThresholdStrat Msg n,
      τ.IsGreedyBounded env M k ∧
      (∀ sc ≤ M, ∀ σ : GameStrat Msg n,
        env.gameValue upd V₀ σ sc ≤ env.thresholdValue upd V₀ τ sc) ∧
      (∀ sc ≤ M, ∀ τ' : ThresholdStrat Msg n,
        env.thresholdValue upd V₀ τ' sc ≤ env.thresholdValue upd V₀ τ sc) := by
  refine ⟨env.optThresholdStrat upd V₀ k n,
    env.optThresholdStrat_isGreedyBounded upd V₀ M k n, ?_, ?_⟩
  · intro sc hsc σ
    rw [env.thresholdValue_optThresholdStrat]
    exact env.gameValue_le_bellmanVal hupd hV₀_mono hV₀_slope σ hsc
  · intro sc hsc τ'
    rw [env.thresholdValue_optThresholdStrat]
    exact env.thresholdValue_le_bellmanVal hupd hV₀_mono hV₀_slope τ' hsc

/-- **Theorem 1 for Sandi (`th:optimality_informal`, `main.tex:396-399`) with canonical
continuation value `V₀ sc = sc * scoreEfficiency M`**: for every valid parameter tuple
`p : SandiScoreParams`, every sender environment `env`, and every horizon `n`, there exists an
optimal `n`-epoch strategy sending efficiency-maximizing messages until receiving at most
`p.tolerance` reports per epoch. -/
theorem sandi_optimality_with_continuation (p : SandiScoreParams) (n : ℕ) :
    let upd : ℝ → ℕ → ℝ := fun sc x ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance sc x
    let V₀ : ℝ → ℝ := fun sc ↦ sc * env.scoreEfficiency p.upperBound
    ∃ τ : ThresholdStrat Msg n,
      τ.IsGreedyBounded env p.upperBound p.tolerance ∧
      (∀ sc ≤ p.upperBound, ∀ σ : GameStrat Msg n,
        env.gameValue upd V₀ σ sc ≤ env.thresholdValue upd V₀ τ sc) ∧
      (∀ sc ≤ p.upperBound, ∀ τ' : ThresholdStrat Msg n,
        env.thresholdValue upd V₀ τ' sc ≤ env.thresholdValue upd V₀ τ sc) := by
  dsimp only
  refine exists_optimal_threshold_strategy_of_admissible env (sandiUpd_isAdmissible p) ?_ ?_ n
  · intro s₁ s₂ h12 _
    exact mul_le_mul_of_nonneg_right h12 (env.scoreEfficiency_nonneg p.upperBound)
  · intro sc hsc d
    have hg : env.scoreEfficiency sc ≤ env.scoreEfficiency p.upperBound :=
      env.scoreEfficiency_mono hsc
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith

end ContinuationOptimality

/-! ### Theorem 1B: Budgeted finite-horizon optimality with zero terminal value (`V₀ = 0`) -/

/-- Exact Bellman value for an `n`-epoch game with zero terminal value (`V₀ = 0`) and a total
report budget `B : ℕ` across all remaining epochs. -/
noncomputable def SenderEnv.budgetBellmanVal {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, sc, B =>
      (Finset.range (B + 1)).sup' Finset.nonempty_range_add_one
        (fun x ↦ (x : ℝ) * env.scoreEfficiency sc +
          env.budgetBellmanVal upd n (upd sc x) (B - x))

/-- Zero remaining epochs yield zero budgeted value. -/
@[simp]
theorem SenderEnv.budgetBellmanVal_zero {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (sc : ℝ) (B : ℕ) :
    env.budgetBellmanVal upd 0 sc B = 0 := by
  rfl

/-- Step equation for `budgetBellmanVal`. -/
theorem SenderEnv.budgetBellmanVal_succ {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (n : ℕ) (sc : ℝ) (B : ℕ) :
    env.budgetBellmanVal upd (n + 1) sc B =
      (Finset.range (B + 1)).sup' Finset.nonempty_range_add_one
        (fun x ↦ (x : ℝ) * env.scoreEfficiency sc +
          env.budgetBellmanVal upd n (upd sc x) (B - x)) := by
  rfl

/-- In the last epoch (`n = 1`), the entire remaining report budget `B` is worth
`B * scoreEfficiency sc`. -/
theorem SenderEnv.budgetBellmanVal_one {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (sc : ℝ) (B : ℕ) :
    env.budgetBellmanVal upd 1 sc B = (B : ℝ) * env.scoreEfficiency sc := by
  rw [SenderEnv.budgetBellmanVal_succ]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x hx ↦ ?_
    simp only [SenderEnv.budgetBellmanVal_zero, add_zero]
    have hxB : (x : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    exact mul_le_mul_of_nonneg_right hxB (env.scoreEfficiency_nonneg sc)
  · have hmem : B ∈ Finset.range (B + 1) := Finset.mem_range.mpr (Nat.lt_succ_self B)
    simpa only [SenderEnv.budgetBellmanVal_zero, add_zero] using
      Finset.le_sup' (f := fun (x : ℕ) ↦ (x : ℝ) * env.scoreEfficiency sc +
        env.budgetBellmanVal upd 0 (upd sc x) (B - x)) hmem

/-- Monotonicity and budget-shift dominance for `budgetBellmanVal` (`n ≥ 1`): shifting `d` units
of report budget and score together never decreases the budgeted Bellman value. -/
theorem SenderEnv.budgetBellmanVal_invariants {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) {upd : ℝ → ℕ → ℝ} {M : ℝ} {k : ℕ}
    (hupd : IsAdmissibleScoreUpdate upd M k) (n : ℕ) :
    (∀ ⦃s₁ s₂⦄, s₁ ≤ s₂ → s₂ ≤ M → ∀ B,
      env.budgetBellmanVal upd (n + 1) s₁ B ≤ env.budgetBellmanVal upd (n + 1) s₂ B) ∧
    (∀ ⦃sc⦄, sc ≤ M → ∀ b d : ℕ,
      (d : ℝ) * env.scoreEfficiency sc + env.budgetBellmanVal upd (n + 1) (sc - d) b ≤
        env.budgetBellmanVal upd (n + 1) sc (b + d)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro s₁ s₂ h12 _ B
      rw [env.budgetBellmanVal_one, env.budgetBellmanVal_one]
      exact mul_le_mul_of_nonneg_left (env.scoreEfficiency_mono h12) (Nat.cast_nonneg B)
    · intro sc _ b d
      rw [env.budgetBellmanVal_one, env.budgetBellmanVal_one]
      have hg : env.scoreEfficiency (sc - d) ≤ env.scoreEfficiency sc :=
        env.scoreEfficiency_mono (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      push_cast
      nlinarith
  | succ n ih =>
    obtain ⟨ih_mono, ih_shift⟩ := ih
    refine ⟨?_, ?_⟩
    · intro s₁ s₂ h12 h2M B
      rw [SenderEnv.budgetBellmanVal_succ, SenderEnv.budgetBellmanVal_succ]
      refine Finset.sup'_le _ _ fun x hx ↦ ?_
      have hg : env.scoreEfficiency s₁ ≤ env.scoreEfficiency s₂ := env.scoreEfficiency_mono h12
      have hu : upd s₁ x ≤ upd s₂ x := hupd.mono_score h12 h2M x
      have hv := ih_mono hu (hupd.upper_bound h2M x) (B - x)
      have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      have hterm : (x : ℝ) * env.scoreEfficiency s₁ +
            env.budgetBellmanVal upd (n + 1) (upd s₁ x) (B - x) ≤
          (x : ℝ) * env.scoreEfficiency s₂ +
            env.budgetBellmanVal upd (n + 1) (upd s₂ x) (B - x) := by nlinarith
      exact le_trans hterm (Finset.le_sup'
        (f := fun (r : ℕ) ↦ (r : ℝ) * env.scoreEfficiency s₂ +
          env.budgetBellmanVal upd (n + 1) (upd s₂ r) (B - r)) hx)
    · intro sc hsc b d
      rw [SenderEnv.budgetBellmanVal_succ (sc := sc - d)]
      have hsup : (Finset.range (b + 1)).sup' Finset.nonempty_range_add_one
          (fun x ↦ (x : ℝ) * env.scoreEfficiency (sc - d) +
            env.budgetBellmanVal upd (n + 1) (upd (sc - d) x) (b - x)) ≤
          env.budgetBellmanVal upd (n + 2) sc (b + d) - (d : ℝ) * env.scoreEfficiency sc := by
        refine Finset.sup'_le _ _ fun x hx ↦ ?_
        have hxb : x ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have hxd_mem : x + d ∈ Finset.range (b + d + 1) := Finset.mem_range.mpr (by omega)
        have hle_sup := Finset.le_sup'
          (f := fun (r : ℕ) ↦ (r : ℝ) * env.scoreEfficiency sc +
            env.budgetBellmanVal upd (n + 1) (upd sc r) (b + d - r)) hxd_mem
        rw [← SenderEnv.budgetBellmanVal_succ] at hle_sup
        have hsub : b + d - (x + d) = b - x := by omega
        rw [hsub] at hle_sup
        have hg : env.scoreEfficiency (sc - d) ≤ env.scoreEfficiency sc :=
          env.scoreEfficiency_mono (by linarith [Nat.cast_nonneg (α := ℝ) d])
        have hsh : upd (sc - d) x ≤ upd sc (x + d) := hupd.shift_le hsc x d
        have hv := ih_mono hsh (hupd.upper_bound hsc (x + d)) (b - x)
        have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
        have hcast : ((x + d : ℕ) : ℝ) = (x : ℝ) + (d : ℝ) := by push_cast; rfl
        rw [hcast] at hle_sup
        nlinarith
      linarith

/-- **Theorem 1B (budgeted finite-horizon optimality with `V₀ = 0`, `main.tex:212, 396-399`)**:
in every non-final epoch (`n + 2` epochs remaining) under any admissible score update `upd`, the
optimal report threshold `x*` satisfies `x* ≤ min k B` (in particular `x* ≤ k`), pushing all
excess reports beyond `k` to later epochs (ultimately the final epoch). -/
theorem SenderEnv.budgeted_optimality_nonfinal_le_tolerance
    {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) {upd : ℝ → ℕ → ℝ} {M : ℝ} {k : ℕ}
    (hupd : IsAdmissibleScoreUpdate upd M k) (n : ℕ) {sc : ℝ} (hsc : sc ≤ M) (B : ℕ) :
    ∃ xStar : ℕ, xStar ≤ min k B ∧
      (xStar : ℝ) * env.scoreEfficiency sc +
          env.budgetBellmanVal upd (n + 1) (upd sc xStar) (B - xStar) =
        env.budgetBellmanVal upd (n + 2) sc B := by
  have hshift := (env.budgetBellmanVal_invariants hupd n).2
  set f : ℕ → ℝ := fun x ↦
    (x : ℝ) * env.scoreEfficiency sc + env.budgetBellmanVal upd (n + 1) (upd sc x) (B - x)
  have hdom : ∀ x ∈ Finset.range (B + 1),
      f x ≤ (Finset.range (min k B + 1)).sup' Finset.nonempty_range_add_one f := by
    intro x hx
    have hxB : x ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    by_cases hxk : x ≤ k
    · exact Finset.le_sup' f (Finset.mem_range.mpr (by omega))
    · have hge : k ≤ x := Nat.le_of_not_ge hxk
      have hkB : k ≤ B := le_trans hge hxB
      have hmin_eq : min k B = k := min_eq_left hkB
      obtain ⟨hx_eq, hupd_eq⟩ := above_tolerance_sub_eq hupd hsc hge
      have hB_eq : B - k = (B - x) + (x - k) := by omega
      have hle_k : f x ≤ f k := by
        simp only [f]
        rw [hupd_eq, hupd.fixed_at_tolerance hsc, hB_eq, hx_eq]
        have hs := hshift hsc (B - x) (x - k)
        linarith
      have hk_mem : k ∈ Finset.range (min k B + 1) := by
        rw [hmin_eq]
        exact Finset.mem_range.mpr (Nat.lt_succ_self k)
      exact le_trans hle_k (Finset.le_sup' f hk_mem)
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (s := Finset.range (min k B + 1)) f
  refine ⟨xStar, Nat.lt_succ_iff.mp (Finset.mem_range.mp hxStar_mem), ?_⟩
  apply le_antisymm
  · rw [SenderEnv.budgetBellmanVal_succ]
    exact Finset.le_sup' f (Finset.mem_range.mpr (by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hxStar_mem)
      omega))
  · rw [SenderEnv.budgetBellmanVal_succ]
    change (Finset.range (B + 1)).sup' Finset.nonempty_range_add_one f ≤ f xStar
    rw [← hxStar_eq]
    exact Finset.sup'_le _ _ hdom

/-- Specialization of `budgeted_optimality_nonfinal_le_tolerance` to `sandiUpd`. -/
theorem sandi_budgeted_optimality_nonfinal_le_tolerance
    {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (p : SandiScoreParams)
    (n : ℕ) {sc : ℝ} (hsc : sc ≤ p.upperBound) (B : ℕ) :
    let upd : ℝ → ℕ → ℝ := fun s x ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance s x
    ∃ xStar : ℕ, xStar ≤ min p.tolerance B ∧
      (xStar : ℝ) * env.scoreEfficiency sc +
          env.budgetBellmanVal upd (n + 1) (upd sc xStar) (B - xStar) =
        env.budgetBellmanVal upd (n + 2) sc B :=
  env.budgeted_optimality_nonfinal_le_tolerance (sandiUpd_isAdmissible p) n hsc B

/-! ### Theorem 1C: Infinite-horizon long-run average reward optimality (`V₀ = 0`) -/

/-- Score trajectory produced by applying `upd` to a report-count sequence `x : ℕ → ℕ`. -/
def scoreTraj (upd : ℝ → ℕ → ℝ) (sc₀ : ℝ) (x : ℕ → ℕ) : ℕ → ℝ
  | 0 => sc₀
  | t + 1 => upd (scoreTraj upd sc₀ x t) (x t)

/-- Initial value of `scoreTraj`. -/
@[simp]
theorem scoreTraj_zero (upd : ℝ → ℕ → ℝ) (sc₀ : ℝ) (x : ℕ → ℕ) :
    scoreTraj upd sc₀ x 0 = sc₀ := by
  rfl

/-- Step equation for `scoreTraj`. -/
@[simp]
theorem scoreTraj_succ (upd : ℝ → ℕ → ℝ) (sc₀ : ℝ) (x : ℕ → ℕ) (t : ℕ) :
    scoreTraj upd sc₀ x (t + 1) = upd (scoreTraj upd sc₀ x t) (x t) := by
  rfl

/-- An admissible score update keeps every point of `scoreTraj` at or below `M`. -/
theorem scoreTraj_le_upperBound {upd : ℝ → ℕ → ℝ} {M : ℝ} {k : ℕ}
    (hupd : IsAdmissibleScoreUpdate upd M k) {sc₀ : ℝ} (hsc₀ : sc₀ ≤ M)
    (x : ℕ → ℕ) (t : ℕ) :
    scoreTraj upd sc₀ x t ≤ M := by
  induction t with
  | zero => exact hsc₀
  | succ t ih => exact hupd.upper_bound ih (x t)

/-- Telescoping report conservation over `N` epochs:
`∑ t < N, x t ≤ N * k + (sc₀ - sc_N)`. -/
theorem sum_reports_le_of_admissible {upd : ℝ → ℕ → ℝ} {M : ℝ} {k : ℕ}
    (hupd : IsAdmissibleScoreUpdate upd M k) {sc₀ : ℝ} (hsc₀ : sc₀ ≤ M)
    (x : ℕ → ℕ) (N : ℕ) :
    (∑ t ∈ Finset.range N, (x t : ℝ)) ≤
      (N : ℝ) * (k : ℝ) + (sc₀ - scoreTraj upd sc₀ x N) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, scoreTraj_succ]
    have hcons := hupd.conservation (scoreTraj_le_upperBound hupd hsc₀ x N) (x N)
    push_cast
    linarith

/-- **Long-run average upper bound (`V₀ = 0`)**: under any admissible score update `upd`,
every report trajectory `x` starting from `sc₀ ≤ M` has `N`-epoch total expected reward at most
`(N * k + (sc₀ - sc_N)) * scoreEfficiency M`. Thus any bounded-debt policy (`sc_N ≥ scMin`)
cannot exceed average expected reward `k * scoreEfficiency M` asymptotically. -/
theorem sandi_longRunAverage_upper_bound {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) {upd : ℝ → ℕ → ℝ} {M : ℝ} {k : ℕ}
    (hupd : IsAdmissibleScoreUpdate upd M k) {sc₀ : ℝ} (hsc₀ : sc₀ ≤ M)
    (x : ℕ → ℕ) (N : ℕ) :
    (∑ t ∈ Finset.range N, (x t : ℝ) * env.scoreEfficiency (scoreTraj upd sc₀ x t)) ≤
      ((N : ℝ) * (k : ℝ) + (sc₀ - scoreTraj upd sc₀ x N)) * env.scoreEfficiency M := by
  have h1 : (∑ t ∈ Finset.range N, (x t : ℝ) * env.scoreEfficiency (scoreTraj upd sc₀ x t)) ≤
      (∑ t ∈ Finset.range N, (x t : ℝ) * env.scoreEfficiency M) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (env.scoreEfficiency_mono (scoreTraj_le_upperBound hupd hsc₀ x t)) (Nat.cast_nonneg _)
  rw [← Finset.sum_mul] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_right
    (sum_reports_le_of_admissible hupd hsc₀ x N) (env.scoreEfficiency_nonneg M))

/-- Stationary `≤ k`-report recovery-then-steady-state schedule: send `0` reports until `N₀`
recovery epochs bring the score to `M`, then take `k` reports per epoch forever. -/
def recoverThenSteadyReports (k N₀ : ℕ) (t : ℕ) : ℕ :=
  if t < N₀ then 0 else k

/-- **Theorem 1C (infinite-horizon long-run average optimality with `V₀ = 0`)**: for every
`p : SandiScoreParams` and starting score `sc₀ ≤ M`, there exists a report schedule `x` with
`x t ≤ p.tolerance` in EVERY epoch whose long-run average expected reward under `sandiUpd`
converges to the optimal value `p.tolerance * scoreEfficiency M`. -/
theorem sandi_longRunAverage_optimal_threshold {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (p : SandiScoreParams) {sc₀ : ℝ} (hsc₀ : sc₀ ≤ p.upperBound) :
    let upd : ℝ → ℕ → ℝ := fun s r ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance s r
    ∃ x : ℕ → ℕ, (∀ t, x t ≤ p.tolerance) ∧
      Tendsto (fun N : ℕ ↦
        (∑ t ∈ Finset.range N, (x t : ℝ) * env.scoreEfficiency (scoreTraj upd sc₀ x t)) / (N : ℝ))
        atTop (𝓝 ((p.tolerance : ℝ) * env.scoreEfficiency p.upperBound)) := by
  dsimp only
  set upd : ℝ → ℕ → ℝ := fun s r ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance s r
  have h0lt : 0 < p.tolerance := p.one_le_tolerance
  obtain ⟨N₀, hN₀⟩ := sandiUpd_full_recovery p hsc₀ h0lt
  refine ⟨recoverThenSteadyReports p.tolerance N₀, fun t ↦ ?_, ?_⟩
  · unfold recoverThenSteadyReports
    split_ifs <;> omega
  · have htraj_pre : ∀ t ≤ N₀,
        scoreTraj upd sc₀ (recoverThenSteadyReports p.tolerance N₀) t = iterUpd upd sc₀ 0 t := by
      intro t ht
      induction t with
      | zero => rw [scoreTraj_zero, iterUpd_zero]
      | succ t ih =>
        rw [scoreTraj_succ, iterUpd_succ, ih (by omega)]
        have htlt : t < N₀ := by omega
        simp [recoverThenSteadyReports, htlt]
    have htraj_post : ∀ t ≥ N₀,
        scoreTraj upd sc₀ (recoverThenSteadyReports p.tolerance N₀) t = p.upperBound := by
      intro t ht
      induction t with
      | zero =>
        have h0 : N₀ = 0 := by omega
        subst h0
        simpa using hN₀ 0 le_rfl
      | succ t ih =>
        by_cases hlt : t < N₀
        · have hEq : t + 1 = N₀ := by omega
          rw [hEq, htraj_pre N₀ le_rfl]
          exact hN₀ N₀ le_rfl
        · have hge : N₀ ≤ t := not_lt.mp hlt
          rw [scoreTraj_succ, ih hge]
          simp [recoverThenSteadyReports, hlt, upd]
    set c : ℝ := (p.tolerance : ℝ) * env.scoreEfficiency p.upperBound
    have hsum_eq : ∀ N ≥ N₀,
        (∑ t ∈ Finset.range N,
          ((recoverThenSteadyReports p.tolerance N₀ t : ℕ) : ℝ) *
            env.scoreEfficiency
              (scoreTraj upd sc₀ (recoverThenSteadyReports p.tolerance N₀) t)) =
          ((N - N₀ : ℕ) : ℝ) * c := by
      intro N hN
      have hsplit : Finset.range N = Finset.range N₀ ∪ Finset.Ico N₀ N := by
        ext t
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ N) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hpre_zero : (∑ t ∈ Finset.range N₀,
          ((recoverThenSteadyReports p.tolerance N₀ t : ℕ) : ℝ) *
            env.scoreEfficiency
              (scoreTraj upd sc₀ (recoverThenSteadyReports p.tolerance N₀) t)) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have htlt : t < N₀ := Finset.mem_range.mp ht
        simp [recoverThenSteadyReports, htlt]
      rw [hpre_zero, zero_add]
      have hpost_const : (∑ t ∈ Finset.Ico N₀ N,
          ((recoverThenSteadyReports p.tolerance N₀ t : ℕ) : ℝ) *
            env.scoreEfficiency
              (scoreTraj upd sc₀ (recoverThenSteadyReports p.tolerance N₀) t)) =
          ∑ _t ∈ Finset.Ico N₀ N, c := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htge : N₀ ≤ t := (Finset.mem_Ico.mp ht).1
        have hnotlt : ¬ t < N₀ := not_lt.mpr htge
        rw [htraj_post t htge]
        simp [recoverThenSteadyReports, hnotlt, c]
      rw [hpost_const, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hdiv_tendsto : Tendsto (fun N : ℕ ↦ c - ((N₀ : ℝ) * c) / (N : ℝ)) atTop (𝓝 c) := by
      have h0 : Tendsto (fun N : ℕ ↦ ((N₀ : ℝ) * c) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    refine hdiv_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    have hNge : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast this
    rw [hsum_eq N hNge, Nat.cast_sub hNge]
    field_simp [hNpos.ne']

/-! ### Formalization-note boundary results -/

/-- Repeatedly sending a fixed message `m` deterministically `N` times regardless of reports. -/
def sendNTimes {Msg : Type u} (m : Msg) : ℕ → EpochStrat Msg
  | 0 => .wait
  | N + 1 => .send m (sendNTimes m N) (sendNTimes m N)

/-- Exact expected reward of `sendNTimes m N` with zero continuation value. -/
theorem SenderEnv.epochValue_sendNTimes_zero {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (y : Rep) (m : Msg) (N c : ℕ) :
    env.epochValue y (fun _ ↦ 0) (sendNTimes m N) c = (N : ℝ) * env.expectedReward m y := by
  induction N generalizing c with
  | zero =>
    simp [sendNTimes]
  | succ N ih =>
    simp only [sendNTimes, SenderEnv.epochValue_send, ih]
    push_cast
    ring

/-- **Boundary result (necessity of a terminal condition, budget, or average objective)**:
in a finite `n + 1`-epoch game with `V₀ = 0` and unlimited sends per epoch, if
`scoreEfficiency sc > 0`, expected total reward is unbounded above; no finite-value optimal
strategy exists without imposing a continuation value, budget, or average-reward objective. -/
theorem unbounded_finiteHorizon_without_terminal_or_budget
    {Msg : Type u} {Rep : Type v} [LinearOrder Rep]
    (env : SenderEnv Msg Rep) (upd : ℝ → ℕ → ℝ) (n : ℕ) (sc : ℝ)
    (hpos : 0 < env.scoreEfficiency sc) (R : ℝ) :
    ∃ σ : GameStrat Msg (n + 1), R < env.gameValue upd (fun _ ↦ 0) σ sc := by
  let mStar : Msg := env.bestMsg (env.rep sc)
  have hrew_pos : 0 < env.expectedReward mStar (env.rep sc) := by
    rw [env.expectedReward_eq_p_mul_efficiency]
    exact mul_pos (env.p_pos mStar (env.rep sc)) hpos
  obtain ⟨N, hN⟩ := exists_nat_gt (R / env.expectedReward mStar (env.rep sc))
  let waitRest : (m : ℕ) → GameStrat Msg m := fun m ↦
    Nat.rec .done (fun _ ih ↦ .step (fun _ ↦ .wait) ih) m
  have hwait_zero : ∀ (m : ℕ) (s : ℝ), env.gameValue upd (fun _ ↦ 0) (waitRest m) s = 0 := by
    intro m
    induction m with
    | zero => intro s; rfl
    | succ m ih =>
      intro s
      simp only [waitRest, SenderEnv.gameValue_step, SenderEnv.epochValue_wait]
      exact ih (upd s 0)
  refine ⟨.step (fun _ ↦ sendNTimes mStar N) (waitRest n), ?_⟩
  simp only [SenderEnv.gameValue_step]
  have hfn : (fun x ↦ env.gameValue upd (fun _ ↦ 0) (waitRest n) (upd sc x)) = (fun _ ↦ 0) := by
    funext x
    exact hwait_zero n (upd sc x)
  rw [hfn, env.epochValue_sendNTimes_zero]
  exact (div_lt_iff₀ hrew_pos).mp hN

/-- **Boundary result (necessity of `b ≤ 1`)**: when `b = 2 > 1`, `M = 2`, `k = 1`, the 2-epoch
cycle `(x₁, x₂) = (0, 3)` returns from score `0` to score `0` while accumulating `3 > 2 * k`
reports (1.5 reports per epoch), strictly beating the `k`-report steady state. -/
theorem pump_and_dump_beats_tolerance_of_one_lt_b :
    let upd : ℝ → ℕ → ℝ := fun sc x ↦ sandiUpd 2 2 1 sc x
    let sc₁ := upd 0 0
    let sc₂ := upd sc₁ 3
    sc₂ = 0 ∧ (0 + 3 : ℕ) > 2 * 1 := by
  dsimp only
  constructor
  · have h1 : sandiUpd 2 2 1 0 (0 : ℕ) = 2 := by
      rw [sandiUpd_of_lt_of_nonneg (by norm_num) le_rfl]
      norm_num
    rw [h1, sandiUpd_of_ge (by norm_num)]
    norm_num
  · omega

/-! ### Concrete non-degenerate intended-domain witness -/

/-- Concrete four-level reputation map (`"low"`, `"medium"`, `"high"`, `"very high"`,
`main.tex:318`) mapping `ℝ` monotonically into `Fin 4`. -/
noncomputable def exampleRep (sc : ℝ) : Fin 4 :=
  if sc < 0 then 0
  else if sc < 4 then 1
  else if sc < 8 then 2
  else 3

/-- `exampleRep` is monotonically increasing. -/
theorem exampleRep_mono : Monotone exampleRep := by
  intro s₁ s₂ h12
  simp only [exampleRep]
  split_ifs <;> try (decide)
  all_goals linarith

/-- Concrete non-degenerate `SenderEnv (Fin 2) (Fin 4)` with an appropriate message (`0`, low
report probability, high efficiency) and an inappropriate message (`1`, high report probability,
lower efficiency), with `q(m, ·)` strictly increasing and `p(m, ·)` strictly decreasing in
reputation. -/
noncomputable def exampleSenderEnv : SenderEnv (Fin 2) (Fin 4) :=
  SenderEnv.ofFintype
    exampleRep exampleRep_mono
    (fun m y ↦ if m = 0 then (1 + (y.val : ℝ)) / 5 else (1 + (y.val : ℝ)) / 10)
    (fun m ↦ if m = 0 then 2 else 3)
    (fun m y ↦ if m = 0 then (5 - (y.val : ℝ)) / 20 else (8 - (y.val : ℝ)) / 10)
    (fun m y ↦ by
      split_ifs
      · positivity
      · positivity)
    (fun m y ↦ by
      have hy : (y.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ y.isLt
      split_ifs <;> linarith)
    (fun m y₁ y₂ hy ↦ by
      have hval : (y₁.val : ℝ) ≤ (y₂.val : ℝ) := by exact_mod_cast hy
      split_ifs <;> linarith)
    (fun m ↦ by split_ifs <;> norm_num)
    (fun m y ↦ by
      have hy : (y.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ y.isLt
      split_ifs <;> linarith)
    (fun m y ↦ by
      have hy : (0 : ℝ) ≤ (y.val : ℝ) := Nat.cast_nonneg _
      split_ifs <;> linarith)
    (fun m y₁ y₂ hy ↦ by
      have hval : (y₁.val : ℝ) ≤ (y₂.val : ℝ) := by exact_mod_cast hy
      split_ifs <;> linarith)

/-- Unconditional non-vacuity witness for Theorem 1 (`sandi_optimality_with_continuation`) on
the concrete non-degenerate environment `exampleSenderEnv` and parameters `exampleScoreParams`. -/
theorem sandi_optimality_nonvacuous (n : ℕ) :
    let upd : ℝ → ℕ → ℝ := fun sc x ↦
      sandiUpd exampleScoreParams.upperBound exampleScoreParams.recoveryRate
        exampleScoreParams.tolerance sc x
    let V₀ : ℝ → ℝ := fun sc ↦ sc * exampleSenderEnv.scoreEfficiency exampleScoreParams.upperBound
    ∃ τ : ThresholdStrat (Fin 2) n,
      τ.IsGreedyBounded exampleSenderEnv exampleScoreParams.upperBound
        exampleScoreParams.tolerance ∧
      (∀ sc ≤ exampleScoreParams.upperBound, ∀ σ : GameStrat (Fin 2) n,
        exampleSenderEnv.gameValue upd V₀ σ sc ≤ exampleSenderEnv.thresholdValue upd V₀ τ sc) := by
  obtain ⟨τ, hgb, hopt, _⟩ :=
    sandi_optimality_with_continuation exampleSenderEnv exampleScoreParams n
  exact ⟨τ, hgb, hopt⟩

end Papers.arxiv_2311_04861
