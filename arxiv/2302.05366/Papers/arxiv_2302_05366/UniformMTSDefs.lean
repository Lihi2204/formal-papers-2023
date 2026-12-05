module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.Model
public import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform MTS Model, Continuous Phase Tracker, `UnifMTS`, and `O_{LTS}`

This module provides the uniform metrical task system (MTS) request-answer game (`unifMTSGame`),
the laziness predicate (`IsLazyMTSRIA`), the exact continuous-time phase tracker (`phaseStep` and
`remPhases`) with the offline lower bound `remPhases_le_optCost`, the saturation-time measure
`satTime`, and the definitions of `UnifMTS` (`unifMTSAlg`) and `O_{LTS}` (`oracleLTS`) from
Section 4 (`main.tex:694-751`) of `arXiv:2302.05366`.

The repaired competitiveness upper bound (`min (2 * H_{n - 1} + 2) (2 / α + 2)`) and the
counterexample to the literal `2 * H_n` branch are proved in `Papers.arxiv_2302_05366.UniformMTS`.
-/

open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2302_05366

open Cslib.Probability.PMF

/-! ### Uniform MTS game and laziness -/

section UniformMTSGame

/-- Uniform metric distance on state space `S`: `0` on identical states and `1` on distinct
states (`main.tex:707`). -/
@[expose]
def unifDist {S : Type} [DecidableEq S] (s s' : S) : ℝ≥0 :=
  if s = s' then 0 else 1

/-- Uniform distance from a state to itself is `0`. -/
theorem unifDist_self {S : Type} [DecidableEq S] (s : S) : unifDist s s = 0 := by
  simp [unifDist]

/-- Uniform distance between distinct states is `1`. -/
theorem unifDist_of_ne {S : Type} [DecidableEq S] {s s' : S} (h : s ≠ s') :
    unifDist s s' = 1 := by
  simp [unifDist, h]

/-- Uniform distance as an indicator in `ℝ`. -/
theorem unifDist_coe_eq_ite {S : Type} [DecidableEq S] (s s' : S) :
    (unifDist s s' : ℝ) = if s = s' then 0 else 1 := by
  unfold unifDist; split_ifs <;> simp

/-- Single-step MTS cost (transition + processing) when moving from `s` to `s'` on task `r`. -/
@[expose]
def mtsStepCost {S : Type} [DecidableEq S] (s : S) (r : S → ℝ≥0) (s' : S) : ℝ≥0 :=
  unifDist s s' + r s'

/-- Single-step MTS cost decomposes as transition distance plus processing cost. -/
theorem mtsStepCost_eq {S : Type} [DecidableEq S] (s : S) (r : S → ℝ≥0) (s' : S) :
    mtsStepCost s r s' = unifDist s s' + r s' :=
  rfl

/-- Staying in `s` pays only the processing cost `r s`. -/
theorem mtsStepCost_self {S : Type} [DecidableEq S] (s : S) (r : S → ℝ≥0) :
    mtsStepCost s r s = r s := by
  simp [mtsStepCost, unifDist]

/-- Total cost of an MTS schedule `ans` on task sequence `σ` starting from `s₀`. -/
@[expose]
def mtsScheduleCost {S : Type} [DecidableEq S] : S → List (S → ℝ≥0) → List S → ℝ≥0
  | _, [], _ => 0
  | _, _, [] => 0
  | s, r :: rs, s' :: ss => mtsStepCost s r s' + mtsScheduleCost s' rs ss

/-- `mtsScheduleCost` on an empty task sequence is `0`. -/
theorem mtsScheduleCost_nil {S : Type} [DecidableEq S] (s : S) (ans : List S) :
    mtsScheduleCost s [] ans = 0 :=
  rfl

/-- `mtsScheduleCost` on a nonempty task/state sequence unfolds one step. -/
theorem mtsScheduleCost_cons {S : Type} [DecidableEq S] (s : S) (r : S → ℝ≥0)
    (rs : List (S → ℝ≥0)) (s' : S) (ss : List S) :
    mtsScheduleCost s (r :: rs) (s' :: ss) =
      mtsStepCost s r s' + mtsScheduleCost s' rs ss :=
  rfl

/-- Uniform MTS as a request-answer minimization game on state space `S` from initial state `s₀`
(`main.tex:697-707`). -/
noncomputable abbrev unifMTSGame (S : Type) [DecidableEq S] (s₀ : S) : RAGame where
  Req := S → ℝ≥0
  Ans := S
  cost σ ans := if ans.length = σ.length then (mtsScheduleCost s₀ σ ans : ℝ≥0∞) else ⊤

/-- When `ans.length = σ.length`, `unifMTSGame` cost equals `mtsScheduleCost`. -/
theorem unifMTSGame_cost_of_length_eq {S : Type} [DecidableEq S] {s₀ : S}
    {σ : List (S → ℝ≥0)} {ans : List S} (hlen : ans.length = σ.length) :
    (unifMTSGame S s₀).cost σ ans = (mtsScheduleCost s₀ σ ans : ℝ≥0∞) := by
  simp [hlen]

/-- Step-additive cost function for `unifMTSGame`. -/
@[expose]
def mtsStepCostFn {S : Type} [DecidableEq S] (s₀ : S) :
    List (S → ℝ≥0) → (S → ℝ≥0) → List S → S → ℝ≥0∞ :=
  fun _ r pastAns s' => (mtsStepCost (pastAns.getLastD s₀) r s' : ℝ≥0∞)

/-- `mtsStepCostFn` evaluates `mtsStepCost` from the last visited state `pastAns.getLastD s₀`. -/
theorem mtsStepCostFn_eq {S : Type} [DecidableEq S] (s₀ : S)
    (pastReqs : List (S → ℝ≥0)) (r : S → ℝ≥0) (pastAns : List S) (s' : S) :
    mtsStepCostFn s₀ pastReqs r pastAns s' = (mtsStepCost (pastAns.getLastD s₀) r s' : ℝ≥0∞) :=
  rfl

private theorem additiveCostFrom_mtsStepCostFn {S : Type} [DecidableEq S] (s₀ : S) :
    ∀ (pastReqs remReqs : List (S → ℝ≥0)) (pastAns remAns : List S),
      pastAns.length = pastReqs.length →
      remAns.length = remReqs.length →
      additiveCostFrom (mtsStepCostFn s₀) pastReqs pastAns remReqs remAns =
        (mtsScheduleCost (pastAns.getLastD s₀) remReqs remAns : ℝ≥0∞) := by
  intro pastReqs remReqs
  induction remReqs generalizing pastReqs with
  | nil =>
    intro pastAns remAns _ hr
    cases remAns with
    | nil => simp [mtsScheduleCost]
    | cons _ _ => simp at hr
  | cons r rs ih =>
    intro pastAns remAns hp hr
    cases remAns with
    | nil => simp at hr
    | cons s' ss =>
      simp only [List.length_cons, Nat.succ.injEq] at hr
      rw [additiveCostFrom_cons, mtsScheduleCost, ENNReal.coe_add]
      have hlast : (pastAns ++ [s']).getLastD s₀ = s' := by simp
      rw [ih (pastReqs ++ [r]) (pastAns ++ [s']) ss (by simp [hp]) hr, hlast]
      rfl

/-- Expected cost in `unifMTSGame` equals the step-additive backward recursion
`expectedAdditiveFrom`. -/
theorem unifMTSGame_expectedCost_eq {S : Type} [DecidableEq S] (s₀ : S)
    (A : PMFRIAAlg (S → ℝ≥0) S) (O : PMFOracle (S → ℝ≥0) S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List (S → ℝ≥0)) :
    expectedCost (unifMTSGame S s₀) A O α hα0 hα1 σ =
      expectedAdditiveFrom (mtsStepCostFn s₀) A O α hα0 hα1 [] σ [] := by
  rw [expectedCost_eq_tsum]
  have heq : (∑' ans, runDist A O α hα0 hα1 σ ans * (unifMTSGame S s₀).cost σ ans) =
      ∑' ans, runDist A O α hα0 hα1 σ ans *
        additiveCostFrom (mtsStepCostFn s₀) [] [] σ ans := by
    refine tsum_congr fun ans => ?_
    by_cases hsup : ans ∈ (runDist A O α hα0 hα1 σ).support
    · have hlen := length_mem_support_runDist A O α hα0 hα1 σ hsup
      have hadd := additiveCostFrom_mtsStepCostFn s₀ [] σ [] ans rfl hlen
      simp [hlen, hadd]
    · have h0 : runDist A O α hα0 hα1 σ ans = 0 := by
        simpa [PMF.mem_support_iff] using hsup
      simp [h0]
  rw [heq, runDist_eq_runFrom]
  simpa [additiveCostFrom_nil] using
    tsum_runFrom_additiveCost (mtsStepCostFn s₀) A O α hα0 hα1 [] σ [] rfl

/-- A uniform MTS RIA algorithm and oracle are lazy (`main.tex:320-322`) if they never switch away
from the current state when its processing cost on the incoming task is `0`. -/
@[expose]
def IsLazyMTSRIA {S : Type} (s₀ : S)
    (A : PMFRIAAlg (S → ℝ≥0) S) (O : PMFOracle (S → ℝ≥0) S) : Prop :=
  ∀ pastReqs r futReqs pastAns,
    r (pastAns.getLastD s₀) = 0 →
      A.randStep pastReqs r pastAns = PMF.pure (pastAns.getLastD s₀) ∧
      O.oracleStep pastReqs r futReqs pastAns = PMF.pure (pastAns.getLastD s₀)

/-- Offline schedule cost upper-bounds `optCost` in `unifMTSGame`. -/
theorem unifMTSGame_optCost_le {S : Type} [DecidableEq S] {s₀ : S}
    {σ : List (S → ℝ≥0)} {os : List S} (hlen : os.length = σ.length) :
    (unifMTSGame S s₀).optCost σ ≤ (mtsScheduleCost s₀ σ os : ℝ≥0∞) := by
  calc (unifMTSGame S s₀).optCost σ
      ≤ (unifMTSGame S s₀).cost σ os := RAGame.optCost_le _ hlen
    _ = (mtsScheduleCost s₀ σ os : ℝ≥0∞) := by simp [hlen]

end UniformMTSGame

/-! ### Continuous-time phase tracker and `remPhases ≤ OPT` -/

section PhaseTracker

/-- Accumulated-cost invariant at an integer time: at least one state is still unsaturated for the
current phase (`acc s < 1`). -/
def ValidAcc {S : Type} (acc : S → ℝ≥0) : Prop :=
  ∃ s : S, acc s < 1

/-- The set of states still unsaturated at the end of task `r` relative to `acc`. -/
@[expose]
noncomputable def unsatStates {S : Type} [Fintype S] (acc r : S → ℝ≥0) : Finset S := by
  classical
  exact Finset.univ.filter (fun s => acc s + r s < 1)

/-- Membership characterization for `unsatStates`. -/
theorem mem_unsatStates_iff {S : Type} [Fintype S] {acc r : S → ℝ≥0} {s : S} :
    s ∈ unsatStates acc r ↔ acc s + r s < 1 := by
  classical
  simp [unsatStates]

/-- Fractional time inside `[0, 1]` until state `s` saturates on task `r` starting from `acc s`. -/
@[expose]
noncomputable def satFrac {S : Type} (acc r : S → ℝ≥0) (s : S) : ℝ≥0 :=
  if 1 ≤ acc s then 0 else (1 - acc s) / r s

/-- `satFrac` vanishes on already-saturated states (`1 ≤ acc s`). -/
theorem satFrac_of_ge_one {S : Type} {acc r : S → ℝ≥0} {s : S} (h : 1 ≤ acc s) :
    satFrac acc r s = 0 := by
  simp [satFrac, h]

/-- `satFrac` equals `(1 - acc s) / r s` on unsaturated states (`¬ 1 ≤ acc s`). -/
theorem satFrac_of_not_ge_one {S : Type} {acc r : S → ℝ≥0} {s : S} (h : ¬ 1 ≤ acc s) :
    satFrac acc r s = (1 - acc s) / r s := by
  simp [satFrac, h]

/-- Minimum processing cost of task `r` across all states. -/
@[expose]
noncomputable def minTaskCost {S : Type} [Fintype S] [Nonempty S] (r : S → ℝ≥0) : ℝ≥0 :=
  Finset.univ.inf' Finset.univ_nonempty r

/-- Deterministic minimizer of `r` chosen by `UnifMTS` when a phase ends (`main.tex:713`). -/
noncomputable def minCostState {S : Type} [Fintype S] [Nonempty S] (r : S → ℝ≥0) : S :=
  (Finset.exists_min_image Finset.univ r Finset.univ_nonempty).choose

/-- `minCostState r` achieves the minimum task cost `minTaskCost r`. -/
theorem minCostState_spec {S : Type} [Fintype S] [Nonempty S] (r : S → ℝ≥0) :
    r (minCostState r) = minTaskCost r ∧ ∀ s : S, r (minCostState r) ≤ r s := by
  have hspec := (Finset.exists_min_image Finset.univ r Finset.univ_nonempty).choose_spec
  have hle : ∀ s : S, r (minCostState r) ≤ r s := fun s => hspec.2 s (Finset.mem_univ s)
  refine ⟨le_antisymm ?_ ?_, hle⟩
  · exact Finset.le_inf' Finset.univ_nonempty r fun s _ => hle s
  · exact Finset.inf'_le r (Finset.mem_univ _)

/-- Exact continuous-time phase evolution across one discrete task `r` (`main.tex:709-711`):
returns `(nextAcc, phasesCompleted)`. -/
@[expose]
noncomputable def phaseStep {S : Type} [Fintype S] [Nonempty S] (acc r : S → ℝ≥0) :
    (S → ℝ≥0) × ℕ :=
  if (unsatStates acc r).Nonempty then
    (fun s => acc s + r s, 0)
  else
    let δStar := Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)
    let rem : ℝ≥0 := 1 - δStar
    let m : ℝ≥0 := minTaskCost r
    let q : ℕ := Nat.floor (rem * m)
    let rem' : ℝ≥0 := if m = 0 then rem else rem - (q : ℝ≥0) / m
    (fun s => rem' * r s, 1 + q)

/-- Mid-phase evaluation of `phaseStep` when at least one state remains unsaturated. -/
theorem phaseStep_of_nonempty {S : Type} [Fintype S] [Nonempty S] {acc r : S → ℝ≥0}
    (hU : (unsatStates acc r).Nonempty) :
    phaseStep acc r = (fun s => acc s + r s, 0) := by
  simp [phaseStep, hU]

/-- Phase-ending evaluation of `phaseStep` when all states saturate. -/
theorem phaseStep_of_not_nonempty {S : Type} [Fintype S] [Nonempty S] {acc r : S → ℝ≥0}
    (hU : ¬ (unsatStates acc r).Nonempty) :
    phaseStep acc r =
      let δStar := Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)
      let rem : ℝ≥0 := 1 - δStar
      let m : ℝ≥0 := minTaskCost r
      let q : ℕ := Nat.floor (rem * m)
      let rem' : ℝ≥0 := if m = 0 then rem else rem - (q : ℝ≥0) / m
      (fun s => rem' * r s, 1 + q) := by
  simp [phaseStep, hU]

/-- Runs `phaseStep` along a prefix of past tasks starting from all-zero accumulated costs. -/
@[expose]
noncomputable def runPhaseAcc {S : Type} [Fintype S] [Nonempty S] (l : List (S → ℝ≥0)) :
    S → ℝ≥0 :=
  l.foldl (fun a t => (phaseStep a t).1) (fun _ => 0)

/-- `runPhaseAcc` on the empty task history is the zero vector. -/
theorem runPhaseAcc_nil {S : Type} [Fintype S] [Nonempty S] :
    runPhaseAcc ([] : List (S → ℝ≥0)) = fun _ => 0 :=
  rfl

/-- Appending a single task `r` advances `runPhaseAcc` by one `phaseStep`. -/
theorem runPhaseAcc_append_singleton {S : Type} [Fintype S] [Nonempty S]
    (l : List (S → ℝ≥0)) (r : S → ℝ≥0) :
    runPhaseAcc (l ++ [r]) = (phaseStep (runPhaseAcc l) r).1 := by
  simp [runPhaseAcc]

/-- Total number of completed phases during remaining tasks `rs` starting from `acc`. -/
@[expose]
noncomputable def remPhases {S : Type} [Fintype S] [Nonempty S] (acc : S → ℝ≥0) :
    List (S → ℝ≥0) → ℕ
  | [] => 0
  | r :: rs => (phaseStep acc r).2 + remPhases (phaseStep acc r).1 rs

/-- `remPhases` on a nonempty task list unfolds one `phaseStep`. -/
theorem remPhases_cons {S : Type} [Fintype S] [Nonempty S] (acc r : S → ℝ≥0)
    (rs : List (S → ℝ≥0)) :
    remPhases acc (r :: rs) = (phaseStep acc r).2 + remPhases (phaseStep acc r).1 rs :=
  rfl

private theorem satFrac_le_one {S : Type} {acc r : S → ℝ≥0} (hfull : ∀ s, 1 ≤ acc s + r s) (s : S) :
    satFrac acc r s ≤ 1 := by
  unfold satFrac
  split_ifs with h1
  · exact bot_le
  · have hlt : acc s < 1 := lt_of_not_ge h1
    have hsub : 1 - acc s ≤ r s := tsub_le_iff_left.mpr (by simpa [add_comm] using hfull s)
    have hrpos : 0 < r s := lt_of_lt_of_le (tsub_pos_of_lt hlt) hsub
    exact (div_le_one hrpos).mpr hsub

private theorem one_le_acc_add_mul_satFrac {S : Type} {acc r : S → ℝ≥0}
    (hfull : ∀ s, 1 ≤ acc s + r s) (s : S) :
    1 ≤ acc s + satFrac acc r s * r s := by
  unfold satFrac
  split_ifs with h1
  · exact h1.trans (le_add_right le_rfl)
  · have hlt : acc s < 1 := lt_of_not_ge h1
    have hsub : 1 - acc s ≤ r s := tsub_le_iff_left.mpr (by simpa [add_comm] using hfull s)
    have hrne : r s ≠ 0 := ne_of_gt (lt_of_lt_of_le (tsub_pos_of_lt hlt) hsub)
    rw [div_mul_cancel₀ _ hrne, add_tsub_cancel_of_le hlt.le]

/-- Product of phase-end time fraction `δStar` and minimum task cost is at most `1`. -/
theorem deltaStar_mul_minTaskCost_le_one {S : Type} [Fintype S] [Nonempty S] {acc r : S → ℝ≥0}
    (hfull : ∀ s, 1 ≤ acc s + r s) :
    Finset.univ.sup' Finset.univ_nonempty (satFrac acc r) * minTaskCost r ≤ 1 := by
  obtain ⟨smax, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (satFrac acc r)
  rw [hmax]
  unfold satFrac
  split_ifs with h1
  · simp
  · have hlt : acc smax < 1 := lt_of_not_ge h1
    have hsub : 1 - acc smax ≤ r smax :=
      tsub_le_iff_left.mpr (by simpa [add_comm] using hfull smax)
    have hrne : r smax ≠ 0 := ne_of_gt (lt_of_lt_of_le (tsub_pos_of_lt hlt) hsub)
    have hmle : minTaskCost r ≤ r smax := Finset.inf'_le r (Finset.mem_univ smax)
    calc (1 - acc smax) / r smax * minTaskCost r
        ≤ (1 - acc smax) / r smax * r smax := mul_le_mul_right hmle _
      _ = 1 - acc smax := div_mul_cancel₀ _ hrne
      _ ≤ 1 := tsub_le_self

/-- Leftover task-fraction after completing the current phase and `q` in-task sub-phases. -/
@[expose]
noncomputable def phaseRem' (δStar m : ℝ≥0) : ℝ≥0 :=
  let rem : ℝ≥0 := 1 - δStar
  let q : ℕ := Nat.floor (rem * m)
  if m = 0 then rem else rem - (q : ℝ≥0) / m

/-- Leftover partial-phase processing cost for `minCostState r` after a phase-ending task is
strictly less than `1`. -/
theorem rem'_mul_minTaskCost_lt_one {S : Type} [Fintype S] [Nonempty S] {acc r : S → ℝ≥0} :
    let δStar := Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)
    let rem : ℝ≥0 := 1 - δStar
    let m : ℝ≥0 := minTaskCost r
    let q : ℕ := Nat.floor (rem * m)
    let rem' : ℝ≥0 := if m = 0 then rem else rem - (q : ℝ≥0) / m
    rem' * m < 1 := by
  intro δStar rem m q rem'
  by_cases hm0 : m = 0
  · simp [rem', hm0]
  · simp only [rem', hm0, ↓reduceIte]
    have hqle : (q : ℝ≥0) ≤ rem * m := Nat.floor_le (by positivity)
    have hlt : rem * m < (q : ℝ≥0) + 1 := Nat.lt_floor_add_one (rem * m)
    have hmul : (rem - (q : ℝ≥0) / m) * m = rem * m - (q : ℝ≥0) := by
      rw [tsub_mul, div_mul_cancel₀ _ hm0]
    rw [hmul]
    exact (tsub_lt_iff_left hqle).mpr (by simpa [add_comm] using hlt)

/-- Exact algebraic decomposition of `minTaskCost r` across the ending phase, `q` complete
in-task sub-phases, and the trailing partial phase. -/
theorem phaseStep_decomp {S : Type} [Fintype S] [Nonempty S] {acc r : S → ℝ≥0}
    (hfull : ∀ s, 1 ≤ acc s + r s) :
    let δStar := Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)
    let m : ℝ≥0 := minTaskCost r
    let q : ℕ := Nat.floor ((1 - δStar) * m)
    δStar ≤ 1 ∧ δStar * m + (q : ℝ≥0) + phaseRem' δStar m * m = m := by
  intro δStar m q
  have hδ1 : δStar ≤ 1 := Finset.sup'_le _ _ fun s _ => satFrac_le_one hfull s
  refine ⟨hδ1, ?_⟩
  by_cases hm0 : m = 0
  · simp [phaseRem', q, hm0]
  · simp only [phaseRem', hm0, ↓reduceIte]
    have hqle : (q : ℝ≥0) ≤ (1 - δStar) * m := Nat.floor_le (by positivity)
    rw [tsub_mul, div_mul_cancel₀ _ hm0, add_assoc, add_tsub_cancel_of_le hqle]
    rw [← add_mul, add_tsub_cancel_of_le hδ1, one_mul]

/-- `phaseStep` preserves `ValidAcc` (`∃ s, acc s < 1`). -/
theorem validAcc_phaseStep {S : Type} [Fintype S] [Nonempty S] (acc r : S → ℝ≥0) :
    ValidAcc (phaseStep acc r).1 := by
  unfold phaseStep
  split_ifs with hU
  · obtain ⟨s, hs⟩ := hU
    exact ⟨s, (Finset.mem_filter.mp hs).2⟩
  · refine ⟨minCostState r, ?_⟩
    dsimp only
    rw [(minCostState_spec r).1]
    exact rem'_mul_minTaskCost_lt_one

private theorem q_add_min_rem'_le {S : Type} [Fintype S] [Nonempty S] {acc r : S → ℝ≥0} (s : S) :
    let δStar := Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)
    let m : ℝ≥0 := minTaskCost r
    let q : ℕ := Nat.floor ((1 - δStar) * m)
    (q : ℝ≥0) + min 1 (phaseRem' δStar m * r s) ≤ (1 - δStar) * r s := by
  intro δStar m q
  set rem : ℝ≥0 := 1 - δStar
  calc (q : ℝ≥0) + min 1 (phaseRem' δStar m * r s)
      ≤ (q : ℝ≥0) + phaseRem' δStar m * r s := add_le_add_right (min_le_right _ _) _
    _ ≤ rem * r s := by
        by_cases hm0 : m = 0
        · simp [phaseRem', q, rem, hm0]
        · simp only [phaseRem', hm0, ↓reduceIte]
          have hmle : m ≤ r s := Finset.inf'_le r (Finset.mem_univ s)
          have hqle : (q : ℝ≥0) ≤ rem * m := Nat.floor_le (by positivity)
          have hdiv_le : (q : ℝ≥0) / m ≤ rem := (div_le_iff₀ (pos_iff_ne_zero.mpr hm0)).mpr hqle
          have hqmul : (q : ℝ≥0) ≤ (q : ℝ≥0) / m * r s := by
            calc (q : ℝ≥0) = (q : ℝ≥0) / m * m := (div_mul_cancel₀ _ hm0).symm
              _ ≤ (q : ℝ≥0) / m * r s := mul_le_mul_right hmle _
          calc (q : ℝ≥0) + (rem - (q : ℝ≥0) / m) * r s
              ≤ (q : ℝ≥0) / m * r s + (rem - (q : ℝ≥0) / m) * r s := add_le_add_left hqmul _
            _ = ((q : ℝ≥0) / m + (rem - (q : ℝ≥0) / m)) * r s := (add_mul _ _ _).symm
            _ = rem * r s := by rw [add_tsub_cancel_of_le hdiv_le]

/-- Lower bound: every offline schedule pays at least `remPhases acc rs - min 1 (acc s)`. -/
theorem remPhases_le_mtsScheduleCost_add_min {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] :
    ∀ (rs : List (S → ℝ≥0)) (os : List S) (acc : S → ℝ≥0) (s : S),
      os.length = rs.length →
      (remPhases acc rs : ℝ≥0) ≤ mtsScheduleCost s rs os + min 1 (acc s) := by
  intro rs
  induction rs with
  | nil => intro os acc s _; simp [remPhases]
  | cons r rs ih =>
    intro os acc s hlen
    cases os with
    | nil => simp at hlen
    | cons s' ss =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [remPhases, Nat.cast_add, mtsScheduleCost]
      have hih := ih ss (phaseStep acc r).1 s' hlen
      have hstep : ((phaseStep acc r).2 : ℝ≥0) + min 1 ((phaseStep acc r).1 s') ≤
          mtsStepCost s r s' + min 1 (acc s) := by
        unfold phaseStep mtsStepCost unifDist
        by_cases hU : (unsatStates acc r).Nonempty
        · simp only [hU, ↓reduceIte, Nat.cast_zero, zero_add]
          by_cases hss : s = s'
          · subst hss
            simp only [↓reduceIte, zero_add]
            by_cases h1 : 1 ≤ acc s
            · rw [min_eq_left h1]; exact (min_le_left _ _).trans (le_add_left le_rfl)
            · have hlt : acc s < 1 := lt_of_not_ge h1
              rw [min_eq_right hlt.le, add_comm]
              exact min_le_right _ _
          · simp only [hss, ↓reduceIte]
            exact (min_le_left _ _).trans (le_add_right (le_add_right le_rfl))
        · simp only [hU, ↓reduceIte]
          have hfull : ∀ t, 1 ≤ acc t + r t := by
            intro t
            by_contra hlt
            exact hU ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, lt_of_not_ge hlt⟩⟩
          set δStar := Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)
          set rem : ℝ≥0 := 1 - δStar
          set m : ℝ≥0 := minTaskCost r
          set q : ℕ := Nat.floor (rem * m)
          set rem' : ℝ≥0 := if m = 0 then rem else rem - (q : ℝ≥0) / m
          have hδ1 : δStar ≤ 1 := (phaseStep_decomp hfull).1
          have hq_rem : (q : ℝ≥0) + min 1 (rem' * r s') ≤ rem * r s' := q_add_min_rem'_le s'
          rw [Nat.cast_add, Nat.cast_one]
          by_cases hss : s = s'
          · subst hss
            simp only [↓reduceIte, zero_add]
            have hsat : 1 ≤ min 1 (acc s) + δStar * r s := by
              by_cases h1 : 1 ≤ acc s
              · rw [min_eq_left h1]; exact le_add_right le_rfl
              · have hlt : acc s < 1 := lt_of_not_ge h1
                rw [min_eq_right hlt.le]
                have hle : satFrac acc r s ≤ δStar :=
                  Finset.le_sup' (satFrac acc r) (Finset.mem_univ s)
                exact (one_le_acc_add_mul_satFrac hfull s).trans
                  (add_le_add_right (mul_le_mul_left hle _) _)
            calc (1 : ℝ≥0) + (q : ℝ≥0) + min 1 (rem' * r s)
                = 1 + ((q : ℝ≥0) + min 1 (rem' * r s)) := add_assoc _ _ _
              _ ≤ (min 1 (acc s) + δStar * r s) + rem * r s := add_le_add hsat hq_rem
              _ = min 1 (acc s) + (δStar + rem) * r s := by ring
              _ = min 1 (acc s) + r s := by rw [add_tsub_cancel_of_le hδ1, one_mul]
              _ = r s + min 1 (acc s) := add_comm _ _
          · simp only [hss, ↓reduceIte]
            have hrem_le : rem * r s' ≤ r s' := by
              calc rem * r s' ≤ 1 * r s' := mul_le_mul_left tsub_le_self _
                _ = r s' := one_mul _
            calc (1 : ℝ≥0) + (q : ℝ≥0) + min 1 (rem' * r s')
                = 1 + ((q : ℝ≥0) + min 1 (rem' * r s')) := add_assoc _ _ _
              _ ≤ 1 + r s' := add_le_add_right (hq_rem.trans hrem_le) 1
              _ ≤ 1 + r s' + min 1 (acc s) := le_add_right le_rfl
      calc ((phaseStep acc r).2 : ℝ≥0) + (remPhases (phaseStep acc r).1 rs : ℝ≥0)
          ≤ ((phaseStep acc r).2 : ℝ≥0) +
              (mtsScheduleCost s' rs ss + min 1 ((phaseStep acc r).1 s')) :=
            add_le_add_right hih _
        _ = mtsScheduleCost s' rs ss +
              (((phaseStep acc r).2 : ℝ≥0) + min 1 ((phaseStep acc r).1 s')) := by ring
        _ ≤ mtsScheduleCost s' rs ss + (mtsStepCost s r s' + min 1 (acc s)) :=
            add_le_add_right hstep _
        _ = mtsStepCost s r s' + mtsScheduleCost s' rs ss + min 1 (acc s) := by ring

/-- The number of completed phases in `σ` lower-bounds `OPT(σ)` (`main.tex:723-727`). -/
theorem remPhases_le_optCost {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (s₀ : S) (σ : List (S → ℝ≥0)) :
    (remPhases (fun _ => 0) σ : ℝ≥0∞) ≤ (unifMTSGame S s₀).optCost σ := by
  refine RAGame.le_optCost _ fun os hlen => ?_
  simp only [hlen, ↓reduceIte]
  have h := remPhases_le_mtsScheduleCost_add_min σ os (fun _ => 0) s₀ hlen
  simp only [min_zero, add_zero] at h
  exact_mod_cast h

end PhaseTracker

/-! ### `UnifMTS` algorithm, `O_{LTS}` oracle, and shared step lemmas -/

section UnifMTSDefs

/-- Continuous remaining time until state `s` reaches accumulated processing cost `1` along future
tasks `fut` starting from `a : ℝ≥0` (`⊤` if `s` never saturates before `fut` ends). -/
@[expose]
noncomputable def satTime {S : Type} (a : ℝ≥0) : List (S → ℝ≥0) → S → WithTop ℝ≥0
  | [], _ => if 1 ≤ a then (0 : ℝ≥0) else ⊤
  | r :: rs, s =>
      if 1 ≤ a then
        (0 : ℝ≥0)
      else if a + r s < 1 then
        ((1 : ℝ≥0) : WithTop ℝ≥0) + satTime (a + r s) rs s
      else
        (((1 - a) / r s : ℝ≥0) : WithTop ℝ≥0)

private theorem satTime_pos_of_lt_one {S : Type} {a : ℝ≥0} (ha : a < 1)
    (fut : List (S → ℝ≥0)) (s : S) :
    ((0 : ℝ≥0) : WithTop ℝ≥0) < satTime a fut s := by
  cases fut with
  | nil => simp [satTime, not_le.mpr ha]
  | cons r rs =>
    simp only [satTime, not_le.mpr ha, ↓reduceIte]
    split_ifs with hlt
    · match hst : satTime (a + r s) rs s with
      | ⊤ => simp
      | (x : ℝ≥0) =>
        norm_cast
        exact lt_of_lt_of_le zero_lt_one (le_add_right le_rfl)
    · have hge : 1 ≤ a + r s := le_of_not_gt hlt
      have hsub : 0 < 1 - a := tsub_pos_of_lt ha
      have hrpos : 0 < r s :=
        lt_of_lt_of_le hsub (tsub_le_iff_left.mpr (by simpa [add_comm] using hge))
      exact WithTop.coe_lt_coe.mpr (div_pos hsub hrpos)

private theorem satTime_le_one_of_sat {S : Type} {a : ℝ≥0} (r : S → ℝ≥0) (rs : List (S → ℝ≥0))
    (s : S) (hge : 1 ≤ a + r s) : satTime a (r :: rs) s ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) := by
  simp only [satTime, not_lt.mpr hge, ↓reduceIte]
  split_ifs with h1
  · exact WithTop.coe_le_coe.mpr zero_le_one
  · have hlt : a < 1 := lt_of_not_ge h1
    have hsub : 1 - a ≤ r s := tsub_le_iff_left.mpr (by simpa [add_comm] using hge)
    have hrpos : 0 < r s := lt_of_lt_of_le (tsub_pos_of_lt hlt) hsub
    exact WithTop.coe_le_coe.mpr ((div_le_one hrpos).mpr hsub)

private theorem one_lt_satTime_of_unsat {S : Type} {a : ℝ≥0} (r : S → ℝ≥0) (rs : List (S → ℝ≥0))
    (s : S) (hlt : a + r s < 1) : ((1 : ℝ≥0) : WithTop ℝ≥0) < satTime a (r :: rs) s := by
  have ha : a < 1 := lt_of_le_of_lt (le_add_right le_rfl) hlt
  simp only [satTime, not_le.mpr ha, hlt, ↓reduceIte]
  have hpos := satTime_pos_of_lt_one hlt rs s
  match hst : satTime (a + r s) rs s with
  | ⊤ => simp
  | (x : ℝ≥0) =>
    rw [hst] at hpos
    have hxpos : (0 : ℝ≥0) < x := WithTop.coe_lt_coe.mp hpos
    norm_cast
    exact lt_add_of_pos_right 1 hxpos

private theorem satTime_lt_step {S : Type} {a₁ a₂ : ℝ≥0} {r : S → ℝ≥0} {rs : List (S → ℝ≥0)}
    {s₁ s₂ : S} (h1 : a₁ + r s₁ < 1) (h2 : a₂ + r s₂ < 1)
    (hlt : satTime (a₁ + r s₁) rs s₁ < satTime (a₂ + r s₂) rs s₂) :
    satTime a₁ (r :: rs) s₁ < satTime a₂ (r :: rs) s₂ := by
  have ha1 : a₁ < 1 := lt_of_le_of_lt (le_add_right le_rfl) h1
  have ha2 : a₂ < 1 := lt_of_le_of_lt (le_add_right le_rfl) h2
  simp only [satTime, not_le.mpr ha1, not_le.mpr ha2, h1, h2, ↓reduceIte]
  match hst1 : satTime (a₁ + r s₁) rs s₁, hst2 : satTime (a₂ + r s₂) rs s₂ with
  | ⊤, _ => rw [hst1] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | (x : ℝ≥0), ⊤ =>
    rw [← WithTop.coe_add, WithTop.add_top]
    exact WithTop.coe_lt_top _
  | (x : ℝ≥0), (y : ℝ≥0) =>
    rw [hst1, hst2] at hlt
    have hxy : x < y := WithTop.coe_lt_coe.mp hlt
    norm_cast
    exact add_lt_add_right hxy 1

/-- State in `unsatStates acc r` chosen by `O_{LTS}` (`main.tex:715`): maximizes time until
saturation along `fut`. -/
noncomputable def ltsPick {S : Type} [Fintype S] (acc r : S → ℝ≥0) (fut : List (S → ℝ≥0))
    (hU : (unsatStates acc r).Nonempty) : S :=
  (Finset.exists_max_image (unsatStates acc r) (fun s => satTime (acc s + r s) fut s) hU).choose

/-- `ltsPick` lies in `unsatStates acc r` and maximizes remaining saturation time. -/
theorem ltsPick_spec {S : Type} [Fintype S] (acc r : S → ℝ≥0) (fut : List (S → ℝ≥0))
    (hU : (unsatStates acc r).Nonempty) :
    ltsPick acc r fut hU ∈ unsatStates acc r ∧
      ∀ s ∈ unsatStates acc r,
        satTime (acc s + r s) fut s ≤
          satTime (acc (ltsPick acc r fut hU) + r (ltsPick acc r fut hU)) fut
            (ltsPick acc r fut hU) :=
  (Finset.exists_max_image (unsatStates acc r)
    (fun s => satTime (acc s + r s) fut s) hU).choose_spec

/-- The `UnifMTS` algorithm (`main.tex:713`) as a randomness-oblivious `PMFRIAAlg`: reconstructs
the deterministic phase accumulator `acc` from `pastReqs`, stays if the current state stays
unsaturated, moves to `minCostState r` if the phase ends, and otherwise moves uniformly at random
among `unsatStates acc r`. -/
@[expose]
noncomputable def unifMTSAlg {S : Type} [Fintype S] [Nonempty S] (s₀ : S) :
    PMFRIAAlg (S → ℝ≥0) S where
  randStep pastReqs r pastAns :=
    let acc := runPhaseAcc pastReqs
    let cur := pastAns.getLastD s₀
    if acc cur + r cur < 1 then
      PMF.pure cur
    else if hU : (unsatStates acc r).Nonempty then
      uniformOfFinset (unsatStates acc r) hU
    else
      PMF.pure (minCostState r)

/-- The Longest-Time-to-Saturation oracle `O_{LTS}` (`main.tex:715`) for `UnifMTS`: stays when the
current state stays unsaturated, moves to `minCostState r` on phase end, and otherwise advises
`ltsPick acc r futReqs hU`. -/
@[expose]
noncomputable def oracleLTS {S : Type} [Fintype S] [Nonempty S] (s₀ : S) :
    PMFOracle (S → ℝ≥0) S where
  oracleStep pastReqs r futReqs pastAns :=
    let acc := runPhaseAcc pastReqs
    let cur := pastAns.getLastD s₀
    if acc cur + r cur < 1 then
      PMF.pure cur
    else if hU : (unsatStates acc r).Nonempty then
      PMF.pure (ltsPick acc r futReqs hU)
    else
      PMF.pure (minCostState r)

/-- Number of currently unsaturated states whose saturation time along `rs` strictly exceeds that
of `cur`. Equals `0` iff `cur` is a last-to-saturate state of the current phase. -/
@[expose]
noncomputable def outlastCount {S : Type} [Fintype S] (acc : S → ℝ≥0) (rs : List (S → ℝ≥0))
    (cur : S) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun s => acc s < 1)).filter
    (fun s => satTime (acc cur) rs cur < satTime (acc s) rs s)).card

/-- After advancing `acc` by `r` mid-phase, `outlastCount` counts states in `unsatStates acc r`
with strictly larger remaining saturation time. -/
theorem outlastCount_add_eq_card_filter {S : Type} [Fintype S] (acc r : S → ℝ≥0)
    (rs : List (S → ℝ≥0)) (s' : S) :
    outlastCount (fun t => acc t + r t) rs s' = by
      classical
      exact ((unsatStates acc r).filter (fun t =>
        satTime (acc s' + r s') rs s' < satTime (acc t + r t) rs t)).card := by
  classical
  rfl

/-- `unifMTSAlg` stays put when the current state remains unsaturated. -/
theorem unifMTSAlg_step_stay {S : Type} [Fintype S] [Nonempty S] {s₀ : S}
    {pastReqs : List (S → ℝ≥0)} {r : S → ℝ≥0} {pastAns : List S}
    (hstay : runPhaseAcc pastReqs (pastAns.getLastD s₀) + r (pastAns.getLastD s₀) < 1) :
    (unifMTSAlg s₀).randStep pastReqs r pastAns = PMF.pure (pastAns.getLastD s₀) := by
  simp only [unifMTSAlg, hstay, ↓reduceIte]

/-- `unifMTSAlg` picks uniformly from `unsatStates` on a mid-phase saturation. -/
theorem unifMTSAlg_step_mid {S : Type} [Fintype S] [Nonempty S] {s₀ : S}
    {pastReqs : List (S → ℝ≥0)} {r : S → ℝ≥0} {pastAns : List S}
    (hstay : ¬ (runPhaseAcc pastReqs (pastAns.getLastD s₀) + r (pastAns.getLastD s₀) < 1))
    (hU : (unsatStates (runPhaseAcc pastReqs) r).Nonempty) :
    (unifMTSAlg s₀).randStep pastReqs r pastAns =
      uniformOfFinset (unsatStates (runPhaseAcc pastReqs) r) hU := by
  simp only [unifMTSAlg, hstay, ↓reduceIte, dite_eq_left hU]

/-- `unifMTSAlg` jumps to `minCostState r` when the phase ends. -/
theorem unifMTSAlg_step_end {S : Type} [Fintype S] [Nonempty S] {s₀ : S}
    {pastReqs : List (S → ℝ≥0)} {r : S → ℝ≥0} {pastAns : List S}
    (hstay : ¬ (runPhaseAcc pastReqs (pastAns.getLastD s₀) + r (pastAns.getLastD s₀) < 1))
    (hU : ¬ (unsatStates (runPhaseAcc pastReqs) r).Nonempty) :
    (unifMTSAlg s₀).randStep pastReqs r pastAns = PMF.pure (minCostState r) := by
  simp only [unifMTSAlg, hstay, ↓reduceIte, dite_eq_right hU]

/-- `oracleLTS` stays put when the current state remains unsaturated. -/
theorem oracleLTS_step_stay {S : Type} [Fintype S] [Nonempty S] {s₀ : S}
    {pastReqs : List (S → ℝ≥0)} {r : S → ℝ≥0} {futReqs : List (S → ℝ≥0)} {pastAns : List S}
    (hstay : runPhaseAcc pastReqs (pastAns.getLastD s₀) + r (pastAns.getLastD s₀) < 1) :
    (oracleLTS s₀).oracleStep pastReqs r futReqs pastAns = PMF.pure (pastAns.getLastD s₀) := by
  simp only [oracleLTS, hstay, ↓reduceIte]

/-- `oracleLTS` moves to `ltsPick` on a mid-phase saturation. -/
theorem oracleLTS_step_mid {S : Type} [Fintype S] [Nonempty S] {s₀ : S}
    {pastReqs : List (S → ℝ≥0)} {r : S → ℝ≥0} {futReqs : List (S → ℝ≥0)} {pastAns : List S}
    (hstay : ¬ (runPhaseAcc pastReqs (pastAns.getLastD s₀) + r (pastAns.getLastD s₀) < 1))
    (hU : (unsatStates (runPhaseAcc pastReqs) r).Nonempty) :
    (oracleLTS s₀).oracleStep pastReqs r futReqs pastAns =
      PMF.pure (ltsPick (runPhaseAcc pastReqs) r futReqs hU) := by
  simp only [oracleLTS, hstay, ↓reduceIte, dite_eq_left hU]

/-- `oracleLTS` moves to `minCostState r` when the phase ends. -/
theorem oracleLTS_step_end {S : Type} [Fintype S] [Nonempty S] {s₀ : S}
    {pastReqs : List (S → ℝ≥0)} {r : S → ℝ≥0} {futReqs : List (S → ℝ≥0)} {pastAns : List S}
    (hstay : ¬ (runPhaseAcc pastReqs (pastAns.getLastD s₀) + r (pastAns.getLastD s₀) < 1))
    (hU : ¬ (unsatStates (runPhaseAcc pastReqs) r).Nonempty) :
    (oracleLTS s₀).oracleStep pastReqs r futReqs pastAns = PMF.pure (minCostState r) := by
  simp only [oracleLTS, hstay, ↓reduceIte, dite_eq_right hU]

/-- `outlastCount` is always at most `Fintype.card S - 1`. -/
theorem outlastCount_lt_card {S : Type} [Fintype S] (acc : S → ℝ≥0) (rs : List (S → ℝ≥0))
    (cur : S) : outlastCount acc rs cur ≤ Fintype.card S - 1 := by
  classical
  unfold outlastCount
  have hsub : ((Finset.univ.filter (fun s => acc s < 1)).filter
      (fun s => satTime (acc cur) rs cur < satTime (acc s) rs s)) ⊆ Finset.univ.erase cur := by
    intro s hs
    have hlt := (Finset.mem_filter.mp hs).2
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ s⟩
    subst h
    exact lt_irrefl _ hlt
  have hle := Finset.card_le_card hsub
  have her : (Finset.univ.erase cur).card = Fintype.card S - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ cur), Finset.card_univ]
  omega

/-- `ltsPick` attains `outlastCount = 0`. -/
theorem outlastCount_ltsPick {S : Type} [Fintype S] (acc r : S → ℝ≥0) (rs : List (S → ℝ≥0))
    (hU : (unsatStates acc r).Nonempty) :
    outlastCount (fun s => acc s + r s) rs (ltsPick acc r rs hU) = 0 := by
  classical
  unfold outlastCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hlt
  have hsU : s ∈ unsatStates acc r := by simpa [unsatStates] using hs
  exact not_lt_of_ge ((ltsPick_spec acc r rs hU).2 s hsU) hlt

/-- Staying in an unsaturated state `cur` never increases `outlastCount`. -/
theorem outlastCount_stay_le {S : Type} [Fintype S] (acc r : S → ℝ≥0) (rs : List (S → ℝ≥0))
    {cur : S} (hcur : acc cur + r cur < 1) :
    outlastCount (fun s => acc s + r s) rs cur ≤ outlastCount acc (r :: rs) cur := by
  classical
  unfold outlastCount
  refine Finset.card_le_card fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact ⟨lt_of_le_of_lt (le_add_right le_rfl) hs.1, satTime_lt_step hcur hs.1 hs.2⟩

/-- When `cur` saturates mid-phase, every remaining unsaturated state strictly outlasts `cur`. -/
theorem card_unsat_le_outlastCount {S : Type} [Fintype S] (acc r : S → ℝ≥0) (rs : List (S → ℝ≥0))
    {cur : S} (hcur : ¬ acc cur + r cur < 1) :
    (unsatStates acc r).card ≤ outlastCount acc (r :: rs) cur := by
  classical
  unfold outlastCount unsatStates
  refine Finset.card_le_card fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  refine ⟨lt_of_le_of_lt (le_add_right le_rfl) hs, ?_⟩
  exact lt_of_le_of_lt (satTime_le_one_of_sat r rs cur (le_of_not_gt hcur))
    (one_lt_satTime_of_unsat r rs s hs)

/-- When `cur` is last to saturate (`outlastCount = 0`) on a phase-ending task, `δStar * m` is at
most `1 - acc cur`. -/
theorem deltaStar_mul_minTaskCost_le_of_outlastCount_zero {S : Type} [Fintype S] [Nonempty S]
    {acc r : S → ℝ≥0} {rs : List (S → ℝ≥0)} {cur : S} (hcur_lt : acc cur < 1)
    (hfull : ∀ s, 1 ≤ acc s + r s) (hzero : outlastCount acc (r :: rs) cur = 0) :
    Finset.univ.sup' Finset.univ_nonempty (satFrac acc r) * minTaskCost r ≤ 1 - acc cur := by
  classical
  have hmax : Finset.univ.sup' Finset.univ_nonempty (satFrac acc r) ≤ satFrac acc r cur := by
    refine Finset.sup'_le _ _ fun s _ => ?_
    by_cases hs1 : 1 ≤ acc s
    · simp [satFrac, hs1]
    · have hslt : acc s < 1 := lt_of_not_ge hs1
      have hnotlt : ¬ satTime (acc cur) (r :: rs) cur < satTime (acc s) (r :: rs) s := by
        intro hlt
        have hmem : s ∈ (Finset.univ.filter (fun t => acc t < 1)).filter
            (fun t => satTime (acc cur) (r :: rs) cur < satTime (acc t) (r :: rs) t) := by
          simp [hslt, hlt]
        have hpos := Finset.card_pos.mpr ⟨s, hmem⟩
        unfold outlastCount at hzero
        omega
      have hle := le_of_not_gt hnotlt
      have hfs : satTime (acc s) (r :: rs) s = (satFrac acc r s : WithTop ℝ≥0) := by
        simp only [satTime, satFrac, not_le.mpr hslt, not_lt.mpr (hfull s), ↓reduceIte]
      have hfc : satTime (acc cur) (r :: rs) cur = (satFrac acc r cur : WithTop ℝ≥0) := by
        simp only [satTime, satFrac, not_le.mpr hcur_lt, not_lt.mpr (hfull cur), ↓reduceIte]
      rw [hfs, hfc] at hle
      exact WithTop.coe_le_coe.mp hle
  have hsub : 1 - acc cur ≤ r cur := tsub_le_iff_left.mpr (by simpa [add_comm] using hfull cur)
  have hrne : r cur ≠ 0 := ne_of_gt (lt_of_lt_of_le (tsub_pos_of_lt hcur_lt) hsub)
  have hmle : minTaskCost r ≤ r cur := Finset.inf'_le r (Finset.mem_univ cur)
  calc Finset.univ.sup' Finset.univ_nonempty (satFrac acc r) * minTaskCost r
      ≤ satFrac acc r cur * r cur := mul_le_mul' hmax hmle
    _ = 1 - acc cur := by
        simp only [satFrac, not_le.mpr hcur_lt, ↓reduceIte]
        exact div_mul_cancel₀ _ hrne

/-- Shared arithmetic identity for staying in an unsaturated state:
`r cur + (1 - (acc cur + r cur)) = 1 - acc cur`. -/
theorem mts_stay_diff {a b : ℝ≥0} (h : a + b < 1) :
    (b : ℝ≥0∞) + ((1 - (a + b) : ℝ≥0) : ℝ≥0∞) = ((1 - a : ℝ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.coe_add]
  congr 1
  apply NNReal.eq
  have ha1 : a ≤ 1 := (le_add_right le_rfl).trans h.le
  simp only [NNReal.coe_add, NNReal.coe_sub h.le, NNReal.coe_sub ha1, NNReal.coe_one]
  linarith

/-- Shared step bound for mid-phase transition to an unsaturated state `s'`. -/
theorem mts_mid_step_le_two {S : Type} [Fintype S] [DecidableEq S] {acc r : S → ℝ≥0}
    {cur s' : S} (hs' : s' ∈ unsatStates acc r) :
    (mtsStepCost cur r s' : ℝ≥0∞) + ((1 - (acc s' + r s') : ℝ≥0) : ℝ≥0∞) ≤ 2 := by
  have hs'_lt : acc s' + r s' < 1 := (Finset.mem_filter.mp hs').2
  have hd : unifDist cur s' ≤ 1 := by unfold unifDist; split_ifs <;> norm_num
  have hsum : r s' + (1 - (acc s' + r s')) ≤ 1 := by
    calc r s' + (1 - (acc s' + r s'))
        ≤ (acc s' + r s') + (1 - (acc s' + r s')) := add_le_add_left (le_add_left le_rfl) _
      _ = 1 := add_tsub_cancel_of_le hs'_lt.le
  have hnn : mtsStepCost cur r s' + (1 - (acc s' + r s')) ≤ 2 := by
    calc unifDist cur s' + r s' + (1 - (acc s' + r s'))
        = unifDist cur s' + (r s' + (1 - (acc s' + r s'))) := add_assoc _ _ _
      _ ≤ 1 + 1 := add_le_add hd hsum
      _ = 2 := by norm_num
  exact_mod_cast hnn

/-- Shared step bound for phase-ending transition to `minCostState r`. -/
theorem mts_end_step_le {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {acc r : S → ℝ≥0} (cur : S) (hU : ¬ (unsatStates acc r).Nonempty) :
    (mtsStepCost cur r (minCostState r) : ℝ≥0∞) +
      ((1 - (phaseStep acc r).1 (minCostState r) : ℝ≥0) : ℝ≥0∞) ≤
      2 + (Finset.univ.sup' Finset.univ_nonempty (satFrac acc r) * minTaskCost r : ℝ≥0) +
        (Nat.floor ((1 - Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)) *
          minTaskCost r) : ℝ≥0∞) := by
  have hfull : ∀ t, 1 ≤ acc t + r t := by
    intro t
    by_contra hlt
    exact hU ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, lt_of_not_ge hlt⟩⟩
  set δStar := Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)
  set rem : ℝ≥0 := 1 - δStar
  set m : ℝ≥0 := minTaskCost r
  set q : ℕ := Nat.floor (rem * m)
  set rem' : ℝ≥0 := if m = 0 then rem else rem - (q : ℝ≥0) / m
  have hdecomp : δStar * m + (q : ℝ≥0) + rem' * m = m := (phaseStep_decomp hfull).2
  have hd : unifDist cur (minCostState r) ≤ 1 := by unfold unifDist; split_ifs <;> norm_num
  have hrm : r (minCostState r) = m := (minCostState_spec r).1
  have hacc'_smin : (phaseStep acc r).1 (minCostState r) = rem' * m := by
    simp only [phaseStep, hU, ↓reduceIte, hrm, δStar, rem, m, q, rem']
  have hlt1 : rem' * m ≤ 1 := rem'_mul_minTaskCost_lt_one.le
  have hnn : mtsStepCost cur r (minCostState r) + (1 - rem' * m) ≤
      2 + δStar * m + (q : ℝ≥0) := by
    calc mtsStepCost cur r (minCostState r) + (1 - rem' * m)
        = unifDist cur (minCostState r) + m + (1 - rem' * m) := by rw [mtsStepCost, hrm]
      _ = unifDist cur (minCostState r) + (δStar * m + (q : ℝ≥0) + rem' * m) + (1 - rem' * m) := by
            conv_lhs => arg 1; arg 2; rw [← hdecomp]
      _ = unifDist cur (minCostState r) + (rem' * m + (1 - rem' * m)) +
            δStar * m + (q : ℝ≥0) := by ring
      _ = unifDist cur (minCostState r) + 1 + δStar * m + (q : ℝ≥0) := by
            rw [add_tsub_cancel_of_le hlt1]
      _ ≤ 1 + 1 + δStar * m + (q : ℝ≥0) :=
            add_le_add_left (add_le_add_left (add_le_add_left hd 1) _) _
      _ = 2 + δStar * m + (q : ℝ≥0) := by norm_num
  rw [hacc'_smin]
  exact_mod_cast hnn

end UnifMTSDefs

end Papers.arxiv_2302_05366
