module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synchronous Ad-Hoc Radio Network Model and the `Decay` Primitive

This module formalizes the undirected synchronous ad-hoc radio network model without collision
detection and with synchronous wake-up from Section 1.1 of Peter Davies, *Uniting General-Graph
and Geometric-Based Radio Networks via Independence Number Parametrization* (`arXiv:2303.16832`).

## Main definitions

* `Papers.arxiv_2303_16832.radioDeliver`: channel delivery rule without collision detection
  (a listening node hears a message iff exactly one neighbor transmits).
* `Papers.arxiv_2303_16832.RadioProtocol`: randomized synchronous ad-hoc radio network protocol
  with independent per-node private randomness, sequential composition (`RadioProtocol.seq`),
  and round-alternating time multiplexing (`RadioProtocol.interleave`).
* `Papers.arxiv_2303_16832.decayProtocol`: the classic Bar-Yehuda–Goldreich–Itai `Decay`
  protocol (Algorithm `alg:decay`, `main.tex:470-476`).

## Main results

* `Papers.arxiv_2303_16832.RadioProtocol.seq_run`: exact distributional law of sequential
  protocol composition.
* `Papers.arxiv_2303_16832.prob_radioDeliver_isSome_bernoulli`: exact single-round hearing
  probability under independent per-node Bernoulli transmissions.
* `Papers.arxiv_2303_16832.decayProtocol_informs_neighbors_whp`: Claim `clm:decay`
  (`main.tex:480-482`), showing `O(log n)` iterations of `Decay` inform all neighbors of an
  active set `S` with high probability.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset
open scoped ENNReal NNReal

section AnalyticHelpers

/-- Elementary secant bound `4 ^ (-x) ≤ 1 - x` on `[0, 1 / 2]`, used in Lemma `lem:EED` and
Lemma `lem:goldengood` of `arXiv:2303.16832`. -/
theorem four_rpow_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (4 : ℝ) ^ (-x) ≤ 1 - x := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (-Real.log 4 * t)) := by
    have hc : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    have harg : -Real.log 4 * (u * a + v * b) =
        u * (-Real.log 4 * a) + v * (-Real.log 4 * b) := by ring
    rw [harg]
    simpa only [smul_eq_mul] using hc.2 trivial trivial hu hv huv
  have hrew : (4 : ℝ) ^ (-x) = Real.exp (-Real.log 4 * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring_nf
  rw [hrew]
  have hu : 0 ≤ 1 - 2 * x := by linarith
  have hv : 0 ≤ 2 * x := by linarith
  have huv : (1 - 2 * x) + 2 * x = 1 := by ring
  have hx_eq : x = (1 - 2 * x) * 0 + (2 * x) * (1 / 2) := by ring
  calc
    Real.exp (-Real.log 4 * x)
        = Real.exp (-Real.log 4 * ((1 - 2 * x) * 0 + (2 * x) * (1 / 2))) := by
            rw [← hx_eq]
    _ ≤ (1 - 2 * x) * Real.exp (-Real.log 4 * 0) +
          (2 * x) * Real.exp (-Real.log 4 * (1 / 2)) := by
            simpa only [smul_eq_mul] using hconv.2 trivial trivial hu hv huv
    _ = 1 - x := by
      have h0 : Real.exp (-Real.log 4 * 0) = 1 := by simp
      have hhalf : Real.exp (-Real.log 4 * (1 / 2)) = 1 / 2 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]
        have harg : -((2 : ℕ) * Real.log 2) * (1 / 2) = -Real.log 2 := by
          push_cast; ring
        rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      rw [h0, hhalf]
      ring

/-- Elementary inequality `1 - x ≤ exp (-x)` for all real `x`. -/
theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Product lower bound `4 ^ (-∑ p) ≤ ∏ (1 - p)` when all `p u ∈ [0, 1 / 2]`. -/
theorem four_rpow_neg_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1 / 2) :
    (4 : ℝ) ^ (-∑ i ∈ s, p i) ≤ ∏ i ∈ s, (1 - p i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_add,
      Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    have hpa0 : 0 ≤ p a := hp0 a (Finset.mem_insert_self a t)
    have hpa1 : p a ≤ 1 / 2 := hp1 a (Finset.mem_insert_self a t)
    have h1 : (4 : ℝ) ^ (-p a) ≤ 1 - p a := four_rpow_neg_le_one_sub hpa0 hpa1
    have h2 : (4 : ℝ) ^ (-∑ i ∈ t, p i) ≤ ∏ i ∈ t, (1 - p i) :=
      ih (fun i hi ↦ hp0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hp1 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul h1 h2 (by positivity) (by linarith)

/-- Product upper bound `∏ (1 - p) ≤ exp (-∑ p)` when all `p u ≤ 1`. -/
theorem prod_one_sub_le_exp_neg_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp1 : ∀ i ∈ s, p i ≤ 1) :
    ∏ i ∈ s, (1 - p i) ≤ Real.exp (-∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_add, Real.exp_add]
    have hpa : 0 ≤ 1 - p a := by linarith [hp1 a (Finset.mem_insert_self a t)]
    have hprod_nonneg : 0 ≤ ∏ i ∈ t, (1 - p i) :=
      Finset.prod_nonneg fun i hi ↦ by linarith [hp1 i (Finset.mem_insert_of_mem hi)]
    exact mul_le_mul (one_sub_le_exp_neg (p a))
      (ih fun i hi ↦ hp1 i (Finset.mem_insert_of_mem hi)) hprod_nonneg (by positivity)

/-- Bernoulli `PMF Bool` with success probability clamped to `[0, 1]`. -/
noncomputable def bernoulliReal (p : ℝ) : PMF Bool :=
  let q : ℝ := min (max p 0) 1
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    have hq0 : 0 ≤ q := le_min (le_max_right p 0) zero_le_one
    have hq1 : q ≤ 1 := min_le_right (max p 0) 1
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (by linarith)]
    simp)

theorem bernoulliReal_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliReal p true = ENNReal.ofReal p := by
  have h1 : max p 0 = p := max_eq_left hp0
  have h2 : min (max p 0) 1 = p := by rw [h1]; exact min_eq_left hp1
  simp [bernoulliReal, PMF.ofFintype_apply, h2]

theorem bernoulliReal_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliReal p false = ENNReal.ofReal (1 - p) := by
  have h1 : max p 0 = p := max_eq_left hp0
  have h2 : min (max p 0) 1 = p := by rw [h1]; exact min_eq_left hp1
  simp [bernoulliReal, PMF.ofFintype_apply, h2]

theorem bernoulliReal_true_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliReal p true).toReal = p := by
  rw [bernoulliReal_true hp0 hp1, ENNReal.toReal_ofReal hp0]

theorem bernoulliReal_false_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliReal p false).toReal = 1 - p := by
  rw [bernoulliReal_false hp0 hp1, ENNReal.toReal_ofReal (by linarith)]

end AnalyticHelpers

section Channel

/-- Radio network channel delivery rule without collision detection: a node `v` hears `some m`
iff `v` is listening (`tx v = none`) and there exists a unique neighbor `u` of `v` in `G` that
transmits (`tx u = some m`). Silence and collisions both deliver `none`. -/
noncomputable def radioDeliver {V M : Type*} (G : SimpleGraph V) (tx : V → Option M) (v : V) :
    Option M := by
  classical
  exact match tx v with
    | some _ => none
    | none =>
      if h : ∃! u : V, G.Adj v u ∧ (tx u).isSome then
        tx (Classical.choose h)
      else
        none

/-- A node that transmits during a round hears nothing. -/
theorem radioDeliver_of_tx_some {V M : Type*} (G : SimpleGraph V) (tx : V → Option M) {v : V}
    {m : M} (hv : tx v = some m) : radioDeliver G tx v = none := by
  simp [radioDeliver, hv]

/-- Exact characterization of when a node hears `some m` on the radio channel. -/
theorem radioDeliver_eq_some_iff {V M : Type*} (G : SimpleGraph V) (tx : V → Option M) (v : V)
    (m : M) :
    radioDeliver G tx v = some m ↔
      tx v = none ∧ ∃ u, G.Adj v u ∧ tx u = some m ∧
        ∀ w, G.Adj v w → (tx w).isSome → w = u := by
  classical
  constructor
  · intro h
    unfold radioDeliver at h
    cases htv : tx v with
    | some m0 => simp [htv] at h
    | none =>
      simp only [htv] at h
      split_ifs at h with hex
      refine ⟨rfl, Classical.choose hex, (Classical.choose_spec hex).1.1, h, ?_⟩
      intro w hvw htw
      exact (Classical.choose_spec hex).2 w ⟨hvw, htw⟩
  · rintro ⟨hv, u, hvu, htu, huniq⟩
    have hex : ∃! x : V, G.Adj v x ∧ (tx x).isSome :=
      ⟨u, ⟨hvu, by simp [htu]⟩, fun w hw ↦ huniq w hw.1 hw.2⟩
    unfold radioDeliver
    simp only [hv, hex, ↓reduceDIte]
    have hch : u = Classical.choose hex := (Classical.choose_spec hex).2 u ⟨hvu, by simp [htu]⟩
    rw [← hch, htu]

/-- Exact characterization of when a node hears any message on the radio channel. -/
theorem radioDeliver_isSome_iff {V M : Type*} (G : SimpleGraph V) (tx : V → Option M) (v : V) :
    (radioDeliver G tx v).isSome ↔
      tx v = none ∧ ∃! u : V, G.Adj v u ∧ (tx u).isSome := by
  constructor
  · intro h
    rcases Option.isSome_iff_exists.mp h with ⟨m, hm⟩
    rcases (radioDeliver_eq_some_iff G tx v m).mp hm with ⟨hv, u, hvu, htu, huniq⟩
    exact ⟨hv, u, ⟨hvu, by simp [htu]⟩, fun w hw ↦ huniq w hw.1 hw.2⟩
  · rintro ⟨hv, u, ⟨hvu, htu⟩, huniq⟩
    rcases Option.isSome_iff_exists.mp htu with ⟨m, hm⟩
    have hdel : radioDeliver G tx v = some m :=
      (radioDeliver_eq_some_iff G tx v m).mpr
        ⟨hv, u, hvu, hm, fun w hvw htw ↦ huniq w ⟨hvw, htw⟩⟩
    simp [hdel]

/-- If `v` listens and `u` is the unique transmitting neighbor of `v`, then `v` hears `u`'s
message. -/
theorem radioDeliver_of_unique {V M : Type*} (G : SimpleGraph V) (tx : V → Option M) {v u : V}
    {m : M} (hv : tx v = none) (hvu : G.Adj v u) (htu : tx u = some m)
    (huniq : ∀ w, G.Adj v w → (tx w).isSome → w = u) :
    radioDeliver G tx v = some m :=
  (radioDeliver_eq_some_iff G tx v m).mpr ⟨hv, u, hvu, htu, huniq⟩

/-- If no neighbor of `v` transmits, then `v` hears nothing. -/
theorem radioDeliver_of_no_neighbor {V M : Type*} (G : SimpleGraph V) (tx : V → Option M) {v : V}
    (h : ∀ u, G.Adj v u → tx u = none) : radioDeliver G tx v = none := by
  cases hdel : radioDeliver G tx v with
  | none => rfl
  | some m =>
    rcases (radioDeliver_eq_some_iff G tx v m).mp hdel with ⟨_, u, hvu, htu, _⟩
    rw [h u hvu] at htu
    simp at htu

/-- If two distinct neighbors of `v` transmit simultaneously, a collision occurs and `v` hears
nothing (no collision detection). -/
theorem radioDeliver_of_collision {V M : Type*} (G : SimpleGraph V) (tx : V → Option M)
    {v u₁ u₂ : V} (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂) (hne : u₁ ≠ u₂)
    (ht₁ : (tx u₁).isSome) (ht₂ : (tx u₂).isSome) :
    radioDeliver G tx v = none := by
  cases hdel : radioDeliver G tx v with
  | none => rfl
  | some m =>
    rcases (radioDeliver_eq_some_iff G tx v m).mp hdel with ⟨_, u, _, _, huniq⟩
    have e₁ : u₁ = u := huniq u₁ h₁ ht₁
    have e₂ : u₂ = u := huniq u₂ h₂ ht₂
    exact (hne (e₁.trans e₂.symm)).elim

/-- Channel delivery at `v` depends only on the transmissions of `v` and its neighbors in `G`. -/
theorem radioDeliver_congr {V M : Type*} (G : SimpleGraph V) {tx₁ tx₂ : V → Option M} {v : V}
    (hv : tx₁ v = tx₂ v) (hN : ∀ u, G.Adj v u → tx₁ u = tx₂ u) :
    radioDeliver G tx₁ v = radioDeliver G tx₂ v := by
  cases h₁ : radioDeliver G tx₁ v with
  | some m =>
    symm
    rcases (radioDeliver_eq_some_iff G tx₁ v m).mp h₁ with ⟨htv, u, hvu, htu, huniq⟩
    refine (radioDeliver_eq_some_iff G tx₂ v m).mpr ⟨hv ▸ htv, u, hvu, hN u hvu ▸ htu, ?_⟩
    intro w hvw htw
    exact huniq w hvw (hN w hvw ▸ htw)
  | none =>
    cases h₂ : radioDeliver G tx₂ v with
    | none => rfl
    | some m =>
      rcases (radioDeliver_eq_some_iff G tx₂ v m).mp h₂ with ⟨htv, u, hvu, htu, huniq⟩
      have h₁' : radioDeliver G tx₁ v = some m :=
        (radioDeliver_eq_some_iff G tx₁ v m).mpr
          ⟨hv.symm ▸ htv, u, hvu, (hN u hvu).symm ▸ htu,
            fun w hvw htw ↦ huniq w hvw ((hN w hvw).symm ▸ htw)⟩
      rw [h₁] at h₁'
      simp at h₁'

/-- Mapping messages commutes with `radioDeliver`. -/
theorem radioDeliver_map {V M₁ M₂ : Type*} (G : SimpleGraph V) (f : M₁ → M₂)
    (tx : V → Option M₁) (v : V) :
    radioDeliver G (fun u ↦ (tx u).map f) v = (radioDeliver G tx v).map f := by
  cases h : radioDeliver G tx v with
  | some m =>
    rcases (radioDeliver_eq_some_iff G tx v m).mp h with ⟨htv, u, hvu, htu, huniq⟩
    refine (radioDeliver_eq_some_iff G _ v (f m)).mpr
      ⟨by simp [htv], u, hvu, by simp [htu], ?_⟩
    intro w hvw htw
    exact huniq w hvw (by simpa using htw)
  | none =>
    cases h₂ : radioDeliver G (fun u ↦ (tx u).map f) v with
    | none => rfl
    | some m₂ =>
      rcases (radioDeliver_eq_some_iff G _ v m₂).mp h₂ with ⟨htv, u, hvu, htu, huniq⟩
      have htv₁ : tx v = none := by
        cases htv' : tx v with
        | none => rfl
        | some _ => simp [htv'] at htv
      cases htu' : tx u with
      | none => simp [htu'] at htu
      | some m₁ =>
        have h₁ : radioDeliver G tx v = some m₁ :=
          (radioDeliver_eq_some_iff G tx v m₁).mpr
            ⟨htv₁, u, hvu, htu', fun w hvw htw ↦ huniq w hvw (by simpa using htw)⟩
        rw [h] at h₁
        simp at h₁

end Channel

section Protocol

/-- A randomized synchronous ad-hoc radio network protocol without collision detection.
In each round `r`, every node independently draws local randomness `c` from `coin r s` (in a
finite type `R`) using only its local state `s` (without knowledge of `G`, its degree, or its
neighbors), transmits `send r s c` (`none` = listen, `some m` = transmit `m`), receives
`heard = radioDeliver G tx v`, and updates its state via `recv r s c heard`. -/
structure RadioProtocol (I S R M O : Type*) where
  /-- Initial local state from local input. -/
  init : I → S
  /-- Finite private-randomness distribution for round `r` in local state `s`. -/
  coin : ℕ → S → PMF R
  /-- Channel action (`none` = listen, `some m` = transmit `m`). -/
  send : ℕ → S → R → Option M
  /-- Deterministic local state update from channel feedback. -/
  recv : ℕ → S → R → Option M → S
  /-- Final local output extracted from local state. -/
  output : S → O

/-- One synchronous radio network round of protocol `P` at round index `r` on graph `G`. -/
noncomputable def RadioProtocol.step {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (r : ℕ) (cfg : V → S) : PMF (V → S) :=
  (Cslib.Probability.PMF.pi fun v ↦ P.coin r (cfg v)).map fun coins v ↦
    P.recv r (cfg v) (coins v) (radioDeliver G (fun w ↦ P.send r (cfg w) (coins w)) v)

/-- State distribution of protocol `P` on `G` from inputs `x` after `T` synchronous rounds. -/
noncomputable def RadioProtocol.runState {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) : ℕ → PMF (V → S)
  | 0 => PMF.pure (fun v ↦ P.init (x v))
  | T + 1 => (P.runState G x T).bind (P.step G T)

/-- Output distribution of protocol `P` on `G` from inputs `x` after `T` synchronous rounds. -/
noncomputable def RadioProtocol.run {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (T : ℕ) : PMF (V → O) :=
  (P.runState G x T).map (fun cfg v ↦ P.output (cfg v))

@[simp]
theorem RadioProtocol.runState_zero {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) :
    P.runState G x 0 = PMF.pure (fun v ↦ P.init (x v)) := by
  rw [RadioProtocol.runState]

@[simp]
theorem RadioProtocol.runState_succ {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (T : ℕ) :
    P.runState G x (T + 1) = (P.runState G x T).bind (P.step G T) := by
  rw [RadioProtocol.runState]

/-- Semantic characterization of `RadioProtocol.step` as a map over independent per-node coin
flips `Cslib.Probability.PMF.pi`. -/
theorem RadioProtocol.step_eq_map_pi {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (r : ℕ) (cfg : V → S) :
    P.step G r cfg =
      (Cslib.Probability.PMF.pi fun v ↦ P.coin r (cfg v)).map fun coins v ↦
        P.recv r (cfg v) (coins v) (radioDeliver G (fun w ↦ P.send r (cfg w) (coins w)) v) := by
  rw [RadioProtocol.step]

/-- Semantic characterization of `RadioProtocol.run` as mapping `P.output` over `runState`. -/
theorem RadioProtocol.run_eq_map_runState {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (T : ℕ) :
    P.run G x T = (P.runState G x T).map (fun cfg v ↦ P.output (cfg v)) := by
  rw [RadioProtocol.run]

/-- Post-composing the local output function of a radio protocol. -/
def RadioProtocol.mapOutput {I S R M O O' : Type*} (P : RadioProtocol I S R M O) (f : O → O') :
    RadioProtocol I S R M O' where
  init := P.init
  coin := P.coin
  send := P.send
  recv := P.recv
  output s := f (P.output s)

/-- Pre-composing the local input function of a radio protocol. -/
def RadioProtocol.comapInput {I I' S R M O : Type*} (P : RadioProtocol I S R M O) (f : I' → I) :
    RadioProtocol I' S R M O where
  init i := P.init (f i)
  coin := P.coin
  send := P.send
  recv := P.recv
  output := P.output

theorem RadioProtocol.mapOutput_init {I S R M O O' : Type*} (P : RadioProtocol I S R M O)
    (f : O → O') (i : I) : (P.mapOutput f).init i = P.init i := by rw [RadioProtocol.mapOutput]

theorem RadioProtocol.mapOutput_coin {I S R M O O' : Type*} (P : RadioProtocol I S R M O)
    (f : O → O') (r : ℕ) (s : S) : (P.mapOutput f).coin r s = P.coin r s := by
  rw [RadioProtocol.mapOutput]

theorem RadioProtocol.mapOutput_send {I S R M O O' : Type*} (P : RadioProtocol I S R M O)
    (f : O → O') (r : ℕ) (s : S) (c : R) : (P.mapOutput f).send r s c = P.send r s c := by
  rw [RadioProtocol.mapOutput]

theorem RadioProtocol.mapOutput_recv {I S R M O O' : Type*} (P : RadioProtocol I S R M O)
    (f : O → O') (r : ℕ) (s : S) (c : R) (h : Option M) :
    (P.mapOutput f).recv r s c h = P.recv r s c h := by rw [RadioProtocol.mapOutput]

theorem RadioProtocol.mapOutput_output {I S R M O O' : Type*} (P : RadioProtocol I S R M O)
    (f : O → O') (s : S) : (P.mapOutput f).output s = f (P.output s) := by
  rw [RadioProtocol.mapOutput]

theorem RadioProtocol.comapInput_init {I I' S R M O : Type*} (P : RadioProtocol I S R M O)
    (f : I' → I) (i : I') : (P.comapInput f).init i = P.init (f i) := by
  rw [RadioProtocol.comapInput]

theorem RadioProtocol.comapInput_coin {I I' S R M O : Type*} (P : RadioProtocol I S R M O)
    (f : I' → I) (r : ℕ) (s : S) : (P.comapInput f).coin r s = P.coin r s := by
  rw [RadioProtocol.comapInput]

theorem RadioProtocol.comapInput_send {I I' S R M O : Type*} (P : RadioProtocol I S R M O)
    (f : I' → I) (r : ℕ) (s : S) (c : R) : (P.comapInput f).send r s c = P.send r s c := by
  rw [RadioProtocol.comapInput]

theorem RadioProtocol.comapInput_recv {I I' S R M O : Type*} (P : RadioProtocol I S R M O)
    (f : I' → I) (r : ℕ) (s : S) (c : R) (h : Option M) :
    (P.comapInput f).recv r s c h = P.recv r s c h := by rw [RadioProtocol.comapInput]

theorem RadioProtocol.comapInput_output {I I' S R M O : Type*} (P : RadioProtocol I S R M O)
    (f : I' → I) (s : S) : (P.comapInput f).output s = P.output s := by
  rw [RadioProtocol.comapInput]

theorem RadioProtocol.mapOutput_run {V I S R M O O' : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (f : O → O') (G : SimpleGraph V) (x : V → I) (T : ℕ) :
    (P.mapOutput f).run G x T = (P.run G x T).map (fun y v ↦ f (y v)) := by
  have hst : (P.mapOutput f).runState G x T = P.runState G x T := by
    induction T with
    | zero => rw [runState_zero, runState_zero]; rfl
    | succ T ih =>
      rw [runState_succ, runState_succ, ih]
      rfl
  rw [RadioProtocol.run, RadioProtocol.run, hst, PMF.map_comp]
  rfl

theorem RadioProtocol.comapInput_run {V I I' S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (f : I' → I) (G : SimpleGraph V) (x : V → I') (T : ℕ) :
    (P.comapInput f).run G x T = P.run G (f ∘ x) T := by
  have hst : (P.comapInput f).runState G x T = P.runState G (f ∘ x) T := by
    induction T with
    | zero => rw [runState_zero, runState_zero]; rfl
    | succ T ih =>
      rw [runState_succ, runState_succ, ih]
      rfl
  rw [RadioProtocol.run, RadioProtocol.run, hst]
  rfl

/-- Sequential composition of radio protocols: run `A` for `t₁` rounds, feed each node's output
of `A` as local input to `B`, and then run `B`. -/
noncomputable def RadioProtocol.seq {I S₁ R₁ M₁ O₁ S₂ R₂ M₂ O₂ : Type*}
    (A : RadioProtocol I S₁ R₁ M₁ O₁) (t₁ : ℕ) (B : RadioProtocol O₁ S₂ R₂ M₂ O₂) :
    RadioProtocol I (S₁ ⊕ S₂) (R₁ ⊕ R₂) (M₁ ⊕ M₂) O₂ where
  init i := Sum.inl (A.init i)
  coin r s :=
    if r < t₁ then
      match s with
      | Sum.inl s₁ => (A.coin r s₁).map Sum.inl
      | Sum.inr s₂ => (B.coin 0 s₂).map Sum.inr
    else
      let s₂ := match s with
        | Sum.inl s₁ => B.init (A.output s₁)
        | Sum.inr s₂ => s₂
      (B.coin (r - t₁) s₂).map Sum.inr
  send r s c :=
    if r < t₁ then
      match s, c with
      | Sum.inl s₁, Sum.inl c₁ => (A.send r s₁ c₁).map Sum.inl
      | _, _ => none
    else
      let s₂ := match s with
        | Sum.inl s₁ => B.init (A.output s₁)
        | Sum.inr s₂ => s₂
      match c with
      | Sum.inr c₂ => (B.send (r - t₁) s₂ c₂).map Sum.inr
      | Sum.inl _ => none
  recv r s c heard :=
    if r < t₁ then
      match s, c with
      | Sum.inl s₁, Sum.inl c₁ =>
          let h₁ := heard.bind fun m ↦ match m with | Sum.inl m₁ => some m₁ | Sum.inr _ => none
          Sum.inl (A.recv r s₁ c₁ h₁)
      | s, _ => s
    else
      let s₂ := match s with
        | Sum.inl s₁ => B.init (A.output s₁)
        | Sum.inr s₂ => s₂
      let h₂ := heard.bind fun m ↦ match m with | Sum.inr m₂ => some m₂ | Sum.inl _ => none
      match c with
      | Sum.inr c₂ => Sum.inr (B.recv (r - t₁) s₂ c₂ h₂)
      | Sum.inl _ => Sum.inr s₂
  output s :=
    match s with
    | Sum.inl s₁ => B.output (B.init (A.output s₁))
    | Sum.inr s₂ => B.output s₂

theorem RadioProtocol.seq_init {I S₁ R₁ M₁ O₁ S₂ R₂ M₂ O₂ : Type*}
    (A : RadioProtocol I S₁ R₁ M₁ O₁) (t₁ : ℕ) (B : RadioProtocol O₁ S₂ R₂ M₂ O₂) (i : I) :
    (A.seq t₁ B).init i = Sum.inl (A.init i) := by rw [RadioProtocol.seq]

theorem RadioProtocol.seq_coin {I S₁ R₁ M₁ O₁ S₂ R₂ M₂ O₂ : Type*}
    (A : RadioProtocol I S₁ R₁ M₁ O₁) (t₁ : ℕ) (B : RadioProtocol O₁ S₂ R₂ M₂ O₂)
    (r : ℕ) (s : S₁ ⊕ S₂) :
    (A.seq t₁ B).coin r s =
      if r < t₁ then
        match s with
        | Sum.inl s₁ => (A.coin r s₁).map Sum.inl
        | Sum.inr s₂ => (B.coin 0 s₂).map Sum.inr
      else
        let s₂ := match s with | Sum.inl s₁ => B.init (A.output s₁) | Sum.inr s₂ => s₂
        (B.coin (r - t₁) s₂).map Sum.inr := by rw [RadioProtocol.seq]; rfl

theorem RadioProtocol.seq_send {I S₁ R₁ M₁ O₁ S₂ R₂ M₂ O₂ : Type*}
    (A : RadioProtocol I S₁ R₁ M₁ O₁) (t₁ : ℕ) (B : RadioProtocol O₁ S₂ R₂ M₂ O₂)
    (r : ℕ) (s : S₁ ⊕ S₂) (c : R₁ ⊕ R₂) :
    (A.seq t₁ B).send r s c =
      if r < t₁ then
        match s, c with
        | Sum.inl s₁, Sum.inl c₁ => (A.send r s₁ c₁).map Sum.inl
        | _, _ => none
      else
        let s₂ := match s with | Sum.inl s₁ => B.init (A.output s₁) | Sum.inr s₂ => s₂
        match c with
        | Sum.inr c₂ => (B.send (r - t₁) s₂ c₂).map Sum.inr
        | Sum.inl _ => none := by rw [RadioProtocol.seq]; rfl

theorem RadioProtocol.seq_recv {I S₁ R₁ M₁ O₁ S₂ R₂ M₂ O₂ : Type*}
    (A : RadioProtocol I S₁ R₁ M₁ O₁) (t₁ : ℕ) (B : RadioProtocol O₁ S₂ R₂ M₂ O₂)
    (r : ℕ) (s : S₁ ⊕ S₂) (c : R₁ ⊕ R₂) (heard : Option (M₁ ⊕ M₂)) :
    (A.seq t₁ B).recv r s c heard =
      if r < t₁ then
        match s, c with
        | Sum.inl s₁, Sum.inl c₁ =>
            let h₁ := heard.bind fun m ↦ match m with | Sum.inl m₁ => some m₁ | Sum.inr _ => none
            Sum.inl (A.recv r s₁ c₁ h₁)
        | s, _ => s
      else
        let s₂ := match s with | Sum.inl s₁ => B.init (A.output s₁) | Sum.inr s₂ => s₂
        let h₂ := heard.bind fun m ↦ match m with | Sum.inr m₂ => some m₂ | Sum.inl _ => none
        match c with
        | Sum.inr c₂ => Sum.inr (B.recv (r - t₁) s₂ c₂ h₂)
        | Sum.inl _ => Sum.inr s₂ := by rw [RadioProtocol.seq]; rfl

theorem RadioProtocol.seq_output {I S₁ R₁ M₁ O₁ S₂ R₂ M₂ O₂ : Type*}
    (A : RadioProtocol I S₁ R₁ M₁ O₁) (t₁ : ℕ) (B : RadioProtocol O₁ S₂ R₂ M₂ O₂)
    (s : S₁ ⊕ S₂) :
    (A.seq t₁ B).output s =
      match s with
      | Sum.inl s₁ => B.output (B.init (A.output s₁))
      | Sum.inr s₂ => B.output s₂ := by rw [RadioProtocol.seq]; rfl

private theorem option_bind_inl {M₁ M₂ : Type*} (o : Option M₁) :
    (o.map (Sum.inl : M₁ → M₁ ⊕ M₂)).bind
      (fun m ↦ match m with | Sum.inl m₁ => some m₁ | Sum.inr _ => none) = o := by
  cases o <;> rfl

private theorem option_bind_inr {M₁ M₂ : Type*} (o : Option M₂) :
    (o.map (Sum.inr : M₂ → M₁ ⊕ M₂)).bind
      (fun m ↦ match m with | Sum.inr m₂ => some m₂ | Sum.inl _ => none) = o := by
  cases o <;> rfl

private theorem RadioProtocol.seq_runState_le {V I S₁ R₁ M₁ O₁ S₂ R₂ M₂ O₂ : Type*}
    [Fintype V] [Finite R₁] [Finite R₂]
    (A : RadioProtocol I S₁ R₁ M₁ O₁) (t₁ : ℕ) (B : RadioProtocol O₁ S₂ R₂ M₂ O₂)
    (G : SimpleGraph V) (x : V → I) :
    ∀ k ≤ t₁,
      (A.seq t₁ B).runState G x k = (A.runState G x k).map (fun cfg v ↦ Sum.inl (cfg v)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [RadioProtocol.seq]
  | succ k ih =>
    intro hk
    have hk_lt : k < t₁ := Nat.lt_of_succ_le hk
    rw [RadioProtocol.runState_succ, ih (Nat.le_of_lt hk_lt), PMF.bind_map,
      RadioProtocol.runState_succ, PMF.map_bind]
    congr 1
    funext cfg
    simp only [RadioProtocol.step, RadioProtocol.seq, hk_lt, ↓reduceIte, Function.comp_def]
    rw [Cslib.Probability.PMF.pi_map (fun v ↦ A.coin k (cfg v)) (fun _ ↦ Sum.inl), PMF.map_comp,
      PMF.map_comp]
    congr 1
    funext coins
    funext v
    simp only [Function.comp_def, radioDeliver_map, option_bind_inl]

private theorem RadioProtocol.seq_runState_add {V I S₁ R₁ M₁ O₁ S₂ R₂ M₂ O₂ : Type*}
    [Fintype V] [Finite R₁] [Finite R₂]
    (A : RadioProtocol I S₁ R₁ M₁ O₁) (t₁ : ℕ) (B : RadioProtocol O₁ S₂ R₂ M₂ O₂)
    (G : SimpleGraph V) (x : V → I) :
    ∀ t₂ : ℕ, 0 < t₂ →
      (A.seq t₁ B).runState G x (t₁ + t₂) =
        ((A.run G x t₁).bind (fun y ↦ B.runState G y t₂)).map (fun cfg v ↦ Sum.inr (cfg v)) := by
  intro t₂
  induction t₂ with
  | zero => intro h; exact (Nat.lt_irrefl 0 h).elim
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      rw [show t₁ + (0 + 1) = t₁ + 1 by omega, RadioProtocol.runState_succ,
        RadioProtocol.seq_runState_le A t₁ B G x t₁ le_rfl, PMF.bind_map]
      simp only [RadioProtocol.run, PMF.bind_map, RadioProtocol.runState_succ,
        RadioProtocol.runState_zero, PMF.pure_bind, PMF.map_bind]
      congr 1
      funext cfg
      simp only [RadioProtocol.step, RadioProtocol.seq, lt_irrefl, ↓reduceIte, Nat.sub_self,
        Function.comp_def]
      rw [Cslib.Probability.PMF.pi_map (fun v ↦ B.coin 0 (B.init (A.output (cfg v))))
        (fun _ ↦ Sum.inr), PMF.map_comp, PMF.map_comp]
      congr 1
      funext coins
      funext v
      simp only [Function.comp_def, radioDeliver_map, option_bind_inr]
    | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      have hle : ¬ (t₁ + (m + 1) < t₁) := by omega
      have hsub : t₁ + (m + 1) - t₁ = m + 1 := by omega
      rw [show t₁ + (m + 1 + 1) = (t₁ + (m + 1)) + 1 by omega, RadioProtocol.runState_succ,
        ih hpos, PMF.bind_map, PMF.bind_bind]
      rw [PMF.map_bind]
      congr 1
      funext y
      conv_rhs => rw [RadioProtocol.runState_succ, PMF.map_bind]
      congr 1
      funext cfg
      simp only [RadioProtocol.step, RadioProtocol.seq, hle, ↓reduceIte, hsub, Function.comp_def]
      rw [Cslib.Probability.PMF.pi_map (fun v ↦ B.coin (m + 1) (cfg v)) (fun _ ↦ Sum.inr),
        PMF.map_comp, PMF.map_comp]
      congr 1
      funext coins
      funext v
      simp only [Function.comp_def, radioDeliver_map, option_bind_inr]

/-- Exact distributional law of sequential radio protocol composition `A.seq t₁ B`. -/
theorem RadioProtocol.seq_run {V I S₁ R₁ M₁ O₁ S₂ R₂ M₂ O₂ : Type*}
    [Fintype V] [Finite R₁] [Finite R₂]
    (A : RadioProtocol I S₁ R₁ M₁ O₁) (t₁ : ℕ) (B : RadioProtocol O₁ S₂ R₂ M₂ O₂)
    (G : SimpleGraph V) (x : V → I) (t₂ : ℕ) :
    (A.seq t₁ B).run G x (t₁ + t₂) = (A.run G x t₁).bind (fun y ↦ B.run G y t₂) := by
  cases t₂ with
  | zero =>
    rw [Nat.add_zero, RadioProtocol.run, RadioProtocol.seq_runState_le A t₁ B G x t₁ le_rfl,
      PMF.map_comp, RadioProtocol.run, PMF.bind_map]
    simp only [RadioProtocol.run, RadioProtocol.runState_zero, PMF.pure_map, Function.comp_def,
      RadioProtocol.seq]
    rw [← PMF.bind_pure_comp]
    rfl
  | succ k =>
    rw [RadioProtocol.run,
      RadioProtocol.seq_runState_add A t₁ B G x (k + 1) (Nat.succ_pos k),
      PMF.map_comp, PMF.map_bind]
    congr 1

/-- Round-alternating time multiplexing of two radio protocols sharing state `S`:
even rounds `2 * r` execute round `r` of `A` and odd rounds `2 * r + 1` execute round `r` of `B`. -/
noncomputable def RadioProtocol.interleave {I S R₁ R₂ M₁ M₂ O : Type*}
    (A : RadioProtocol I S R₁ M₁ O) (B : RadioProtocol I S R₂ M₂ O) :
    RadioProtocol I S (R₁ ⊕ R₂) (M₁ ⊕ M₂) O where
  init := A.init
  coin r s :=
    if r % 2 = 0 then (A.coin (r / 2) s).map Sum.inl
    else (B.coin (r / 2) s).map Sum.inr
  send r s c :=
    if r % 2 = 0 then
      match c with | Sum.inl c₁ => (A.send (r / 2) s c₁).map Sum.inl | Sum.inr _ => none
    else
      match c with | Sum.inr c₂ => (B.send (r / 2) s c₂).map Sum.inr | Sum.inl _ => none
  recv r s c heard :=
    if r % 2 = 0 then
      let h₁ := heard.bind fun m ↦ match m with | Sum.inl m₁ => some m₁ | Sum.inr _ => none
      match c with | Sum.inl c₁ => A.recv (r / 2) s c₁ h₁ | Sum.inr _ => s
    else
      let h₂ := heard.bind fun m ↦ match m with | Sum.inr m₂ => some m₂ | Sum.inl _ => none
      match c with | Sum.inr c₂ => B.recv (r / 2) s c₂ h₂ | Sum.inl _ => s
  output := A.output

theorem RadioProtocol.interleave_step_even {V I S R₁ R₂ M₁ M₂ O : Type*}
    [Fintype V] [Finite R₁] [Finite R₂]
    (A : RadioProtocol I S R₁ M₁ O) (B : RadioProtocol I S R₂ M₂ O)
    (G : SimpleGraph V) (r : ℕ) (cfg : V → S) :
    (A.interleave B).step G (2 * r) cfg = A.step G r cfg := by
  have hev : (2 * r) % 2 = 0 := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  simp only [RadioProtocol.step, RadioProtocol.interleave, hev, ↓reduceIte, hdiv]
  rw [Cslib.Probability.PMF.pi_map (fun v ↦ A.coin r (cfg v)) (fun _ ↦ Sum.inl), PMF.map_comp]
  congr 1
  funext coins
  funext v
  simp only [Function.comp_def, radioDeliver_map, option_bind_inl]

theorem RadioProtocol.interleave_step_odd {V I S R₁ R₂ M₁ M₂ O : Type*}
    [Fintype V] [Finite R₁] [Finite R₂]
    (A : RadioProtocol I S R₁ M₁ O) (B : RadioProtocol I S R₂ M₂ O)
    (G : SimpleGraph V) (r : ℕ) (cfg : V → S) :
    (A.interleave B).step G (2 * r + 1) cfg = B.step G r cfg := by
  have hodd : (2 * r + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp only [RadioProtocol.step, RadioProtocol.interleave, hodd, ↓reduceIte, hdiv]
  rw [Cslib.Probability.PMF.pi_map (fun v ↦ B.coin r (cfg v)) (fun _ ↦ Sum.inr), PMF.map_comp]
  congr 1
  funext coins
  funext v
  simp only [Function.comp_def, radioDeliver_map, option_bind_inr]

/-- Monotone failure-probability step lemma for any radio protocol: if `Inv` holds on the support
of `runState`, `bad` is downward-closed (once cleared it stays cleared), and at step `T` every
`cfg ∈ Inv` satisfying `bad` stays in `bad` with probability at most `q`, then the probability of
`bad` shrinks by at most `q`. -/
theorem RadioProtocol.prob_bad_step_le {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (T : ℕ)
    (Inv bad : (V → S) → Prop)
    (hInv : ∀ cfg ∈ (P.runState G x T).support, Inv cfg)
    (hmono : ∀ cfg, Inv cfg → ¬ bad cfg → ∀ cfg' ∈ (P.step G T cfg).support, ¬ bad cfg')
    (q : ℝ) (hq0 : 0 ≤ q)
    (hstep : ∀ cfg, Inv cfg → bad cfg →
      ((P.step G T cfg).toOuterMeasure {cfg' | bad cfg'}).toReal ≤ q) :
    ((P.runState G x (T + 1)).toOuterMeasure {cfg' | bad cfg'}).toReal ≤
      q * ((P.runState G x T).toOuterMeasure {cfg | bad cfg}).toReal := by
  classical
  let μ := P.runState G x T
  have hbound_enn :
      (μ.bind (P.step G T)).toOuterMeasure {cfg' | bad cfg'} ≤
        ENNReal.ofReal q * μ.toOuterMeasure {cfg | bad cfg} := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    rw [← ENNReal.tsum_mul_left]
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_le_tsum fun cfg ↦ ?_
    by_cases hmem : cfg ∈ μ.support
    · have hI : Inv cfg := hInv cfg hmem
      have hinner :
          ∑' cfg', μ cfg * P.step G T cfg cfg' *
            Set.indicator {c | bad c} (1 : (V → S) → ℝ≥0∞) cfg' =
          μ cfg * (P.step G T cfg).toOuterMeasure {c | bad c} := by
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun cfg' ↦ ?_
        ring
      rw [hinner]
      by_cases hb : bad cfg
      · simp only [Set.indicator_of_mem hb, Pi.one_apply, mul_one]
        have hle : (P.step G T cfg).toOuterMeasure {c | bad c} ≤ ENNReal.ofReal q := by
          rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (hstep cfg hI hb)
        calc μ cfg * (P.step G T cfg).toOuterMeasure {c | bad c}
            ≤ μ cfg * ENNReal.ofReal q := by gcongr
          _ = ENNReal.ofReal q * μ cfg := mul_comm _ _
      · simp only [Set.indicator_of_notMem hb, mul_zero]
        have hzero : (P.step G T cfg).toOuterMeasure {c | bad c} = 0 := by
          rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_eq_zero_iff]
          intro cfg'
          by_cases hs : cfg' ∈ (P.step G T cfg).support
          · have hnb : ¬ bad cfg' := hmono cfg hI hb cfg' hs
            simp [Set.indicator_of_notMem hnb]
          · have : P.step G T cfg cfg' = 0 := by simpa [PMF.mem_support_iff] using hs
            simp [this]
        simp [hzero]
    · have hz : μ cfg = 0 := by simpa [PMF.mem_support_iff] using hmem
      simp [hz]
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))
    hbound_enn
  simpa [RadioProtocol.runState_succ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0] using h1

end Protocol

section BernoulliChannel

/-- Exact probability under independent Bernoulli coin flips `p : V → ℝ` (`0 ≤ p u ≤ 1`) that
node `v` hears a message on the radio channel:
`P(v hears) = (1 - p v) * ∑ u ∈ N(v), p u * ∏ w ∈ N(v) \ {u}, (1 - p w)`. -/
theorem prob_radioDeliver_isSome_bernoulli {V M : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1)
    (msg : V → M) (v : V) :
    ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
      {coins | (radioDeliver G (fun u ↦ if coins u then some (msg u) else none) v).isSome}).toReal
      =
      (1 - p v) * ∑ u ∈ G.neighborFinset v,
        p u * ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) := by
  classical
  let μ : PMF (V → Bool) := Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)
  let E (u : V) : Set (V → Bool) :=
    {coins | coins v = false ∧ coins u = true ∧ ∀ w ∈ (G.neighborFinset v).erase u, coins w = false}
  have hset :
      {coins : V → Bool |
        (radioDeliver G (fun u ↦ if coins u then some (msg u) else none) v).isSome} =
      ⋃ u ∈ G.neighborFinset v, E u := by
    ext coins
    simp only [Set.mem_ofPred_eq, radioDeliver_isSome_iff, Set.mem_iUnion, E]
    constructor
    · rintro ⟨hv, u, ⟨hvu, htu⟩, huniq⟩
      have hcv : coins v = false := by
        cases h : coins v with
        | false => rfl
        | true => simp [h] at hv
      have hcu : coins u = true := by
        cases h : coins u with
        | true => rfl
        | false => simp [h] at htu
      refine ⟨u, (G.mem_neighborFinset v u).mpr hvu, hcv, hcu, fun w hw ↦ ?_⟩
      rcases Finset.mem_erase.mp hw with ⟨hwu, hvw⟩
      cases hcw : coins w with
      | false => rfl
      | true =>
        have : w = u := huniq w ⟨(G.mem_neighborFinset v w).mp hvw, by simp [hcw]⟩
        exact (hwu this).elim
    · rintro ⟨u, hu, hcv, hcu, hrest⟩
      refine ⟨by simp [hcv], u, ⟨(G.mem_neighborFinset v u).mp hu, by simp [hcu]⟩, ?_⟩
      rintro w ⟨hvw, htw⟩
      by_contra hne
      have hcw : coins w = false :=
        hrest w (Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset v w).mpr hvw⟩)
      simp [hcw] at htw
  have hdisj : (G.neighborFinset v : Set V).PairwiseDisjoint E := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro coins h₁ h₂
    have hfalse : coins u₂ = false :=
      h₁.2.2 u₂ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_coe.mp hu₂⟩)
    rw [h₂.2.1] at hfalse
    simp at hfalse
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_biUnion_finset μ (G.neighborFinset v) hdisj,
    ENNReal.toReal_sum (fun u _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E u)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
  have huv_ne : u ≠ v := (G.ne_of_adj hvu).symm
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hfactor : ∀ coins : V → Bool,
      (if coins ∈ E u then (μ coins).toReal else 0) =
      ∏ x : V,
        if x = v then (if coins x = false then (bernoulliReal (p x) false).toReal else 0)
        else if x = u then (if coins x = true then (bernoulliReal (p x) true).toReal else 0)
        else if x ∈ (G.neighborFinset v).erase u then
          (if coins x = false then (bernoulliReal (p x) false).toReal else 0)
        else (bernoulliReal (p x) (coins x)).toReal := by
    intro coins
    have hμ_prod : (μ coins).toReal = ∏ x : V, (bernoulliReal (p x) (coins x)).toReal := by
      simp only [μ, Cslib.Probability.PMF.pi_apply]
      exact ENNReal.toReal_prod (s := Finset.univ) (f := fun x ↦ bernoulliReal (p x) (coins x))
    by_cases hmem : coins ∈ E u
    · simp only [hmem, ↓reduceIte, hμ_prod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hxv : x = v
      · subst hxv; simp [hmem.1]
      · simp only [hxv, ↓reduceIte]
        by_cases hxu : x = u
        · subst hxu; simp [hmem.2.1]
        · simp only [hxu, ↓reduceIte]
          by_cases hxe : x ∈ (G.neighborFinset v).erase u
          · simp [hxe, hmem.2.2 x hxe]
          · simp [hxe]
    · simp only [hmem, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero_iff.mpr
      simp only [E, Set.mem_ofPred_eq, not_and, not_forall] at hmem
      by_cases hcv : coins v = false
      · by_cases hcu : coins u = true
        · obtain ⟨w, hwe, hcw⟩ := hmem hcv hcu
          refine ⟨w, Finset.mem_univ w, ?_⟩
          have hwv : w ≠ v := by
            intro h; subst h
            exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (Finset.mem_of_mem_erase hwe))
          have hwu : w ≠ u := (Finset.mem_erase.mp hwe).1
          simp [hwv, hwu, hwe, hcw]
        · exact ⟨u, Finset.mem_univ u, by simp [huv_ne, hcu]⟩
      · refine ⟨v, Finset.mem_univ v, ?_⟩
        simp only [↓reduceIte]
        exact ite_eq_right_iff.mpr fun h ↦ (hcv h).elim
  rw [Finset.sum_congr rfl fun coins _ ↦ by convert hfactor coins]
  rw [← Fintype.prod_sum (fun x (b : Bool) ↦
    if x = v then (if b = false then (bernoulliReal (p x) false).toReal else 0)
    else if x = u then (if b = true then (bernoulliReal (p x) true).toReal else 0)
    else if x ∈ (G.neighborFinset v).erase u then
      (if b = false then (bernoulliReal (p x) false).toReal else 0)
    else (bernoulliReal (p x) b).toReal)]
  have hinner : ∀ x : V,
      (∑ b : Bool,
        if x = v then (if b = false then (bernoulliReal (p x) false).toReal else 0)
        else if x = u then (if b = true then (bernoulliReal (p x) true).toReal else 0)
        else if x ∈ (G.neighborFinset v).erase u then
          (if b = false then (bernoulliReal (p x) false).toReal else 0)
        else (bernoulliReal (p x) b).toReal) =
      if x = v then 1 - p v
      else if x = u then p u
      else if x ∈ (G.neighborFinset v).erase u then 1 - p x
      else 1 := by
    intro x
    by_cases hxv : x = v
    · subst hxv
      simp [bernoulliReal_false_toReal (hp0 x) (hp1 x)]
    · simp only [hxv, ↓reduceIte]
      by_cases hxu : x = u
      · subst hxu
        simp [bernoulliReal_true_toReal (hp0 x) (hp1 x)]
      · simp only [hxu, ↓reduceIte]
        by_cases hxe : x ∈ (G.neighborFinset v).erase u
        · simp [hxe, bernoulliReal_false_toReal (hp0 x) (hp1 x)]
        · simp only [hxe, ↓reduceIte, Fintype.sum_bool]
          rw [bernoulliReal_true_toReal (hp0 x) (hp1 x),
            bernoulliReal_false_toReal (hp0 x) (hp1 x)]
          ring
  simp_rw [hinner]
  have hv_not_mem : v ∉ G.neighborFinset v := by
    simp [G.mem_neighborFinset]
  have hv_not_erase : v ∉ (G.neighborFinset v).erase u := fun h ↦
    hv_not_mem (Finset.mem_of_mem_erase h)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  simp only [↓reduceIte]
  congr 1
  have hu_mem_ev : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv_ne, Finset.mem_univ u⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase v) _ hu_mem_ev]
  simp only [huv_ne, ↓reduceIte]
  congr 1
  have hsub : (G.neighborFinset v).erase u ⊆ (Finset.univ.erase v).erase u := by
    intro w hw
    rcases Finset.mem_erase.mp hw with ⟨hwu, hvw⟩
    refine Finset.mem_erase.mpr ⟨hwu, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩⟩
    intro hwv; subst hwv; exact hv_not_mem hvw
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    have hwv : w ≠ v := fun h ↦ hv_not_erase (h ▸ hw)
    simp [hwv, hwu, hw]
  · intro w hw hwnot
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
    simp [hwv, hwu, hwnot]

/-- Lower bound on the single-round hearing probability when all `p u ∈ [0, 1 / 2]`:
`P(v hears) ≥ (1 / 2) * (∑ u ∈ N(v), p u) * 4 ^ (-∑ u ∈ N(v), p u)`. -/
theorem prob_radioDeliver_isSome_bernoulli_ge {V M : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1 / 2)
    (msg : V → M) (v : V) :
    (1 / 2 : ℝ) * (∑ u ∈ G.neighborFinset v, p u) *
        (4 : ℝ) ^ (-∑ u ∈ G.neighborFinset v, p u) ≤
      ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
        {coins | (radioDeliver G (fun u ↦ if coins u then some (msg u) else none) v).isSome}).toReal
      := by
  classical
  have hp1' : ∀ u, p u ≤ 1 := fun u ↦ by linarith [hp1 u]
  rw [prob_radioDeliver_isSome_bernoulli G p hp0 hp1' msg v]
  have hv : (1 / 2 : ℝ) ≤ 1 - p v := by linarith [hp1 v]
  have hprod : ∀ u ∈ G.neighborFinset v,
      (4 : ℝ) ^ (-∑ w ∈ G.neighborFinset v, p w) ≤
        ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) := by
    intro u hu
    calc
      (4 : ℝ) ^ (-∑ w ∈ G.neighborFinset v, p w)
          ≤ ∏ w ∈ G.neighborFinset v, (1 - p w) :=
            four_rpow_neg_sum_le_prod_one_sub _ p (fun w _ ↦ hp0 w) (fun w _ ↦ hp1 w)
      _ = (1 - p u) * ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) :=
            (Finset.mul_prod_erase (G.neighborFinset v) (fun w ↦ 1 - p w) hu).symm
      _ ≤ 1 * ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) := by
            refine mul_le_mul_of_nonneg_right (by linarith [hp0 u]) ?_
            exact Finset.prod_nonneg fun w _ ↦ by linarith [hp1 w]
      _ = ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) := one_mul _
  have hsum : (∑ u ∈ G.neighborFinset v, p u) * (4 : ℝ) ^ (-∑ w ∈ G.neighborFinset v, p w) ≤
      ∑ u ∈ G.neighborFinset v, p u * ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hprod u hu) (hp0 u)
  have hsum_nonneg : 0 ≤ (∑ u ∈ G.neighborFinset v, p u) *
      (4 : ℝ) ^ (-∑ w ∈ G.neighborFinset v, p w) :=
    mul_nonneg (Finset.sum_nonneg fun u _ ↦ hp0 u) (by positivity)
  calc
    (1 / 2 : ℝ) * (∑ u ∈ G.neighborFinset v, p u) * (4 : ℝ) ^ (-∑ u ∈ G.neighborFinset v, p u)
        = (1 / 2 : ℝ) * ((∑ u ∈ G.neighborFinset v, p u) *
            (4 : ℝ) ^ (-∑ u ∈ G.neighborFinset v, p u)) := by ring
    _ ≤ (1 - p v) * ∑ u ∈ G.neighborFinset v,
          p u * ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) :=
          mul_le_mul hv hsum hsum_nonneg (by linarith [hp1 v])

/-- Upper bound on the single-round hearing probability:
`P(v hears) ≤ ∑ u ∈ N(v), p u`. -/
theorem prob_radioDeliver_isSome_bernoulli_le {V M : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1)
    (msg : V → M) (v : V) :
    ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
      {coins | (radioDeliver G (fun u ↦ if coins u then some (msg u) else none) v).isSome}).toReal
      ≤ ∑ u ∈ G.neighborFinset v, p u := by
  classical
  rw [prob_radioDeliver_isSome_bernoulli G p hp0 hp1 msg v]
  have hsum_le : ∑ u ∈ G.neighborFinset v, p u * ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) ≤
      ∑ u ∈ G.neighborFinset v, p u := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hprod_le : ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) ≤ 1 := by
      have hgeneral : ∀ s : Finset V, ∏ w ∈ s, (1 - p w) ≤ 1 := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          have h0 : 0 ≤ ∏ w ∈ t, (1 - p w) :=
            Finset.prod_nonneg fun w _ ↦ by linarith [hp1 w]
          nlinarith [hp0 a, hp1 a]
      exact hgeneral _
    calc p u * ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w)
        ≤ p u * 1 := mul_le_mul_of_nonneg_left hprod_le (hp0 u)
      _ = p u := mul_one _
  have hsum_nonneg : 0 ≤ ∑ u ∈ G.neighborFinset v,
      p u * ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w) :=
    Finset.sum_nonneg fun u _ ↦
      mul_nonneg (hp0 u) (Finset.prod_nonneg fun w _ ↦ by linarith [hp1 w])
  calc (1 - p v) * ∑ u ∈ G.neighborFinset v, p u * ∏ w ∈ (G.neighborFinset v).erase u, (1 - p w)
      ≤ 1 * ∑ u ∈ G.neighborFinset v, p u :=
        mul_le_mul (by linarith [hp0 v]) hsum_le hsum_nonneg zero_le_one
    _ = ∑ u ∈ G.neighborFinset v, p u := one_mul _

end BernoulliChannel

section Decay

/-- Local state of the iterated `Decay` protocol (Algorithm `alg:decay`, `main.tex:470-476`). -/
@[ext]
structure DecayState (M : Type*) where
  /-- Optional message this node transmits if it belongs to the active set `S`. -/
  activeMsg : Option M
  /-- First message received from a neighbor during `Decay`. -/
  heard : Option M

/-- Iterated `Decay` protocol (Algorithm `alg:decay`, `main.tex:470-476`) with `L` probability
levels per iteration (`i = 1, ..., L`, transmitting with probability `2 ^ (-i)`). Running for
`R * L` rounds performs `R` independent iterations of `Decay`. -/
noncomputable def decayProtocol (M : Type*) (L : ℕ) :
    RadioProtocol (Option M) (DecayState M) Bool M (Option M) where
  init msg := ⟨msg, none⟩
  coin r s :=
    match s.activeMsg with
    | none => PMF.pure false
    | some _ => bernoulliReal ((2 : ℝ) ^ (-((r % L + 1 : ℕ) : ℝ)))
  send _ s c := if c then s.activeMsg else none
  recv _ s _ heard := ⟨s.activeMsg, s.heard.or heard⟩
  output s := s.heard

theorem decayProtocol_init (M : Type*) (L : ℕ) (msg : Option M) :
    (decayProtocol M L).init msg = ⟨msg, none⟩ := by rw [decayProtocol]

theorem decayProtocol_send (M : Type*) (L r : ℕ) (s : DecayState M) (c : Bool) :
    (decayProtocol M L).send r s c = if c then s.activeMsg else none := by rw [decayProtocol]

theorem decayProtocol_recv (M : Type*) (L r : ℕ) (s : DecayState M) (c : Bool)
    (heard : Option M) :
    (decayProtocol M L).recv r s c heard = ⟨s.activeMsg, s.heard.or heard⟩ := by
  rw [decayProtocol]

theorem decayProtocol_output (M : Type*) (L : ℕ) (s : DecayState M) :
    (decayProtocol M L).output s = s.heard := by rw [decayProtocol]

theorem decayProtocol_activeMsg_preserved {V M : Type*} [Fintype V] (L : ℕ)
    (G : SimpleGraph V) (x : V → Option M) (T : ℕ) :
    ∀ cfg ∈ ((decayProtocol M L).runState G x T).support, ∀ v, (cfg v).activeMsg = x v := by
  induction T with
  | zero =>
    intro cfg hcfg v
    simp only [RadioProtocol.runState_zero, PMF.support_pure, Set.mem_singleton_iff] at hcfg
    subst hcfg
    rfl
  | succ T ih =>
    intro cfg hcfg v
    simp only [RadioProtocol.runState_succ, PMF.mem_support_bind_iff] at hcfg
    rcases hcfg with ⟨prev, hprev, hstep⟩
    simp only [RadioProtocol.step, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨coins, _, rfl⟩
    exact ih prev hprev v

/-- If a node has no active neighbor, it never hears a message during `Decay`. -/
theorem decayProtocol_heard_none_of_no_active_neighbor {V M : Type*} [Fintype V] (L : ℕ)
    (G : SimpleGraph V) (x : V → Option M) (T : ℕ) (v : V)
    (hno : ∀ u, G.Adj v u → x u = none) :
    ∀ cfg ∈ ((decayProtocol M L).runState G x T).support, (cfg v).heard = none := by
  induction T with
  | zero =>
    intro cfg hcfg
    simp only [RadioProtocol.runState_zero, PMF.support_pure, Set.mem_singleton_iff] at hcfg
    subst hcfg
    rfl
  | succ T ih =>
    intro cfg hcfg
    simp only [RadioProtocol.runState_succ, PMF.mem_support_bind_iff] at hcfg
    rcases hcfg with ⟨prev, hprev, hstep⟩
    simp only [RadioProtocol.step, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨coins, _, rfl⟩
    have hprev_none : (prev v).heard = none := ih prev hprev
    have hact : ∀ u, (prev u).activeMsg = x u :=
      decayProtocol_activeMsg_preserved L G x T prev hprev
    have hdel :
        radioDeliver G (fun w ↦ (decayProtocol M L).send T (prev w) (coins w)) v = none := by
      apply radioDeliver_of_no_neighbor
      intro u hvu
      simp [decayProtocol, hact u, hno u hvu]
    change (prev v).heard.or
      (radioDeliver G (fun w ↦ (decayProtocol M L).send T (prev w) (coins w)) v) = none
    rw [hprev_none, hdel]
    rfl

/-- Whenever `v` hears `some m` during `Decay`, `m` is the message of some active neighbor of
`v`. -/
theorem decayProtocol_heard_mem_neighbors {V M : Type*} [Fintype V] (L : ℕ)
    (G : SimpleGraph V) (x : V → Option M) (T : ℕ) (v : V) :
    ∀ cfg ∈ ((decayProtocol M L).runState G x T).support,
      ∀ m, (cfg v).heard = some m → ∃ u, G.Adj v u ∧ x u = some m := by
  induction T with
  | zero =>
    intro cfg hcfg m hm
    simp only [RadioProtocol.runState_zero, PMF.support_pure, Set.mem_singleton_iff] at hcfg
    subst hcfg
    simp [decayProtocol] at hm
  | succ T ih =>
    intro cfg hcfg m hm
    simp only [RadioProtocol.runState_succ, PMF.mem_support_bind_iff] at hcfg
    rcases hcfg with ⟨prev, hprev, hstep⟩
    simp only [RadioProtocol.step, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨coins, _, rfl⟩
    simp only [decayProtocol] at hm
    cases hpv : (prev v).heard with
    | some m0 =>
      simp only [hpv, Option.some_or, Option.some.injEq] at hm
      subst hm
      exact ih prev hprev m0 hpv
    | none =>
      simp only [hpv, Option.none_or] at hm
      rcases (radioDeliver_eq_some_iff G _ v m).mp hm with ⟨_, u, hvu, htu, _⟩
      have hact : (prev u).activeMsg = x u :=
        decayProtocol_activeMsg_preserved L G x T prev hprev u
      cases hc : coins u with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at htu
      | true =>
        simp only [hc, ↓reduceIte, hact] at htu
        exact ⟨u, hvu, htu⟩

/-- Output-level form of `decayProtocol_heard_mem_neighbors`: whenever `out` is in the support of
`(decayProtocol M L).run G x T` and `out v = some m`, some neighbor `u` had `x u = some m`. -/
theorem decayProtocol_run_heard_mem_neighbors {V M : Type*} [Fintype V]
    (G : SimpleGraph V) (L : ℕ) (x : V → Option M) (T : ℕ)
    {out : V → Option M} (hout : out ∈ ((decayProtocol M L).run G x T).support)
    {v : V} {m : M} (hv : out v = some m) :
    ∃ u, G.Adj v u ∧ x u = some m := by
  rw [RadioProtocol.run_eq_map_runState, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨cfg, hcfg, rfl⟩
  exact decayProtocol_heard_mem_neighbors L G x T v cfg hcfg m hv

private theorem decay_single_step_prob_ge {V M : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) (x : V → Option M) (v : V) (i : ℕ)
    (hk_lo : (1 / 2 : ℝ) ≤ ((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card *
      (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)))
    (hk_hi : ((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card *
      (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) ≤ 1)
    (r : ℕ) (hr : r % L = i) (cfg : V → DecayState M)
    (hact : ∀ u, (cfg u).activeMsg = x u) :
    (1 / 16 : ℝ) ≤
      (((decayProtocol M L).step G r cfg).toOuterMeasure {cfg' | (cfg' v).heard.isSome}).toReal
      := by
  classical
  let q : ℝ := (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have hq_half : q ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
      linarith
    have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
    exact h2 ▸ hpow
  let p : V → ℝ := fun u ↦ if (x u).isSome then q else 0
  have hp0 : ∀ u, 0 ≤ p u := fun u ↦ by dsimp [p]; split_ifs <;> linarith
  have hp1 : ∀ u, p u ≤ 1 / 2 := fun u ↦ by dsimp [p]; split_ifs <;> linarith
  have hcoin_eq : (fun u ↦ (decayProtocol M L).coin r (cfg u)) =
      (fun u ↦ bernoulliReal (p u)) := by
    funext u
    simp only [decayProtocol, hact u, hr, p]
    cases hx : x u with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      ext b
      cases b
      · simp [bernoulliReal_false le_rfl zero_le_one]
      · simp [bernoulliReal_true le_rfl zero_le_one]
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte, q]
  have hsum_eq : ∑ u ∈ G.neighborFinset v, p u =
      ((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card * q := by
    simp only [p, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  let μ : PMF (V → Bool) := Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)
  have hstep_ge :
      (μ.toOuterMeasure
        {coins | (radioDeliver G (fun u ↦ if coins u then some () else none) v).isSome}).toReal
      ≤ (((decayProtocol M L).step G r cfg).toOuterMeasure
        {cfg' | (cfg' v).heard.isSome}).toReal := by
    simp only [RadioProtocol.step, hcoin_eq, PMF.toOuterMeasure_map_apply]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun coins _ ↦ ?_
    by_cases hmem : coins ∈ μ.support
    · have hsupp : ∀ u, coins u = true → (x u).isSome := by
        intro u hcu
        have hmu : coins u ∈ (bernoulliReal (p u)).support :=
          (Cslib.Probability.PMF.mem_support_pi_iff _ coins).mp hmem u
        by_contra hnone
        have hpu : p u = 0 := by simp [p, hnone]
        rw [PMF.mem_support_iff, hcu, hpu, bernoulliReal_true le_rfl zero_le_one] at hmu
        simp at hmu
      have himp :
          (radioDeliver G (fun u ↦ if coins u then some () else none) v).isSome →
          ((cfg v).heard.or (radioDeliver G
            (fun w ↦ if coins w then (cfg w).activeMsg else none) v)).isSome := by
        intro hdel
        have hdel' : (radioDeliver G
            (fun w ↦ if coins w then (cfg w).activeMsg else none) v).isSome := by
          rw [radioDeliver_isSome_iff] at hdel ⊢
          rcases hdel with ⟨hv, u, ⟨hvu, htu⟩, huniq⟩
          have hcv : coins v = false := by
            cases h : coins v with
            | false => rfl
            | true => simp [h] at hv
          have hcu : coins u = true := by
            cases h : coins u with
            | true => rfl
            | false => simp [h] at htu
          refine ⟨by simp [hcv], u, ⟨hvu, by simp [hcu, hact u, hsupp u hcu]⟩, ?_⟩
          rintro w ⟨hvw, htw⟩
          have hcw : coins w = true := by
            cases h : coins w with
            | true => rfl
            | false => simp [h] at htw
          exact huniq w ⟨hvw, by simp [hcw]⟩
        cases hpv : (cfg v).heard with
        | some _ => simp
        | none => simpa using hdel'
      by_cases h1 : coins ∈ {c | (radioDeliver G
          (fun u ↦ if c u then some () else none) v).isSome}
      · have h2 : coins ∈ (fun c w ↦ (decayProtocol M L).recv r (cfg w) (c w)
            (radioDeliver G (fun u ↦ (decayProtocol M L).send r (cfg u) (c u)) w)) ⁻¹'
            {cfg' | (cfg' v).heard.isSome} := by
          simpa [decayProtocol] using himp h1
        simp only [h1, h2, ↓reduceIte]
        exact le_rfl
      · simp only [h1, ↓reduceIte]
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
    · have hz : μ coins = 0 := by simpa [PMF.mem_support_iff] using hmem
      simp only [hz, ENNReal.toReal_zero, ite_self]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  have hlow := prob_radioDeliver_isSome_bernoulli_ge G p hp0 hp1 (fun _ ↦ ()) v
  rw [hsum_eq] at hlow
  have h16 : (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) *
      (((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card * q) *
      (4 : ℝ) ^ (-(((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card * q)) := by
    have h4pow : (4 : ℝ) ^ (-(1 : ℝ)) ≤
        (4 : ℝ) ^ (-(((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card * q)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      linarith
    have h4val : (4 : ℝ) ^ (-(1 : ℝ)) = (1 / 4 : ℝ) := by norm_num
    rw [h4val] at h4pow
    calc
      (1 / 16 : ℝ) = (1 / 2) * (1 / 2) * (1 / 4) := by norm_num
      _ ≤ (1 / 2) * (((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card * q) *
            (4 : ℝ) ^ (-(((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card * q)) := by
          have hmul1 : (1 / 2 : ℝ) * (1 / 2) ≤
              (1 / 2 : ℝ) * (((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card * q) := by
            linarith
          exact mul_le_mul hmul1 h4pow (by norm_num) (by positivity)
  exact h16.trans (hlow.trans hstep_ge)

private theorem exists_decay_level {k L : ℕ} (hL : 1 ≤ L) (hk1 : 1 ≤ k) (hkL : k ≤ 2 ^ L) :
    ∃ i < L,
      (1 / 2 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) ∧
      (k : ℝ) * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) ≤ 1 := by
  let m : ℕ := Nat.clog 2 k
  have hm_le : m ≤ L := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hkL
  by_cases hm0 : m = 0
  · have hk1' : k = 1 := by
      have : k ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (by omega)
      omega
    refine ⟨0, by omega, ?_, ?_⟩
    · simp [hk1', Real.rpow_neg_one]
    · simp [hk1', Real.rpow_neg_one]; norm_num
  · refine ⟨m - 1, by omega, ?_, ?_⟩
    · have hm_succ : m - 1 + 1 = m := by omega
      rw [hm_succ]
      have hk_gt1 : 1 < k := by
        by_contra h1
        have : k = 1 := by omega
        subst this
        simp [m] at hm0
      have hgt : 2 ^ (m - 1) < k := Nat.pow_pred_clog_lt_self (b := 2) hk_gt1
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hrew : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [hrew, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
      have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', hm_succ]
      have hgtR : (2 : ℝ) ^ (m - 1) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hgt
      linarith
    · have hm_succ : m - 1 + 1 = m := by omega
      rw [hm_succ]
      have hle : k ≤ 2 ^ m := Nat.le_pow_clog (by norm_num : 1 < 2) k
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hrew : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [hrew, ← div_eq_mul_inv, div_le_one hpow_pos]
      exact_mod_cast hle

/-- Single-node failure bound for `R` iterations of `Decay` (Algorithm `alg:decay`,
`main.tex:470-476`): if `v` has at least one active neighbor in `x`, after `R * L` rounds
(with `1 ≤ L` and `Fintype.card V ≤ 2 ^ L`) the probability `v` has not heard a message is at
most `(15 / 16) ^ R`. -/
theorem decayProtocol_node_fail_prob_le {V M : Type*} [Fintype V]
    (G : SimpleGraph V) (L : ℕ) (hL : 1 ≤ L) (hcard : Fintype.card V ≤ 2 ^ L)
    (x : V → Option M) (v : V) (hnb : ∃ u, G.Adj v u ∧ (x u).isSome) (R : ℕ) :
    (((decayProtocol M L).run G x (R * L)).toOuterMeasure
      {out | (out v).isNone}).toReal ≤ ((15 / 16 : ℝ) ^ R) := by
  classical
  have hact_inv : ∀ T cfg, cfg ∈ ((decayProtocol M L).runState G x T).support →
      ∀ u, (cfg u).activeMsg = x u :=
    fun T cfg hcfg ↦ decayProtocol_activeMsg_preserved L G x T cfg hcfg
  let Inv : (V → DecayState M) → Prop := fun cfg ↦ ∀ u, (cfg u).activeMsg = x u
  let bad : (V → DecayState M) → Prop := fun cfg ↦ (cfg v).heard.isNone
  have hmono : ∀ T cfg, Inv cfg → ¬ bad cfg →
      ∀ cfg' ∈ ((decayProtocol M L).step G T cfg).support, ¬ bad cfg' := by
    intro T cfg _ hnbad cfg' hstep
    simp only [RadioProtocol.step, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨coins, _, rfl⟩
    simp only [bad, decayProtocol] at hnbad ⊢
    cases h : (cfg v).heard with
    | none => simp [h] at hnbad
    | some _ => simp
  have hstep_le_one : ∀ T,
      (((decayProtocol M L).runState G x (T + 1)).toOuterMeasure {cfg | bad cfg}).toReal ≤
      (((decayProtocol M L).runState G x T).toOuterMeasure {cfg | bad cfg}).toReal := by
    intro T
    have h := RadioProtocol.prob_bad_step_le (decayProtocol M L) G x T Inv bad
      (fun cfg hc ↦ hact_inv T cfg hc) (hmono T) 1 zero_le_one (fun cfg _ _ ↦ by
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using Cslib.Probability.PMF.toOuterMeasure_le_one _ _))
    simpa using h
  have hmon_nat : ∀ a b, a ≤ b →
      (((decayProtocol M L).runState G x b).toOuterMeasure {cfg | bad cfg}).toReal ≤
      (((decayProtocol M L).runState G x a).toOuterMeasure {cfg | bad cfg}).toReal := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (hstep_le_one m).trans ih
  let k : ℕ := ((G.neighborFinset v).filter (fun u ↦ (x u).isSome)).card
  have hk1 : 1 ≤ k := by
    rcases hnb with ⟨u, hvu, hxu⟩
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, hxu⟩⟩
  have hkL : k ≤ 2 ^ L := (Finset.card_le_univ _).trans hcard
  obtain ⟨i, hi_lt, hk_lo, hk_hi⟩ := exists_decay_level hL hk1 hkL
  have hiter : ∀ r : ℕ,
      (((decayProtocol M L).runState G x (r * L)).toOuterMeasure {cfg | bad cfg}).toReal ≤
        (15 / 16 : ℝ) ^ r := by
    intro r
    induction r with
    | zero =>
      rw [zero_mul, pow_zero]
      have h1 := Cslib.Probability.PMF.toOuterMeasure_le_one
        ((decayProtocol M L).runState G x 0) {cfg | bad cfg}
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    | succ r ih =>
      have hi1 : r * L + i + 1 ≤ (r + 1) * L := by
        have : (r + 1) * L = r * L + L := by ring
        omega
      have hi0 : r * L ≤ r * L + i := by omega
      have hmod : (r * L + i) % L = i := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi_lt]
      have hgood := RadioProtocol.prob_bad_step_le (decayProtocol M L) G x (r * L + i) Inv bad
        (fun cfg hc ↦ hact_inv _ cfg hc) (hmono _) (15 / 16) (by norm_num) (fun cfg hI _ ↦ by
          have hcompl :
              (((decayProtocol M L).step G (r * L + i) cfg).toOuterMeasure
                {cfg' | bad cfg'}).toReal =
              1 - (((decayProtocol M L).step G (r * L + i) cfg).toOuterMeasure
                {cfg' | (cfg' v).heard.isSome}).toReal := by
            have hset : {cfg' : V → DecayState M | bad cfg'} =
                {cfg' : V → DecayState M | (cfg' v).heard.isSome}ᶜ := by
              ext cfg'; simp [bad]
            rw [hset]
            have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
              ((decayProtocol M L).step G (r * L + i) cfg)
              {cfg' | (cfg' v).heard.isSome}
            linarith
          rw [hcompl]
          have hge := decay_single_step_prob_ge G L x v i hk_lo hk_hi (r * L + i) hmod cfg hI
          linarith)
      calc
        (((decayProtocol M L).runState G x ((r + 1) * L)).toOuterMeasure {cfg | bad cfg}).toReal
            ≤ (((decayProtocol M L).runState G x (r * L + i + 1)).toOuterMeasure
                {cfg | bad cfg}).toReal := hmon_nat _ _ hi1
        _ ≤ (15 / 16 : ℝ) * (((decayProtocol M L).runState G x (r * L + i)).toOuterMeasure
                {cfg | bad cfg}).toReal := hgood
        _ ≤ (15 / 16 : ℝ) * (((decayProtocol M L).runState G x (r * L)).toOuterMeasure
                {cfg | bad cfg}).toReal :=
            mul_le_mul_of_nonneg_left (hmon_nat _ _ hi0) (by norm_num)
        _ ≤ (15 / 16 : ℝ) * (15 / 16 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (15 / 16 : ℝ) ^ (r + 1) := by ring
  simpa [RadioProtocol.run, PMF.toOuterMeasure_map_apply, bad, decayProtocol] using hiter R

/-- **Claim `clm:decay`** (`main.tex:480-482`): `R = ⌈16 (c + 1) log n⌉` iterations of `Decay`
(`O(log^2 n)` total radio time-steps), performed by nodes in an active set `S`, inform every node
having at least one neighbor in `S` with probability at least `1 - n ^ (-c)` (for `n ≥ 2`). -/
theorem decayProtocol_informs_neighbors_whp {V M : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c : ℕ)
    (L R : ℕ) (hL : 1 ≤ L) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (x : V → Option M) :
    (((decayProtocol M L).run G x (R * L)).toOuterMeasure
      {out | ∃ v : V, (∃ u, G.Adj v u ∧ (x u).isSome) ∧ (out v).isNone}).toReal ≤
      ((Fintype.card V : ℝ) ^ (-(c : ℝ))) := by
  classical
  let μ := (decayProtocol M L).run G x (R * L)
  let A : Finset V := Finset.univ.filter (fun v ↦ ∃ u, G.Adj v u ∧ (x u).isSome)
  have hsub :
      {out : V → Option M | ∃ v : V, (∃ u, G.Adj v u ∧ (x u).isSome) ∧ (out v).isNone} =
      ⋃ v ∈ A, {out : V → Option M | (out v).isNone} := by
    ext out
    simp [A]
  rw [hsub]
  have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ A
    (fun v ↦ {out : V → Option M | (out v).isNone})
  have hnode_le : ∀ v ∈ A,
      (μ.toOuterMeasure {out : V → Option M | (out v).isNone}).toReal ≤
        ((Fintype.card V : ℝ) ^ (-((c : ℝ) + 1))) := by
    intro v hv
    have hnb : ∃ u, G.Adj v u ∧ (x u).isSome := (Finset.mem_filter.mp hv).2
    have h1 := decayProtocol_node_fail_prob_le G L hL hcard x v hnb R
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have hexp : (15 / 16 : ℝ) ^ R ≤ Real.exp (-(R : ℝ) / 16) := by
      have h15 : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
        have := one_sub_le_exp_neg (1 / 16 : ℝ)
        linarith
      calc
        (15 / 16 : ℝ) ^ R ≤ (Real.exp (-(1 / 16 : ℝ))) ^ R :=
          pow_le_pow_left₀ (by norm_num) h15 R
        _ = Real.exp (-(R : ℝ) / 16) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    have hpow : Real.exp (-(R : ℝ) / 16) ≤ (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      linarith
    exact h1.trans (hexp.trans hpow)
  calc
    (μ.toOuterMeasure (⋃ v ∈ A, {out | (out v).isNone})).toReal
        ≤ ∑ v ∈ A, (μ.toOuterMeasure {out | (out v).isNone}).toReal := hunion
    _ ≤ ∑ _v ∈ A, ((Fintype.card V : ℝ) ^ (-((c : ℝ) + 1))) := Finset.sum_le_sum hnode_le
    _ = (A.card : ℝ) * ((Fintype.card V : ℝ) ^ (-((c : ℝ) + 1))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ (-((c : ℝ) + 1))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_le_univ A
    _ = (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
        have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
          exact_mod_cast (by omega : 0 < Fintype.card V)
        have h1 : (Fintype.card V : ℝ) = (Fintype.card V : ℝ) ^ (1 : ℝ) :=
          (Real.rpow_one _).symm
        calc (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1))
            = (Fintype.card V : ℝ) ^ (1 : ℝ) * (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := by
              rw [← h1]
          _ = (Fintype.card V : ℝ) ^ ((1 : ℝ) + (-((c : ℝ) + 1))) :=
              (Real.rpow_add hn_pos _ _).symm
          _ = (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by congr 1; ring

end Decay

end Papers.arxiv_2303_16832
