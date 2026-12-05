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

public import Papers.arxiv_2303_16832.EstimateEffectiveDegree
public import Mathlib.Combinatorics.SimpleGraph.Clique

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radio MIS Core: Iteration, Protocol Definitions, and Golden-Round Lemmas

This module formalizes the core infrastructure and analysis lemmas of Section 4 (`sec:MIS`,
`main.tex:442-650`) of Peter Davies, *Uniting General-Graph and Geometric-Based Radio Networks
via Independence Number Parametrization* (`arXiv:2303.16832`):

* Generic protocol iteration `radioIterate` (`K * D` synchronous rounds of a `D`-round protocol)
  and Markov-chain supermartingale / failure-accumulation lemmas (`iterBind`,
  `iterBind_supermartingale_le`, `iterBind_failure_le`).
* Algorithm `alg:RMIS` (`main.tex:559-573`): `RMISNodeState`, `rmisOneRoundProtocol`, and
  `radioMISProtocol`.
* Lemma `lem:manygolden` (`main.tex:596-623`): `many_golden_rounds_count` and
  `many_golden_rounds`.
* Lemma `lem:goldengood` (`main.tex:625-641`): `prob_existsIsolatedMarked_ge`,
  `golden_round_removal_prob_ge` (`1 / 8004`), and `nextRoundGolden_removal_prob_ge`
  (`1 / 64016`).
-/

public section

namespace Papers.arxiv_2303_16832

open Finset MeasureTheory
open scoped ENNReal

section RadioIterate

/-- Iterated execution of a fixed-duration radio protocol `P : RadioProtocol O S R M O` (each
outer iteration lasting `D` rounds): at round `r`, if `r % D = 0` each node re-initializes `P`
from its current outer value and runs step `0` of `P`; otherwise it runs step `r % D` of `P`. -/
noncomputable def radioIterate {O S R M : Type*} (P : RadioProtocol O S R M O) (D : ℕ) :
    RadioProtocol O (S ⊕ O) R M O where
  init o := Sum.inr o
  coin r st :=
    let s := if r % D = 0 then
        match st with | Sum.inl s₀ => P.init (P.output s₀) | Sum.inr o => P.init o
      else
        match st with | Sum.inl s₀ => s₀ | Sum.inr o => P.init o
    P.coin (r % D) s
  send r st c :=
    let s := if r % D = 0 then
        match st with | Sum.inl s₀ => P.init (P.output s₀) | Sum.inr o => P.init o
      else
        match st with | Sum.inl s₀ => s₀ | Sum.inr o => P.init o
    P.send (r % D) s c
  recv r st c heard :=
    let s := if r % D = 0 then
        match st with | Sum.inl s₀ => P.init (P.output s₀) | Sum.inr o => P.init o
      else
        match st with | Sum.inl s₀ => s₀ | Sum.inr o => P.init o
    Sum.inl (P.recv (r % D) s c heard)
  output st :=
    match st with
    | Sum.inl s₀ => P.output s₀
    | Sum.inr o => o

theorem radioIterate_init {O S R M : Type*} (P : RadioProtocol O S R M O) (D : ℕ) (o : O) :
    (radioIterate P D).init o = Sum.inr o := by simp only [radioIterate]

theorem radioIterate_send {O S R M : Type*} (P : RadioProtocol O S R M O) (D r : ℕ)
    (st : S ⊕ O) (c : R) :
    (radioIterate P D).send r st c =
      P.send (r % D) (if r % D = 0 then
          match st with | Sum.inl s₀ => P.init (P.output s₀) | Sum.inr o => P.init o
        else match st with | Sum.inl s₀ => s₀ | Sum.inr o => P.init o) c := by
  simp only [radioIterate]; rfl

theorem radioIterate_recv {O S R M : Type*} (P : RadioProtocol O S R M O) (D r : ℕ)
    (st : S ⊕ O) (c : R) (heard : Option M) :
    (radioIterate P D).recv r st c heard =
      Sum.inl (P.recv (r % D) (if r % D = 0 then
          match st with | Sum.inl s₀ => P.init (P.output s₀) | Sum.inr o => P.init o
        else match st with | Sum.inl s₀ => s₀ | Sum.inr o => P.init o) c heard) := by
  simp only [radioIterate]; rfl

theorem radioIterate_output {O S R M : Type*} (P : RadioProtocol O S R M O) (D : ℕ) (st : S ⊕ O) :
    (radioIterate P D).output st = match st with | Sum.inl s₀ => P.output s₀ | Sum.inr o => o := by
  simp only [radioIterate]; rfl

private theorem radioProtocol_runState_add {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (a b : ℕ) :
    P.runState G x (a + b) =
      (P.runState G x a).bind fun cfg0 ↦
        Nat.rec (PMF.pure cfg0) (fun j acc ↦ acc.bind (P.step G (a + j))) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, RadioProtocol.runState_succ, ih, PMF.bind_bind]

theorem radioIterate_run_zero {V O S R M : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol O S R M O) (D : ℕ) (G : SimpleGraph V) (x : V → O) :
    (radioIterate P D).run G x 0 = PMF.pure x := by
  rw [RadioProtocol.run_eq_map_runState, RadioProtocol.runState_zero, PMF.pure_map]
  rfl

/-- Exact Markov-chain semantics of `radioIterate`: running `K + 1` outer iterations of a
`D`-round protocol (`D > 0`) equals running `K` iterations and then binding one `D`-round run
of `P`. -/
theorem radioIterate_run_succ {V O S R M : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol O S R M O) (D : ℕ) (hD : 0 < D) (G : SimpleGraph V) (x : V → O)
    (K : ℕ) :
    (radioIterate P D).run G x ((K + 1) * D) =
      ((radioIterate P D).run G x (K * D)).bind (fun y ↦ P.run G y D) := by
  have hblock : ∀ cfg0 : V → S ⊕ O, ∀ j : ℕ, 1 ≤ j → j ≤ D →
      Nat.rec (motive := fun _ ↦ PMF (V → S ⊕ O)) (PMF.pure cfg0)
        (fun i acc ↦ acc.bind ((radioIterate P D).step G (K * D + i))) j =
      (P.runState G (fun v ↦ (radioIterate P D).output (cfg0 v)) j).map
        (fun s v ↦ Sum.inl (s v)) := by
    intro cfg0 j hj1
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjD
      have hrec : ∀ n : ℕ,
          Nat.rec (motive := fun _ ↦ PMF (V → S ⊕ O)) (PMF.pure cfg0)
            (fun i acc ↦ acc.bind ((radioIterate P D).step G (K * D + i))) (n + 1) =
          (Nat.rec (motive := fun _ ↦ PMF (V → S ⊕ O)) (PMF.pure cfg0)
            (fun i acc ↦ acc.bind ((radioIterate P D).step G (K * D + i))) n).bind
            ((radioIterate P D).step G (K * D + n)) := fun _ ↦ rfl
      rw [hrec j]
      by_cases hj0 : j = 0
      · subst hj0
        have hrec0 :
            Nat.rec (motive := fun _ ↦ PMF (V → S ⊕ O)) (PMF.pure cfg0)
              (fun i acc ↦ acc.bind ((radioIterate P D).step G (K * D + i))) 0 =
            PMF.pure cfg0 := rfl
        rw [hrec0]
        simp only [add_zero, PMF.pure_bind, RadioProtocol.runState_succ,
          RadioProtocol.runState_zero, RadioProtocol.step_eq_map_pi, PMF.map_comp]
        have hmod0 : (K * D) % D = 0 := Nat.mul_mod_left K D
        have hcoin : (fun v ↦ (radioIterate P D).coin (K * D) (cfg0 v)) =
            (fun v ↦ P.coin 0 (P.init ((radioIterate P D).output (cfg0 v)))) := by
          funext v
          cases hcv : cfg0 v <;> simp [radioIterate, hmod0]
        rw [hcoin]
        congr 1
        funext coins
        funext v
        have htx : (fun w ↦ (radioIterate P D).send (K * D) (cfg0 w) (coins w)) =
            (fun w ↦ P.send 0 (P.init ((radioIterate P D).output (cfg0 w))) (coins w)) := by
          funext w
          cases hcw : cfg0 w <;> simp [radioIterate, hmod0]
        rw [htx]
        cases hcv : cfg0 v <;> simp [radioIterate, hmod0, hcv]
      · have hj_ge : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hj_lt : j < D := Nat.lt_of_succ_le hjD
        have hmod : (K * D + j) % D = j := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj_lt]
        rw [ih hj_ge (Nat.le_of_lt hj_lt), PMF.bind_map, RadioProtocol.runState_succ, PMF.map_bind]
        congr 1
        funext cfg
        simp only [Function.comp_def, RadioProtocol.step_eq_map_pi, PMF.map_comp]
        have hcoin : (fun v ↦ (radioIterate P D).coin (K * D + j) (Sum.inl (cfg v))) =
            (fun v ↦ P.coin j (cfg v)) := by
          funext v; simp [radioIterate, hmod, hj0]
        rw [hcoin]
        congr 1
        funext coins
        funext v
        have htx : (fun w ↦ (radioIterate P D).send (K * D + j) (Sum.inl (cfg w)) (coins w)) =
            (fun w ↦ P.send j (cfg w) (coins w)) := by
          funext w; simp [radioIterate, hmod, hj0]
        rw [htx]
        simp [radioIterate, hmod, hj0]
  rw [show (K + 1) * D = K * D + D by ring, RadioProtocol.run_eq_map_runState,
    radioProtocol_runState_add, PMF.map_bind, RadioProtocol.run_eq_map_runState, PMF.bind_map]
  congr 1
  funext cfg0
  rw [hblock cfg0 D hD le_rfl, PMF.map_comp]
  simp only [Function.comp_def, RadioProtocol.run_eq_map_runState]
  rfl

/-- Iterated `PMF.bind` of a time-homogeneous Markov kernel `kernel : α → PMF α`. -/
noncomputable def iterBind {α : Type*} (kernel : α → PMF α) : ℕ → α → PMF α
  | 0, x => PMF.pure x
  | k + 1, x => (iterBind kernel k x).bind kernel

@[simp]
theorem iterBind_zero {α : Type*} (kernel : α → PMF α) (x : α) :
    iterBind kernel 0 x = PMF.pure x := by
  rw [iterBind]

@[simp]
theorem iterBind_succ {α : Type*} (kernel : α → PMF α) (k : ℕ) (x : α) :
    iterBind kernel (k + 1) x = (iterBind kernel k x).bind kernel := by
  rw [iterBind]

theorem radioIterate_run_eq_iterBind {V O S R M : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol O S R M O) (D : ℕ) (hD : 0 < D) (G : SimpleGraph V) (x : V → O)
    (K : ℕ) :
    (radioIterate P D).run G x (K * D) = iterBind (fun y ↦ P.run G y D) K x := by
  induction K with
  | zero => simpa [iterBind] using radioIterate_run_zero P D G x
  | succ K ih => rw [radioIterate_run_succ P D hD G x K, ih, iterBind]

/-- `ENNReal` supermartingale inequality for a single `PMF.bind` step (no finiteness or
summability hypotheses required). -/
theorem tsum_bind_le {α : Type*} (p : PMF α) (kernel : α → PMF α) (Φ : α → ℝ≥0∞)
    (hstep : ∀ a, ∑' b, kernel a b * Φ b ≤ Φ a) :
    ∑' b, (p.bind kernel) b * Φ b ≤ ∑' a, p a * Φ a := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_le_tsum fun a ↦ ?_
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hstep a) zero_le

/-- `ENNReal` supermartingale inequality across `k` steps of `iterBind`. -/
theorem iterBind_supermartingale_le {α : Type*} (kernel : α → PMF α) (Φ : α → ℝ≥0∞)
    (hstep : ∀ a, ∑' b, kernel a b * Φ b ≤ Φ a) (k : ℕ) (x : α) :
    ∑' b, iterBind kernel k x b * Φ b ≤ Φ x := by
  induction k with
  | zero =>
    simp only [iterBind]
    rw [tsum_eq_single x]
    · simp
    · intro b hb; simp [PMF.pure_apply, hb]
  | succ k ih =>
    exact (tsum_bind_le (iterBind kernel k x) kernel Φ hstep).trans ih

/-- Markov's inequality on `ℝ≥0∞` for arbitrary `PMF`s. -/
theorem toOuterMeasure_le_of_tsum_le {α : Type*} (p : PMF α) (Φ : α → ℝ≥0∞)
    (E : Set α) (c : ℝ≥0∞) (hge : ∀ a ∈ E, c ≤ Φ a) :
    c * p.toOuterMeasure E ≤ ∑' a, p a * Φ a := by
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ E
  · rw [Set.indicator_of_mem ha, mul_comm]
    exact mul_le_mul_of_nonneg_left (hge a ha) zero_le
  · simp [Set.indicator_of_notMem ha]

/-- Inductive failure-probability accumulation for a monotone good predicate `good : α → Prop`
under `iterBind`. -/
theorem iterBind_failure_le {α : Type*} (kernel : α → PMF α) (good : α → Prop)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ a, good a → ((kernel a).toOuterMeasure {b | ¬ good b}).toReal ≤ ε)
    (k : ℕ) (x : α) (hx : good x) :
    ((iterBind kernel k x).toOuterMeasure {b | ¬ good b}).toReal ≤ (k : ℝ) * ε := by
  induction k with
  | zero =>
    have h0 : (PMF.pure x).toOuterMeasure {b | ¬ good b} = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun b ↦ ?_
      by_cases hbx : b = x
      · subst hbx; simp [Set.indicator_of_notMem, hx]
      · by_cases hb : b ∈ ({b | ¬ good b} : Set α)
        · simp [Set.indicator_of_mem hb, PMF.pure_apply, hbx]
        · simp [Set.indicator_of_notMem hb]
    simp [iterBind, h0]
  | succ k ih =>
    have h1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (iterBind kernel k x) kernel {a | good a} {b | ¬ good b} hε
      (fun a _ ha ↦ hstep a ha)
    have hcompl : ({a | good a} : Set α)ᶜ = {a | ¬ good a} := rfl
    rw [hcompl] at h1
    calc ((iterBind kernel (k + 1) x).toOuterMeasure {b | ¬ good b}).toReal
        ≤ ((iterBind kernel k x).toOuterMeasure {a | ¬ good a}).toReal + ε := h1
      _ ≤ (k : ℝ) * ε + ε := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * ε := by push_cast; ring

end RadioIterate

section StateAndProtocol

/-- Local node state between outer rounds of Algorithm `alg:RMIS` (`main.tex:559-573`).
A live node at `level = k` maintains desire level `p_t(v) = 1 / 2 ^ (k + 1) ∈ (0, 1 / 2]`. -/
@[ext]
structure RMISNodeState where
  /-- Whether this node has joined the output set `MIS`. -/
  inMIS : Bool
  /-- Whether this node is still live (neither it nor any neighbor has joined `MIS`). -/
  live : Bool
  /-- Desire-level exponent `k : ℕ`, encoding `p_t(v) = 1 / 2 ^ (k + 1)` (`k = 0` gives `1 / 2`). -/
  level : ℕ
  deriving DecidableEq

/-- Initial node state at round `t = 0`: not in MIS, live, desire level `p_0(v) = 1 / 2`. -/
def rmisInitState : RMISNodeState := ⟨false, true, 0⟩

@[simp]
theorem rmisInitState_inMIS : rmisInitState.inMIS = false := by
  unfold rmisInitState; rfl

@[simp]
theorem rmisInitState_live : rmisInitState.live = true := by
  unfold rmisInitState; rfl

@[simp]
theorem rmisInitState_level : rmisInitState.level = 0 := by
  unfold rmisInitState; rfl

/-- Desire level `p_t(v) = 1 / 2 ^ (level + 1)` of a node (`0` if already removed). -/
noncomputable def rmisDesire (s : RMISNodeState) : ℝ :=
  if s.live then (1 / 2 : ℝ) ^ (s.level + 1) else 0

/-- Optional desire level fed to `eedProtocol`: `some (1 / 2 ^ (level + 1))` if live, `none` if
removed. -/
noncomputable def rmisOptDesire (s : RMISNodeState) : Option ℝ :=
  if s.live then some ((1 / 2 : ℝ) ^ (s.level + 1)) else none

theorem rmisDesire_nonneg (s : RMISNodeState) : 0 ≤ rmisDesire s := by
  unfold rmisDesire; split_ifs <;> positivity

theorem rmisDesire_le_half (s : RMISNodeState) : rmisDesire s ≤ 1 / 2 := by
  unfold rmisDesire
  split_ifs
  · calc (1 / 2 : ℝ) ^ (s.level + 1)
        = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ s.level := by rw [pow_succ']
      _ ≤ (1 / 2 : ℝ) * 1 := by
          gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 1 / 2 := mul_one _
  · norm_num

theorem rmisOptDesire_getD (s : RMISNodeState) : (rmisOptDesire s).getD 0 = rmisDesire s := by
  unfold rmisOptDesire rmisDesire
  split_ifs <;> simp

theorem rmisOptDesire_nonneg (s : RMISNodeState) {p : ℝ} (h : rmisOptDesire s = some p) :
    0 ≤ p := by
  have hp : p = rmisDesire s := by
    have := rmisOptDesire_getD s
    simpa [h] using this
  rw [hp]; exact rmisDesire_nonneg s

theorem rmisOptDesire_le_half (s : RMISNodeState) {p : ℝ} (h : rmisOptDesire s = some p) :
    p ≤ 1 / 2 := by
  have hp : p = rmisDesire s := by
    have := rmisOptDesire_getD s
    simpa [h] using this
  rw [hp]; exact rmisDesire_le_half s

/-- Effective degree `d_t(v) = ∑_{u ∈ N(v)} p_t(u)` of node `v` in an `RMISNodeState`
configuration (`main.tex:461`). -/
noncomputable def rmisEffDeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) : ℝ :=
  effectiveDegree G (fun u ↦ rmisOptDesire (cfg u)) v

theorem rmisEffDeg_eq_effectiveDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) :
    rmisEffDeg G cfg v = effectiveDegree G (fun u ↦ rmisOptDesire (cfg u)) v := by
  unfold rmisEffDeg; rfl

theorem rmisEffDeg_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cfg : V → RMISNodeState) (v : V) :
    rmisEffDeg G cfg v = ∑ u ∈ G.neighborFinset v, rmisDesire (cfg u) := by
  unfold rmisEffDeg
  rw [effectiveDegree_eq_sum]
  exact Finset.sum_congr rfl fun u _ ↦ rmisOptDesire_getD (cfg u)

theorem rmisEffDeg_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) : 0 ≤ rmisEffDeg G cfg v := by
  classical
  rw [rmisEffDeg_eq_sum]
  exact Finset.sum_nonneg fun u _ ↦ rmisDesire_nonneg (cfg u)

theorem rmisEffDeg_le_half_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) :
    rmisEffDeg G cfg v ≤ (Fintype.card V : ℝ) / 2 := by
  classical
  rw [rmisEffDeg_eq_sum]
  calc ∑ u ∈ G.neighborFinset v, rmisDesire (cfg u)
      ≤ ∑ _u ∈ G.neighborFinset v, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ rmisDesire_le_half (cfg u)
    _ = ((G.neighborFinset v).card : ℝ) * (1 / 2 : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) * (1 / 2 : ℝ) := by
        gcongr; exact_mod_cast Finset.card_le_univ (G.neighborFinset v)
    _ = (Fintype.card V : ℝ) / 2 := by ring

/-- A node `v` is low-degree at round `t` if `d_t(v) < 1` (`main.tex:587`). -/
def IsLowDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) : Prop :=
  rmisEffDeg G cfg v < 1

/-- Type-1 golden round for node `v`: `d_t(v) < 1` and `p_t(v) = 1 / 2` (`level = 0`,
`main.tex:590`). -/
def IsGoldenType1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) : Prop :=
  (cfg v).live = true ∧ rmisEffDeg G cfg v < 1 ∧ (cfg v).level = 0

/-- Strong Type-1 golden round (`d_t(v) ≤ 1 / 100` and `level = 0`), guaranteed by the counting
argument of `lem:manygolden` (`main.tex:610`). -/
def IsStrongGoldenType1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) : Prop :=
  (cfg v).live = true ∧ rmisEffDeg G cfg v ≤ 1 / 100 ∧ (cfg v).level = 0

theorem IsStrongGoldenType1.toType1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {cfg : V → RMISNodeState} {v : V} (h : IsStrongGoldenType1 G cfg v) :
    IsGoldenType1 G cfg v :=
  ⟨h.1, by linarith [h.2.1], h.2.2⟩

/-- Type-2 golden round for node `v`: `d_t(v) ≥ 1 / 200` and at least `d_t(v) / 10` of it is
contributed by low-degree neighbors (`main.tex:591`). -/
def IsGoldenType2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) : Prop := by
  classical
  exact (cfg v).live = true ∧ (1 / 200 : ℝ) ≤ rmisEffDeg G cfg v ∧
    rmisEffDeg G cfg v / 10 ≤
      ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ (cfg u).live = true ∧ IsLowDegree G cfg u),
        rmisDesire (cfg u)

/-- A round is golden for `v` if it is either Type 1 or Type 2 (`main.tex:587-592`). -/
def IsGoldenRound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) : Prop :=
  IsGoldenType1 G cfg v ∨ IsGoldenType2 G cfg v

/-- Relaxed Type-2 golden condition at the start of round `t + 1` following a post-removal
Type-2 golden round `t`: `v` is live and has a set `L ⊆ N(v)` of live neighbors with
`d_{t+1}(u) < 2` whose desires sum to at least `1 / 4000`. -/
def IsRelaxedGoldenType2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) : Prop := by
  classical
  exact (cfg v).live = true ∧ ∃ L : Finset V, L ⊆ G.neighborFinset v ∧
    (∀ u ∈ L, (cfg u).live = true ∧ rmisEffDeg G cfg u < 2) ∧
    (1 / 4000 : ℝ) ≤ ∑ u ∈ L, rmisDesire (cfg u)

/-- Marking-time golden condition satisfied at the start of round `t + 1` whenever round `t`
was post-removal golden (`IsStrongGoldenType1 ∨ IsGoldenType2`). -/
def IsNextRoundGolden {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg : V → RMISNodeState) (v : V) : Prop :=
  IsGoldenType1 G cfg v ∨ IsRelaxedGoldenType2 G cfg v

/-- Sub-protocol 1 (1 round): each live node independently marks itself with probability
`p_t(v) = 1 / 2 ^ (level + 1)`. -/
noncomputable def rmisMarkSub :
    RadioProtocol RMISNodeState (RMISNodeState × Bool) Bool Unit (RMISNodeState × Bool) where
  init s := (s, false)
  coin _ st := if st.1.live then bernoulliReal (rmisDesire st.1) else PMF.pure false
  send _ _ _ := none
  recv _ st c _ := (st.1, c)
  output st := st

/-- Sub-protocol 2 (`R_dec * L` rounds): marked nodes run `Decay`, then each marked node that
heard no neighbor joins `MIS`. -/
noncomputable def rmisJoinSub (L : ℕ) :
    RadioProtocol (RMISNodeState × Bool) (RMISNodeState × Bool × DecayState Unit) Bool Unit
      (RMISNodeState × Bool) where
  init st := (st.1, st.2, (decayProtocol Unit L).init (if st.2 then some () else none))
  coin r st := (decayProtocol Unit L).coin r st.2.2
  send r st c := (decayProtocol Unit L).send r st.2.2 c
  recv r st c h := (st.1, st.2.1, (decayProtocol Unit L).recv r st.2.2 c h)
  output st :=
    let joins := st.1.live && st.2.1 && ((decayProtocol Unit L).output st.2.2).isNone
    (⟨st.1.inMIS || joins, st.1.live && !joins, st.1.level⟩, joins)

/-- Sub-protocol 3 (`R_dec * L` rounds): newly joined `MIS` nodes run `Decay`, then joined nodes
and their neighbors remove themselves from the graph (`live := false`). -/
noncomputable def rmisRemoveSub (L : ℕ) :
    RadioProtocol (RMISNodeState × Bool) (RMISNodeState × DecayState Unit) Bool Unit
      RMISNodeState where
  init st := (st.1, (decayProtocol Unit L).init (if st.2 then some () else none))
  coin r st := (decayProtocol Unit L).coin r st.2
  send r st c := (decayProtocol Unit L).send r st.2 c
  recv r st c h := (st.1, (decayProtocol Unit L).recv r st.2 c h)
  output st :=
    let removed := st.1.inMIS || ((decayProtocol Unit L).output st.2).isSome
    ⟨st.1.inMIS, st.1.live && !removed, st.1.level⟩

/-- Sub-protocol 4 (`L * T_eed` rounds): live nodes run `EstimateEffectiveDegree` and update
their desire level (`level + 1` if `high`, `level - 1` if `low`). -/
noncomputable def rmisUpdateSub (T_eed : ℕ) :
    RadioProtocol RMISNodeState (RMISNodeState × EEDState) Bool Unit RMISNodeState where
  init s := (s, (eedProtocol T_eed).init (rmisOptDesire s))
  coin r st := (eedProtocol T_eed).coin r st.2
  send r st c := (eedProtocol T_eed).send r st.2 c
  recv r st c h := (st.1, (eedProtocol T_eed).recv r st.2 c h)
  output st :=
    if st.1.live then
      match (eedProtocol T_eed).output st.2 with
      | EEDResult.high => ⟨st.1.inMIS, true, st.1.level + 1⟩
      | EEDResult.low => ⟨st.1.inMIS, true, st.1.level - 1⟩
    else st.1

/-- Number of radio time-steps in one outer round of Algorithm `alg:RMIS` (`O(log^2 n)`). -/
def rmisRoundLen (L R_dec T_eed : ℕ) : ℕ :=
  1 + R_dec * L + R_dec * L + L * T_eed

theorem rmisRoundLen_eq (L R_dec T_eed : ℕ) :
    rmisRoundLen L R_dec T_eed = 1 + R_dec * L + R_dec * L + L * T_eed := by
  unfold rmisRoundLen; rfl

theorem rmisRoundLen_pos (L R_dec T_eed : ℕ) : 0 < rmisRoundLen L R_dec T_eed := by
  unfold rmisRoundLen; omega

/-- State type of one full outer round of `alg:RMIS`. -/
abbrev RMISOneRoundState :=
  (((RMISNodeState × Bool) ⊕ (RMISNodeState × Bool × DecayState Unit)) ⊕
    (RMISNodeState × DecayState Unit)) ⊕ (RMISNodeState × EEDState)

/-- Coin type of one full outer round of `alg:RMIS`. -/
abbrev RMISOneRoundCoin := ((Bool ⊕ Bool) ⊕ Bool) ⊕ Bool

/-- Message type of one full outer round of `alg:RMIS`. -/
abbrev RMISOneRoundMsg := ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit

/-- One full outer round of Algorithm `alg:RMIS` (`main.tex:561-571`), formed by sequential
composition of marking (`1` round), marked-node `Decay` (`R_dec * L` rounds), MIS-node `Decay`
(`R_dec * L` rounds), and `EstimateEffectiveDegree` (`L * T_eed` rounds). -/
noncomputable def rmisOneRoundProtocol (L R_dec T_eed : ℕ) :
    RadioProtocol RMISNodeState RMISOneRoundState RMISOneRoundCoin RMISOneRoundMsg RMISNodeState :=
  ((rmisMarkSub.seq 1 (rmisJoinSub L)).seq (1 + R_dec * L) (rmisRemoveSub L)).seq
    (1 + R_dec * L + R_dec * L) (rmisUpdateSub T_eed)

/-- **Algorithm `alg:RMIS` (`main.tex:559-573`)**: full `ComputeMIS` radio network protocol.
Every node starts with `Unit` input (initialized to `rmisInitState`), executes iterated outer
rounds of `rmisOneRoundProtocol`, and outputs `true` iff it joined the MIS. -/
noncomputable def radioMISProtocol (L R_dec T_eed : ℕ) :
    RadioProtocol Unit (RMISOneRoundState ⊕ RMISNodeState) RMISOneRoundCoin RMISOneRoundMsg Bool :=
  ((radioIterate (rmisOneRoundProtocol L R_dec T_eed) (rmisRoundLen L R_dec T_eed)).comapInput
    (fun _ ↦ rmisInitState)).mapOutput (fun s ↦ s.inMIS)

theorem radioMISProtocol_run_eq {V : Type*} [Fintype V] (L R_dec T_eed : ℕ)
    (G : SimpleGraph V) (T : ℕ) :
    (radioMISProtocol L R_dec T_eed).run G (fun _ ↦ ()) T =
      ((radioIterate (rmisOneRoundProtocol L R_dec T_eed) (rmisRoundLen L R_dec T_eed)).run
        G (fun _ ↦ rmisInitState) T).map (fun cfg v ↦ (cfg v).inMIS) := by
  unfold radioMISProtocol
  rw [RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run]
  rfl

/-- Deterministic post-join state from `(cfg, m, h_join)`. -/
def applyJoin {V : Type*} (cfg : V → RMISNodeState) (m : V → Bool)
    (h_join : V → Option Unit) (v : V) : RMISNodeState × Bool :=
  let joins := (cfg v).live && m v && (h_join v).isNone
  (⟨(cfg v).inMIS || joins, (cfg v).live && !joins, (cfg v).level⟩, joins)

/-- Deterministic post-removal state from `(cfg_j, h_rem)`. -/
def applyRemove {V : Type*} (cfg_j : V → RMISNodeState × Bool)
    (h_rem : V → Option Unit) (v : V) : RMISNodeState :=
  let removed := (cfg_j v).1.inMIS || (h_rem v).isSome
  ⟨(cfg_j v).1.inMIS, (cfg_j v).1.live && !removed, (cfg_j v).1.level⟩

/-- Deterministic post-EED state from `(cfg_post, res)`. -/
def applyUpdate {V : Type*} (cfg_post : V → RMISNodeState)
    (res : V → EEDResult) (v : V) : RMISNodeState :=
  if (cfg_post v).live then
    match res v with
    | EEDResult.high => ⟨(cfg_post v).inMIS, true, (cfg_post v).level + 1⟩
    | EEDResult.low => ⟨(cfg_post v).inMIS, true, (cfg_post v).level - 1⟩
  else cfg_post v

@[simp]
theorem applyJoin_fst {V : Type*} (cfg : V → RMISNodeState) (m : V → Bool)
    (h_join : V → Option Unit) (v : V) :
    (applyJoin cfg m h_join v).1 =
      ⟨(cfg v).inMIS || (applyJoin cfg m h_join v).2,
        (cfg v).live && !(applyJoin cfg m h_join v).2, (cfg v).level⟩ := by
  unfold applyJoin; rfl

@[simp]
theorem applyJoin_snd {V : Type*} (cfg : V → RMISNodeState) (m : V → Bool)
    (h_join : V → Option Unit) (v : V) :
    (applyJoin cfg m h_join v).2 = ((cfg v).live && m v && (h_join v).isNone) := by
  unfold applyJoin; rfl

@[simp]
theorem applyRemove_inMIS {V : Type*} (cfg_j : V → RMISNodeState × Bool)
    (h_rem : V → Option Unit) (v : V) :
    (applyRemove cfg_j h_rem v).inMIS = (cfg_j v).1.inMIS := by
  unfold applyRemove; rfl

@[simp]
theorem applyRemove_live {V : Type*} (cfg_j : V → RMISNodeState × Bool)
    (h_rem : V → Option Unit) (v : V) :
    (applyRemove cfg_j h_rem v).live =
      ((cfg_j v).1.live && !((cfg_j v).1.inMIS || (h_rem v).isSome)) := by
  unfold applyRemove; rfl

@[simp]
theorem applyRemove_level {V : Type*} (cfg_j : V → RMISNodeState × Bool)
    (h_rem : V → Option Unit) (v : V) :
    (applyRemove cfg_j h_rem v).level = (cfg_j v).1.level := by
  unfold applyRemove; rfl

@[simp]
theorem applyUpdate_live {V : Type*} (cfg_post : V → RMISNodeState)
    (res : V → EEDResult) (v : V) : (applyUpdate cfg_post res v).live = (cfg_post v).live := by
  unfold applyUpdate
  cases h : (cfg_post v).live
  · simp [h]
  · cases res v <;> simp

@[simp]
theorem applyUpdate_inMIS {V : Type*} (cfg_post : V → RMISNodeState)
    (res : V → EEDResult) (v : V) : (applyUpdate cfg_post res v).inMIS = (cfg_post v).inMIS := by
  unfold applyUpdate
  cases h : (cfg_post v).live
  · simp
  · cases res v <;> simp

theorem applyUpdate_level_of_high {V : Type*} (cfg_post : V → RMISNodeState)
    (res : V → EEDResult) {v : V} (hlv : (cfg_post v).live = true)
    (hr : res v = EEDResult.high) :
    (applyUpdate cfg_post res v).level = (cfg_post v).level + 1 := by
  unfold applyUpdate; simp [hlv, hr]

theorem applyUpdate_level_of_low {V : Type*} (cfg_post : V → RMISNodeState)
    (res : V → EEDResult) {v : V} (hlv : (cfg_post v).live = true)
    (hr : res v = EEDResult.low) :
    (applyUpdate cfg_post res v).level = (cfg_post v).level - 1 := by
  unfold applyUpdate; simp [hlv, hr]

private theorem rmisMarkSub_run_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (cfg : V → RMISNodeState) :
    rmisMarkSub.run G cfg 1 =
      (Cslib.Probability.PMF.pi fun u ↦
        if (cfg u).live then bernoulliReal (rmisDesire (cfg u)) else PMF.pure false).map
        fun m v ↦ (cfg v, m v) := by
  rw [RadioProtocol.run_eq_map_runState, RadioProtocol.runState_succ, RadioProtocol.runState_zero,
    PMF.pure_bind, RadioProtocol.step_eq_map_pi, PMF.map_comp]
  rfl

private lemma run_eq_map_of_stateMap {V I₁ S₁ R M O₁ I₂ S₂ O₂ : Type*} [Fintype V] [Finite R]
    (G : SimpleGraph V) (P : RadioProtocol I₁ S₁ R M O₁) (Q : RadioProtocol I₂ S₂ R M O₂)
    (x : V → I₁) (y : V → I₂) (f : (V → S₂) → (V → S₁)) (g : (V → O₂) → (V → O₁))
    (h0 : (fun v ↦ P.init (x v)) = f (fun v ↦ Q.init (y v)))
    (hstep : ∀ (t : ℕ) (d : V → S₂), P.step G t (f d) = (Q.step G t d).map f)
    (hout : ∀ d : V → S₂, (fun v ↦ P.output (f d v)) = g (fun v ↦ Q.output (d v)))
    (T : ℕ) :
    P.run G x T = (Q.run G y T).map g := by
  have hst : ∀ k : ℕ, P.runState G x k = (Q.runState G y k).map f := by
    intro k
    induction k with
    | zero => simp [RadioProtocol.runState_zero, h0]
    | succ k ih =>
      rw [RadioProtocol.runState_succ, ih, PMF.bind_map, RadioProtocol.runState_succ, PMF.map_bind]
      congr 1; funext d
      exact hstep k d
  rw [RadioProtocol.run_eq_map_runState, hst T, RadioProtocol.run_eq_map_runState,
    PMF.map_comp, PMF.map_comp]
  congr 1; funext d; exact hout d

private theorem rmisJoinSub_run_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L : ℕ) (x : V → RMISNodeState × Bool) (T : ℕ) :
    (rmisJoinSub L).run G x T =
      ((decayProtocol Unit L).run G (fun v ↦ if (x v).2 then some () else none) T).map
        fun h v ↦ applyJoin (fun w ↦ (x w).1) (fun w ↦ (x w).2) h v :=
  run_eq_map_of_stateMap G (rmisJoinSub L) (decayProtocol Unit L) x
    (fun v ↦ if (x v).2 then some () else none)
    (fun d v ↦ ((x v).1, (x v).2, d v))
    (fun h v ↦ applyJoin (fun w ↦ (x w).1) (fun w ↦ (x w).2) h v)
    rfl (fun _ _ ↦ by simp only [RadioProtocol.step_eq_map_pi, PMF.map_comp]; rfl) (fun _ ↦ rfl) T

private theorem rmisRemoveSub_run_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L : ℕ) (x : V → RMISNodeState × Bool) (T : ℕ) :
    (rmisRemoveSub L).run G x T =
      ((decayProtocol Unit L).run G (fun v ↦ if (x v).2 then some () else none) T).map
        fun h v ↦ applyRemove x h v :=
  run_eq_map_of_stateMap G (rmisRemoveSub L) (decayProtocol Unit L) x
    (fun v ↦ if (x v).2 then some () else none)
    (fun d v ↦ ((x v).1, d v))
    (fun h v ↦ applyRemove x h v)
    rfl (fun _ _ ↦ by simp only [RadioProtocol.step_eq_map_pi, PMF.map_comp]; rfl) (fun _ ↦ rfl) T

private theorem rmisUpdateSub_run_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T_eed : ℕ) (x : V → RMISNodeState) (T : ℕ) :
    (rmisUpdateSub T_eed).run G x T =
      ((eedProtocol T_eed).run G (fun v ↦ rmisOptDesire (x v)) T).map
        fun res v ↦ applyUpdate x res v :=
  run_eq_map_of_stateMap G (rmisUpdateSub T_eed) (eedProtocol T_eed) x
    (fun v ↦ rmisOptDesire (x v))
    (fun d v ↦ (x v, d v))
    (fun res v ↦ applyUpdate x res v)
    rfl (fun _ _ ↦ by simp only [RadioProtocol.step_eq_map_pi, PMF.map_comp]; rfl) (fun _ ↦ rfl) T

/-- Exact 4-stage `PMF.bind` decomposition of one outer round of `alg:RMIS`. -/
theorem rmisOneRound_run_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L R_dec T_eed : ℕ) (cfg : V → RMISNodeState) :
    (rmisOneRoundProtocol L R_dec T_eed).run G cfg (rmisRoundLen L R_dec T_eed) =
      (Cslib.Probability.PMF.pi fun u ↦
        if (cfg u).live then bernoulliReal (rmisDesire (cfg u)) else PMF.pure false).bind
        fun m ↦
          ((decayProtocol Unit L).run G (fun u ↦ if m u then some () else none)
            (R_dec * L)).bind fun h_join ↦
            let cfg_j := applyJoin cfg m h_join
            ((decayProtocol Unit L).run G (fun u ↦ if (cfg_j u).2 then some () else none)
              (R_dec * L)).bind fun h_rem ↦
              let cfg_post := applyRemove cfg_j h_rem
              ((eedProtocol T_eed).run G (fun u ↦ rmisOptDesire (cfg_post u))
                (L * T_eed)).map fun res ↦ applyUpdate cfg_post res := by
  unfold rmisOneRoundProtocol rmisRoundLen
  rw [RadioProtocol.seq_run, RadioProtocol.seq_run, RadioProtocol.seq_run,
    rmisMarkSub_run_one, PMF.bind_bind, PMF.bind_bind, PMF.bind_map]
  congr 1; funext m
  simp only [Function.comp_def, rmisJoinSub_run_eq, PMF.bind_map]
  congr 1; funext h_join
  simp only [Function.comp_def, rmisRemoveSub_run_eq, PMF.bind_map]
  congr 1; funext h_rem
  simp only [rmisUpdateSub_run_eq]

end StateAndProtocol

section ManyGolden

/-- Deterministic transition relation between consecutive post-removal configurations
`cfg_t → cfg_{t+1}` when `EstimateEffectiveDegree` satisfies `EEDSpec` (`main.tex:582`). -/
def RMISPostStep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c₁ c₂ : V → RMISNodeState) : Prop :=
  (∀ u, (c₂ u).live = true → (c₁ u).live = true) ∧
  (∀ u, (c₁ u).live = true →
    ((c₂ u).level = (c₁ u).level + 1 ∨ (c₂ u).level = (c₁ u).level - 1) ∧
    (1 ≤ rmisEffDeg G c₁ u → (c₂ u).level = (c₁ u).level + 1) ∧
    (rmisEffDeg G c₁ u ≤ 1 / 100 → (c₂ u).level = (c₁ u).level - 1))

theorem rmisPostStep_mk {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c₁ c₂ : V → RMISNodeState}
    (h1 : ∀ u, (c₂ u).live = true → (c₁ u).live = true)
    (h2 : ∀ u, (c₁ u).live = true →
      ((c₂ u).level = (c₁ u).level + 1 ∨ (c₂ u).level = (c₁ u).level - 1) ∧
      (1 ≤ rmisEffDeg G c₁ u → (c₂ u).level = (c₁ u).level + 1) ∧
      (rmisEffDeg G c₁ u ≤ 1 / 100 → (c₂ u).level = (c₁ u).level - 1)) :
    RMISPostStep G c₁ c₂ :=
  ⟨h1, h2⟩

private theorem rmisDesire_step_le_double {s₁ s₂ : RMISNodeState}
    (hlive : s₂.live = true → s₁.live = true)
    (hlev : s₁.live = true → s₂.level = s₁.level + 1 ∨ s₂.level = s₁.level - 1) :
    rmisDesire s₂ ≤ 2 * rmisDesire s₁ := by
  unfold rmisDesire
  by_cases h2 : s₂.live = true
  · have h1 : s₁.live = true := hlive h2
    simp only [h2, h1, ↓reduceIte]
    rcases hlev h1 with heq | heq
    · rw [heq, pow_succ]
      have : 0 ≤ (1 / 2 : ℝ) ^ (s₁.level + 1) := by positivity
      linarith
    · rw [heq]
      cases hk : s₁.level with
      | zero => simp; norm_num
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ (1 / 2 : ℝ) (k + 1)]
        linarith
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> positivity

private theorem rmisDesire_step_le_half {s₁ s₂ : RMISNodeState}
    (hlive : s₂.live = true → s₁.live = true)
    (hinc : s₁.live = true → s₂.level = s₁.level + 1) :
    rmisDesire s₂ ≤ (1 / 2 : ℝ) * rmisDesire s₁ := by
  unfold rmisDesire
  by_cases h2 : s₂.live = true
  · have h1 : s₁.live = true := hlive h2
    simp only [h2, h1, ↓reduceIte]
    rw [hinc h1, pow_succ]
    ring_nf; rfl
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> positivity

private theorem rmisEffDeg_step_le_double {V : Type*} [Fintype V] (G : SimpleGraph V)
    {c₁ c₂ : V → RMISNodeState} (hstep : RMISPostStep G c₁ c₂) (v : V) :
    rmisEffDeg G c₂ v ≤ 2 * rmisEffDeg G c₁ v := by
  classical
  rw [rmisEffDeg_eq_sum, rmisEffDeg_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ rmisDesire_step_le_double (hstep.1 u) fun hl ↦ (hstep.2 u hl).1

/-- Core contraction step of Lemma `lem:manygolden` (`main.tex:612-614`): when round `t` is not
Type-2 golden for `v`, `d_t(v) ≥ 1 / 200`, and `v` is live, `d_{t+1}(v) ≤ (2 / 3) * d_t(v)`. -/
private theorem rmisEffDeg_step_le_two_thirds {V : Type*} [Fintype V] (G : SimpleGraph V)
    {c₁ c₂ : V → RMISNodeState} (hstep : RMISPostStep G c₁ c₂) (v : V)
    (hlive : (c₁ v).live = true) (hd : (1 / 200 : ℝ) ≤ rmisEffDeg G c₁ v)
    (hnot : ¬ IsGoldenType2 G c₁ v) :
    rmisEffDeg G c₂ v ≤ (2 / 3 : ℝ) * rmisEffDeg G c₁ v := by
  classical
  let L := (G.neighborFinset v).filter (fun u ↦ (c₁ u).live = true ∧ IsLowDegree G c₁ u)
  let H := (G.neighborFinset v).filter (fun u ↦ ¬ ((c₁ u).live = true ∧ IsLowDegree G c₁ u))
  have hsumL_lt : ∑ u ∈ L, rmisDesire (c₁ u) < rmisEffDeg G c₁ v / 10 := by
    by_contra hge
    push Not at hge
    exact hnot ⟨hlive, hd, hge⟩
  have hpart : ∀ f : V → ℝ,
      ∑ u ∈ G.neighborFinset v, f u = (∑ u ∈ L, f u) + (∑ u ∈ H, f u) := fun f ↦ by
    simpa [L, H] using (Finset.sum_filter_add_sum_filter_not (G.neighborFinset v)
      (fun u ↦ (c₁ u).live = true ∧ IsLowDegree G c₁ u) f).symm
  have hL_le : ∑ u ∈ L, rmisDesire (c₂ u) ≤ 2 * ∑ u ∈ L, rmisDesire (c₁ u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦
      rmisDesire_step_le_double (hstep.1 u) fun hl ↦ (hstep.2 u hl).1
  have hH_le : ∑ u ∈ H, rmisDesire (c₂ u) ≤ (1 / 2 : ℝ) * ∑ u ∈ H, rmisDesire (c₁ u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hnotL : ¬ ((c₁ u).live = true ∧ IsLowDegree G c₁ u) := (Finset.mem_filter.mp hu).2
    refine rmisDesire_step_le_half (hstep.1 u) fun hl ↦ ?_
    have hhi : 1 ≤ rmisEffDeg G c₁ u := by
      by_contra hlt
      exact hnotL ⟨hl, by unfold IsLowDegree; linarith⟩
    exact (hstep.2 u hl).2.1 hhi
  have htot : (∑ u ∈ L, rmisDesire (c₁ u)) + (∑ u ∈ H, rmisDesire (c₁ u)) =
      rmisEffDeg G c₁ v := by
    rw [← hpart, rmisEffDeg_eq_sum]
  rw [rmisEffDeg_eq_sum, hpart]
  linarith

/-- **Lemma `lem:manygolden` (`main.tex:596-623`)**, exact counting version: along any valid
sequence of `T` post-removal rounds `cfg` starting at `level = 0` where `v` remains live
throughout, writing `g₁` for the count of strong Type-1 golden rounds and `g₂` for the count of
Type-2 golden rounds, if `75 * n ≤ 2 ^ B` (for `n = Fintype.card V ≥ 1`), then
`T ≤ g₁ + 6 * g₂ + 4 * B`. -/
theorem many_golden_rounds_count {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 1 ≤ Fintype.card V) (T B : ℕ) (hB : 75 * Fintype.card V ≤ 2 ^ B)
    (cfg : ℕ → V → RMISNodeState) (v : V)
    (hinit : (cfg 0 v).level = 0)
    (hlive : ∀ t ≤ T, (cfg t v).live = true)
    (hstep : ∀ t < T, RMISPostStep G (cfg t) (cfg (t + 1))) :
    T ≤ (by classical
      exact (Finset.range T).filter (fun t ↦ IsStrongGoldenType1 G (cfg t) v) : Finset ℕ).card +
      6 * (by classical
        exact (Finset.range T).filter (fun t ↦ IsGoldenType2 G (cfg t) v) : Finset ℕ).card +
      4 * B := by
  classical
  let S_h := (Finset.range T).filter (fun t ↦ (1 / 100 : ℝ) < rmisEffDeg G (cfg t) v)
  let S_g1 := (Finset.range T).filter (fun t ↦ IsStrongGoldenType1 G (cfg t) v)
  let S_g2 := (Finset.range T).filter (fun t ↦ IsGoldenType2 G (cfg t) v)
  let S_inc := (Finset.range T).filter (fun t ↦ (cfg (t + 1) v).level = (cfg t v).level + 1)
  let S_dec := (Finset.range T).filter
    (fun t ↦ 0 < (cfg t v).level ∧ (cfg (t + 1) v).level = (cfg t v).level - 1)
  have hinc_sub : S_inc ⊆ S_h := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htR, hinc⟩
    have ht_lt : t < T := Finset.mem_range.mp htR
    refine Finset.mem_filter.mpr ⟨htR, ?_⟩
    by_contra hle
    push Not at hle
    have hdec := ((hstep t ht_lt).2 v (hlive t (le_of_lt ht_lt))).2.2 hle
    omega
  have hdec_le_inc : ∀ k ≤ T,
      ((Finset.range k).filter
        (fun t ↦ 0 < (cfg t v).level ∧ (cfg (t + 1) v).level = (cfg t v).level - 1)).card +
      (cfg k v).level =
      ((Finset.range k).filter (fun t ↦ (cfg (t + 1) v).level = (cfg t v).level + 1)).card := by
    intro k
    induction k with
    | zero => intro _; simp [hinit]
    | succ k ih =>
      intro hk
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      have ihk := ih (Nat.le_of_lt hk_lt)
      rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      have hnotmem : ∀ p : ℕ → Prop, [DecidablePred p] →
          k ∉ (Finset.range k).filter p := fun p _ h ↦
        (Nat.lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
      rcases ((hstep k hk_lt).2 v (hlive k (le_of_lt hk_lt))).1 with hup | hdn
      · have hnotdec : ¬ (0 < (cfg k v).level ∧ (cfg (k + 1) v).level = (cfg k v).level - 1) := by
          omega
        rw [ite_eq_left hup, ite_eq_right fun h ↦ (hnotdec h).elim,
          Finset.card_insert_of_notMem (hnotmem _)]
        omega
      · have hnotinc : ¬ ((cfg (k + 1) v).level = (cfg k v).level + 1) := by omega
        by_cases hpos : 0 < (cfg k v).level
        · have hdec : 0 < (cfg k v).level ∧ (cfg (k + 1) v).level = (cfg k v).level - 1 :=
            ⟨hpos, hdn⟩
          rw [ite_eq_left hdec, ite_eq_right fun h ↦ (hnotinc h).elim,
            Finset.card_insert_of_notMem (hnotmem _)]
          omega
        · have h0 : (cfg k v).level = 0 := by omega
          have hnotdec : ¬ (0 < (cfg k v).level ∧ (cfg (k + 1) v).level = (cfg k v).level - 1) := by
            omega
          rw [ite_eq_right fun h ↦ (hnotdec h).elim, ite_eq_right fun h ↦ (hnotinc h).elim]
          omega
  have hdec_le_h : S_dec.card ≤ S_h.card := by
    have h1 : S_dec.card ≤ S_inc.card := by
      have := hdec_le_inc T le_rfl
      dsimp [S_dec, S_inc]
      omega
    exact h1.trans (Finset.card_le_card hinc_sub)
  have hT_le : T ≤ S_g1.card + 2 * S_h.card := by
    have hcov : Finset.range T ⊆ S_g1 ∪ (S_h ∪ S_dec) := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.mp ht
      by_cases hh : (1 / 100 : ℝ) < rmisEffDeg G (cfg t) v
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hh⟩))
      · push Not at hh
        by_cases hlev0 : (cfg t v).level = 0
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨ht, ⟨hlive t (le_of_lt ht_lt), hh, hlev0⟩⟩)
        · have hdn := ((hstep t ht_lt).2 v (hlive t (le_of_lt ht_lt))).2.2 hh
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨ht, ⟨Nat.pos_of_ne_zero hlev0, hdn⟩⟩))
    have hcard := Finset.card_le_card hcov
    rw [Finset.card_range] at hcard
    have h1 := Finset.card_union_le S_g1 (S_h ∪ S_dec)
    have h2 := Finset.card_union_le S_h S_dec
    omega
  let W (t : ℕ) : ℝ :=
    if (1 / 100 : ℝ) < rmisEffDeg G (cfg t) v then 100 * rmisEffDeg G (cfg t) v else 2 / 3
  let hc (k : ℕ) : ℕ :=
    ((Finset.range k).filter (fun t ↦ (1 / 100 : ℝ) < rmisEffDeg G (cfg t) v)).card
  let g2c (k : ℕ) : ℕ :=
    ((Finset.range k).filter (fun t ↦ IsGoldenType2 G (cfg t) v)).card
  have hpot : ∀ k ≤ T,
      W k * (3 / 2 : ℝ) ^ (hc k) ≤ W 0 * (3 : ℝ) ^ (g2c k) := by
    intro k
    induction k with
    | zero => intro _; simp [hc, g2c]
    | succ k ih =>
      intro hk
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      have ihk := ih (Nat.le_of_lt hk_lt)
      have hnotmem : ∀ p : ℕ → Prop, [DecidablePred p] →
          k ∉ (Finset.range k).filter p := fun p _ h ↦
        (Nat.lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
      have hdb : rmisEffDeg G (cfg (k + 1)) v ≤ 2 * rmisEffDeg G (cfg k) v :=
        rmisEffDeg_step_le_double G (hstep k hk_lt) v
      have hstep_pot :
          W (k + 1) * (if (1 / 100 : ℝ) < rmisEffDeg G (cfg k) v then (3 / 2 : ℝ) else 1) ≤
          W k * (if IsGoldenType2 G (cfg k) v then (3 : ℝ) else 1) := by
        by_cases hh : (1 / 100 : ℝ) < rmisEffDeg G (cfg k) v
        · by_cases hg2 : IsGoldenType2 G (cfg k) v
          · simp only [hh, hg2, ↓reduceIte, W]
            split_ifs <;> linarith
          · have h23 : rmisEffDeg G (cfg (k + 1)) v ≤ (2 / 3 : ℝ) * rmisEffDeg G (cfg k) v :=
              rmisEffDeg_step_le_two_thirds G (hstep k hk_lt) v (hlive k (le_of_lt hk_lt))
                (by linarith) hg2
            simp only [hh, hg2, ↓reduceIte, W]
            split_ifs <;> linarith
        · push Not at hh
          by_cases hg2 : IsGoldenType2 G (cfg k) v
          · simp only [show ¬ ((1 / 100 : ℝ) < rmisEffDeg G (cfg k) v) by linarith,
              hg2, ↓reduceIte, W]
            split_ifs <;> linarith
          · have hh'_le : rmisEffDeg G (cfg (k + 1)) v ≤ 1 / 100 := by
              by_cases h200 : (1 / 200 : ℝ) ≤ rmisEffDeg G (cfg k) v
              · have h23 := rmisEffDeg_step_le_two_thirds G (hstep k hk_lt) v
                  (hlive k (le_of_lt hk_lt)) h200 hg2
                linarith
              · linarith
            simp only [show ¬ ((1 / 100 : ℝ) < rmisEffDeg G (cfg k) v) by linarith,
              show ¬ ((1 / 100 : ℝ) < rmisEffDeg G (cfg (k + 1)) v) by linarith,
              hg2, ↓reduceIte, W]
            norm_num
      have hhc : (3 / 2 : ℝ) ^ hc (k + 1) =
          (3 / 2 : ℝ) ^ hc k *
            (if (1 / 100 : ℝ) < rmisEffDeg G (cfg k) v then (3 / 2 : ℝ) else 1) := by
        dsimp [hc]
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs
        · rw [Finset.card_insert_of_notMem (hnotmem _), pow_succ]
        · rw [mul_one]
      have hg2c : (3 : ℝ) ^ g2c (k + 1) =
          (3 : ℝ) ^ g2c k * (if IsGoldenType2 G (cfg k) v then (3 : ℝ) else 1) := by
        dsimp [g2c]
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs
        · rw [Finset.card_insert_of_notMem (hnotmem _), pow_succ]
        · rw [mul_one]
      rw [hhc, hg2c]
      calc W (k + 1) * ((3 / 2 : ℝ) ^ hc k *
              (if (1 / 100 : ℝ) < rmisEffDeg G (cfg k) v then (3 / 2 : ℝ) else 1))
          = (W (k + 1) * (if (1 / 100 : ℝ) < rmisEffDeg G (cfg k) v then (3 / 2 : ℝ) else 1)) *
              (3 / 2 : ℝ) ^ hc k := by ring
        _ ≤ (W k * (if IsGoldenType2 G (cfg k) v then (3 : ℝ) else 1)) *
              (3 / 2 : ℝ) ^ hc k :=
            mul_le_mul_of_nonneg_right hstep_pot (by positivity)
        _ = (W k * (3 / 2 : ℝ) ^ hc k) *
              (if IsGoldenType2 G (cfg k) v then (3 : ℝ) else 1) := by ring
        _ ≤ (W 0 * (3 : ℝ) ^ g2c k) *
              (if IsGoldenType2 G (cfg k) v then (3 : ℝ) else 1) :=
            mul_le_mul_of_nonneg_right ihk (by split_ifs <;> norm_num)
        _ = W 0 * ((3 : ℝ) ^ g2c k *
              (if IsGoldenType2 G (cfg k) v then (3 : ℝ) else 1)) := by ring
  have hW0 : W 0 ≤ 50 * (Fintype.card V : ℝ) := by
    have h0 := rmisEffDeg_le_half_card G (cfg 0) v
    have hn_real : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    dsimp [W]
    split_ifs <;> linarith
  have hWT : (2 / 3 : ℝ) ≤ W T := by
    dsimp [W]; split_ifs <;> linarith
  have hpow_le : (3 / 2 : ℝ) ^ S_h.card ≤ (3 / 2 : ℝ) ^ (2 * B + 3 * S_g2.card) := by
    have hmain := hpot T le_rfl
    have h75 : (3 / 2 : ℝ) ^ S_h.card ≤ 75 * (Fintype.card V : ℝ) * (3 : ℝ) ^ S_g2.card := by
      have h1 : (2 / 3 : ℝ) * (3 / 2 : ℝ) ^ S_h.card ≤ W T * (3 / 2 : ℝ) ^ hc T :=
        mul_le_mul_of_nonneg_right hWT (by positivity)
      have h2 : W 0 * (3 : ℝ) ^ g2c T ≤ 50 * (Fintype.card V : ℝ) * (3 : ℝ) ^ S_g2.card :=
        mul_le_mul_of_nonneg_right hW0 (by positivity)
      linarith
    have h2B : 75 * (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast hB
    have h2_le : (2 : ℝ) ^ B ≤ (3 / 2 : ℝ) ^ (2 * B) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) B
    have h3_le : (3 : ℝ) ^ S_g2.card ≤ (3 / 2 : ℝ) ^ (3 * S_g2.card) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) S_g2.card
    calc (3 / 2 : ℝ) ^ S_h.card
        ≤ 75 * (Fintype.card V : ℝ) * (3 : ℝ) ^ S_g2.card := h75
      _ ≤ (2 : ℝ) ^ B * (3 : ℝ) ^ S_g2.card :=
          mul_le_mul_of_nonneg_right h2B (by positivity)
      _ ≤ (3 / 2 : ℝ) ^ (2 * B) * (3 / 2 : ℝ) ^ (3 * S_g2.card) :=
          mul_le_mul h2_le h3_le (by positivity) (by positivity)
      _ = (3 / 2 : ℝ) ^ (2 * B + 3 * S_g2.card) := (pow_add _ _ _).symm
  have hh_le : S_h.card ≤ 2 * B + 3 * S_g2.card := by
    by_contra hgt
    push Not at hgt
    have hstrict : (3 / 2 : ℝ) ^ (2 * B + 3 * S_g2.card) < (3 / 2 : ℝ) ^ S_h.card :=
      pow_lt_pow_right₀ (by norm_num) hgt
    linarith
  dsimp [S_g1, S_g2] at hT_le hh_le
  omega

/-- **Lemma `lem:manygolden` (`main.tex:596-605`)**: if `v` stays live through `T ≥ 7 * M + 4 * B`
valid post-removal rounds (with `75 * n ≤ 2 ^ B`), then `v` experiences either at least `M`
strong Type-1 golden rounds or at least `M` Type-2 golden rounds. -/
theorem many_golden_rounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 1 ≤ Fintype.card V) (T B M : ℕ)
    (hB : 75 * Fintype.card V ≤ 2 ^ B) (hT : 7 * M + 4 * B ≤ T)
    (cfg : ℕ → V → RMISNodeState) (v : V)
    (hinit : (cfg 0 v).level = 0)
    (hlive : ∀ t ≤ T, (cfg t v).live = true)
    (hstep : ∀ t < T, RMISPostStep G (cfg t) (cfg (t + 1))) :
    M ≤ (by classical
      exact (Finset.range T).filter (fun t ↦ IsStrongGoldenType1 G (cfg t) v) : Finset ℕ).card ∨
    M ≤ (by classical
      exact (Finset.range T).filter (fun t ↦ IsGoldenType2 G (cfg t) v) : Finset ℕ).card := by
  classical
  have hcnt := many_golden_rounds_count G hn T B hB cfg v hinit hlive hstep
  omega

/-- If a post-removal configuration `c_post` is golden (`IsStrongGoldenType1 ∨ IsGoldenType2`)
for `v` and transitions via a valid `EEDSpec` update to `c_next`, then `c_next` satisfies
`IsNextRoundGolden G c_next v`. -/
theorem isNextRoundGolden_of_postGolden {V : Type*} [Fintype V] (G : SimpleGraph V)
    {c_post c_next : V → RMISNodeState} {v : V}
    (hlive_eq : ∀ u, (c_next u).live = (c_post u).live)
    (hestep : ∀ u, (c_post u).live = true →
      ((c_next u).level = (c_post u).level + 1 ∨ (c_next u).level = (c_post u).level - 1) ∧
      (1 ≤ rmisEffDeg G c_post u → (c_next u).level = (c_post u).level + 1) ∧
      (rmisEffDeg G c_post u ≤ 1 / 100 → (c_next u).level = (c_post u).level - 1))
    (hg : IsStrongGoldenType1 G c_post v ∨ IsGoldenType2 G c_post v) :
    IsNextRoundGolden G c_next v := by
  classical
  have hpost : RMISPostStep G c_post c_next :=
    ⟨fun u h ↦ (hlive_eq u).symm.trans h, hestep⟩
  have hdes_ge : ∀ u, (c_post u).live = true →
      (1 / 2 : ℝ) * rmisDesire (c_post u) ≤ rmisDesire (c_next u) := by
    intro u hu
    have hu' : (c_next u).live = true := (hlive_eq u).trans hu
    unfold rmisDesire
    simp only [hu, hu', ↓reduceIte]
    rcases (hestep u hu).1 with hup | hdn
    · rw [hup, pow_succ]; ring_nf; rfl
    · rw [hdn]
      have hle : (c_post u).level - 1 + 1 ≤ (c_post u).level + 1 + 1 := by omega
      have hpow : (1 / 2 : ℝ) ^ ((c_post u).level + 1 + 1) ≤
          (1 / 2 : ℝ) ^ ((c_post u).level - 1 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      rw [pow_succ'] at hpow
      linarith
  rcases hg with ⟨hlv, hdv, hlev0⟩ | ⟨hlv, hdv, hLsum⟩
  · left
    refine ⟨(hlive_eq v).trans hlv, ?_, ?_⟩
    · have h2 := rmisEffDeg_step_le_double G hpost v
      linarith
    · have hdn := (hestep v hlv).2.2 hdv
      omega
  · right
    refine ⟨(hlive_eq v).trans hlv,
      (G.neighborFinset v).filter (fun u ↦ (c_post u).live = true ∧ IsLowDegree G c_post u),
      Finset.filter_subset _ _, ?_, ?_⟩
    · intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨hlu, hlow⟩
      refine ⟨(hlive_eq u).trans hlu, ?_⟩
      have h2 := rmisEffDeg_step_le_double G hpost u
      unfold IsLowDegree at hlow
      linarith
    · have hsum : (1 / 2 : ℝ) * ∑ u ∈
          (G.neighborFinset v).filter (fun u ↦ (c_post u).live = true ∧ IsLowDegree G c_post u),
          rmisDesire (c_post u) ≤
          ∑ u ∈ (G.neighborFinset v).filter
            (fun u ↦ (c_post u).live = true ∧ IsLowDegree G c_post u),
          rmisDesire (c_next u) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun u hu ↦ hdes_ge u (Finset.mem_filter.mp hu).2.1
      linarith

end ManyGolden

section GoldenGood

/-- Exact cylinder-event probability under independent Bernoulli coins: for `u ∉ S`,
`ℙ(m u = true ∧ ∀ x ∈ S, m x = false) = p u * ∏ x ∈ S, (1 - p x)`. -/
private theorem prob_pi_bernoulli_true_false {V : Type*} [Fintype V]
    (p : V → ℝ) (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    (u : V) (S : Finset V) (hu : u ∉ S) :
    ((Cslib.Probability.PMF.pi fun v ↦ bernoulliReal (p v)).toOuterMeasure
      {m | m u = true ∧ ∀ x ∈ S, m x = false}).toReal =
      p u * ∏ x ∈ S, (1 - p x) := by
  classical
  let P := Cslib.Probability.PMF.pi fun v ↦ bernoulliReal (p v)
  change (P.toOuterMeasure {m | m u = true ∧ ∀ x ∈ S, m x = false}).toReal = _
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  let f : V → Bool → ℝ := fun v b ↦
    if v = u then (if b = true then (bernoulliReal (p v) b).toReal else 0)
    else if v ∈ S then (if b = false then (bernoulliReal (p v) b).toReal else 0)
    else (bernoulliReal (p v) b).toReal
  have hsum_eq :
      (∑ m : V → Bool,
        @ite ℝ (m ∈ {m | m u = true ∧ ∀ x ∈ S, m x = false}) (Classical.propDecidable _)
          (P m).toReal 0) =
      ∑ m : V → Bool, ∏ v : V, f v (m v) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m u = true ∧ ∀ x ∈ S, m x = false
    · have hmem : m ∈ {m : V → Bool | m u = true ∧ ∀ x ∈ S, m x = false} := hm
      rw [ite_eq_left hmem]
      simp only [P, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      dsimp [f]
      by_cases hvu : v = u
      · subst hvu; simp [hm.1]
      · by_cases hvS : v ∈ S
        · simp [hvu, hvS, hm.2 v hvS]
        · simp [hvu, hvS]
    · have hnmem : m ∉ {m : V → Bool | m u = true ∧ ∀ x ∈ S, m x = false} := hm
      rw [ite_eq_right fun h ↦ (hnmem h).elim]
      symm
      rw [Finset.prod_eq_zero_iff]
      by_cases hmu : m u = true
      · have hnotS : ¬ ∀ x ∈ S, m x = false := fun h ↦ hm ⟨hmu, h⟩
        push Not at hnotS
        rcases hnotS with ⟨x, hxS, hmx⟩
        refine ⟨x, Finset.mem_univ x, ?_⟩
        have hxu : x ≠ u := fun h ↦ hu (h ▸ hxS)
        simp [f, hxu, hxS, hmx]
      · refine ⟨u, Finset.mem_univ u, ?_⟩
        simp [f, hmu]
  trans (∑ m : V → Bool, ∏ v : V, f v (m v))
  · exact hsum_eq
  rw [← Fintype.prod_sum f]
  have hfac : ∀ v : V, ∑ b : Bool, f v b =
      if v = u then p u else if v ∈ S then 1 - p v else 1 := by
    intro v
    rw [Fintype.sum_bool]
    dsimp [f]
    by_cases hvu : v = u
    · subst hvu
      simp [bernoulliReal_true_toReal (hp0 v) (hp1 v)]
    · by_cases hvS : v ∈ S
      · simp [hvu, hvS, bernoulliReal_false_toReal (hp0 v) (hp1 v)]
      · simp [hvu, hvS, bernoulliReal_true_toReal (hp0 v) (hp1 v),
          bernoulliReal_false_toReal (hp0 v) (hp1 v)]
  simp_rw [hfac]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
  simp only [↓reduceIte]
  congr 1
  have hS_sub : S ⊆ Finset.univ.erase u := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hu (h ▸ hx), Finset.mem_univ x⟩
  rw [← Finset.prod_subset hS_sub]
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxu : x ≠ u := fun h ↦ hu (h ▸ hx)
    simp [hxu, hx]
  · intro x hx hxS
    have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
    simp [hxu, hxS]

/-- Helper: for `[0, 1]`-valued weights, `∏ w ∈ S, f w * ∏ w ∈ T, f w ≤ ∏ w ∈ S ∪ T, f w`. -/
private theorem prod_mul_prod_le_prod_union {V : Type*} [DecidableEq V]
    (S T : Finset V) (f : V → ℝ) (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1) :
    (∏ w ∈ S, f w) * (∏ w ∈ T, f w) ≤ ∏ w ∈ S ∪ T, f w := by
  rw [← Finset.prod_union_inter]
  have h1 : ∏ w ∈ S ∩ T, f w ≤ 1 := by
    induction (S ∩ T) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hnn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x _ ↦ hf0 x
      nlinarith [hf0 a, hf1 a]
  have h2 : 0 ≤ ∏ w ∈ S ∪ T, f w := Finset.prod_nonneg fun w _ ↦ hf0 w
  nlinarith

/-- Marking event that some node `u ∈ L` is marked while none of its neighbors are marked. -/
def ExistsIsolatedMarked {V : Type*} (G : SimpleGraph V) (L : Finset V) (m : V → Bool) : Prop :=
  ∃ u ∈ L, m u = true ∧ ∀ w, G.Adj u w → m w = false

/-- General Ghaffari Type-2 marking lower bound: for independent Bernoulli(`p_v`) marks with
`0 ≤ p_v ≤ 1/2` and any subset `L : Finset V` of vertices each having `∑_{w ∈ N(u)} p_w ≤ B`,
`ℙ(∃ u ∈ L, u marked and no neighbor of u marked) ≥ (1 - exp(-∑_{u ∈ L} p_u)) * 4^(-B)`. -/
theorem prob_existsIsolatedMarked_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : V → ℝ) (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1 / 2)
    (L : Finset V) (B : ℝ)
    (hB : ∀ u ∈ L, ∑ w ∈ (by classical exact G.neighborFinset u : Finset V), p w ≤ B) :
    (1 - Real.exp (-(∑ u ∈ L, p u))) * (4 : ℝ) ^ (-B) ≤
      ((Cslib.Probability.PMF.pi fun v ↦ bernoulliReal (p v)).toOuterMeasure
        {m | ExistsIsolatedMarked G L m}).toReal := by
  classical
  let P := Cslib.Probability.PMF.pi fun v ↦ bernoulliReal (p v)
  have hp1' : ∀ v, p v ≤ 1 := fun v ↦ by linarith [hp1 v]
  have hlist : ∀ (l : List V), l.Nodup → (∀ u ∈ l, ∑ w ∈ G.neighborFinset u, p w ≤ B) →
      ∀ (S : Finset V), (∀ u ∈ l, u ∉ S) →
        (∏ x ∈ S, (1 - p x)) * (1 - (l.map fun u ↦ 1 - p u).prod) * (4 : ℝ) ^ (-B) ≤
          (P.toOuterMeasure {m | (∀ x ∈ S, m x = false) ∧
            ∃ u ∈ l, m u = true ∧ ∀ w, G.Adj u w → m w = false}).toReal := by
    intro l
    induction l with
    | nil =>
      intro _ _ S _
      simp only [List.map_nil, List.prod_nil, sub_self, mul_zero, zero_mul]
      exact ENNReal.toReal_nonneg
    | cons u l' ih =>
      intro hnd hBl S hdisj
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hu_l', hnd'⟩
      have huS : u ∉ S := hdisj u (List.mem_cons_self ..)
      let D₁ : Set (V → Bool) :=
        {m | m u = true ∧ ∀ x ∈ S ∪ G.neighborFinset u, m x = false}
      let D₂ : Set (V → Bool) :=
        {m | (∀ x ∈ insert u S, m x = false) ∧
          ∃ y ∈ l', m y = true ∧ ∀ w, G.Adj y w → m w = false}
      let E : Set (V → Bool) :=
        {m | (∀ x ∈ S, m x = false) ∧
          ∃ y ∈ u :: l', m y = true ∧ ∀ w, G.Adj y w → m w = false}
      have hdisjD : Disjoint D₁ D₂ := by
        rw [Set.disjoint_left]
        intro m hm1 hm2
        have h1 : m u = true := hm1.1
        have h2 : m u = false := hm2.1 u (Finset.mem_insert_self u S)
        rw [h1] at h2; cases h2
      have hsub : D₁ ∪ D₂ ⊆ E := by
        rintro m (hm1 | hm2)
        · refine ⟨fun x hx ↦ hm1.2 x (Finset.mem_union_left _ hx), u, List.mem_cons_self ..,
            hm1.1, fun w hvw ↦ hm1.2 w (Finset.mem_union_right _
              ((G.mem_neighborFinset u w).mpr hvw))⟩
        · refine ⟨fun x hx ↦ hm2.1 x (Finset.mem_insert_of_mem hx), ?_⟩
          rcases hm2.2 with ⟨y, hy, hmy, hny⟩
          exact ⟨y, List.mem_cons_of_mem u hy, hmy, hny⟩
      have hmono : (P.toOuterMeasure D₁).toReal + (P.toOuterMeasure D₂).toReal ≤
          (P.toOuterMeasure E).toReal := by
        rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
          ← Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint P hdisjD]
        exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono P.toOuterMeasure hsub)
      have hu_not_union : u ∉ S ∪ G.neighborFinset u := by
        simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, not_or]
        exact ⟨huS, G.loopless.irrefl u⟩
      have hD1 : (∏ x ∈ S, (1 - p x)) * p u * (4 : ℝ) ^ (-B) ≤ (P.toOuterMeasure D₁).toReal := by
        rw [prob_pi_bernoulli_true_false p hp0 hp1' u (S ∪ G.neighborFinset u) hu_not_union]
        have hprod := prod_mul_prod_le_prod_union S (G.neighborFinset u) (fun x ↦ 1 - p x)
          (fun x ↦ by linarith [hp1 x]) (fun x ↦ by linarith [hp0 x])
        have h4 : (4 : ℝ) ^ (-B) ≤ ∏ w ∈ G.neighborFinset u, (1 - p w) := by
          have h1 := four_rpow_neg_sum_le_prod_one_sub (G.neighborFinset u) p
            (fun w _ ↦ hp0 w) (fun w _ ↦ hp1 w)
          have h2 : (4 : ℝ) ^ (-B) ≤ (4 : ℝ) ^ (-(∑ w ∈ G.neighborFinset u, p w)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (neg_le_neg (hBl u (List.mem_cons_self ..)))
          exact h2.trans h1
        have hS_nn : 0 ≤ ∏ x ∈ S, (1 - p x) :=
          Finset.prod_nonneg fun x _ ↦ by linarith [hp1 x]
        calc (∏ x ∈ S, (1 - p x)) * p u * (4 : ℝ) ^ (-B)
            = p u * ((∏ x ∈ S, (1 - p x)) * (4 : ℝ) ^ (-B)) := by ring
          _ ≤ p u * ((∏ x ∈ S, (1 - p x)) * ∏ w ∈ G.neighborFinset u, (1 - p w)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hS_nn) (hp0 u)
          _ ≤ p u * ∏ w ∈ S ∪ G.neighborFinset u, (1 - p w) :=
              mul_le_mul_of_nonneg_left hprod (hp0 u)
      have hD2 : (∏ x ∈ S, (1 - p x)) * (1 - p u) * (1 - (l'.map fun y ↦ 1 - p y).prod) *
            (4 : ℝ) ^ (-B) ≤ (P.toOuterMeasure D₂).toReal := by
        have h := ih hnd' (fun y hy ↦ hBl y (List.mem_cons_of_mem u hy)) (insert u S)
          (fun y hy hyins ↦ by
            rcases Finset.mem_insert.mp hyins with rfl | hyS
            · exact hu_l' hy
            · exact hdisj y (List.mem_cons_of_mem u hy) hyS)
        rw [Finset.prod_insert huS] at h
        have hEq : (∏ x ∈ S, (1 - p x)) * (1 - p u) * (1 - (l'.map fun y ↦ 1 - p y).prod) *
              (4 : ℝ) ^ (-B) =
            (1 - p u) * (∏ x ∈ S, (1 - p x)) * (1 - (l'.map fun y ↦ 1 - p y).prod) *
              (4 : ℝ) ^ (-B) := by ring
        rw [hEq]
        exact h
      have halg : (∏ x ∈ S, (1 - p x)) * (1 - ((u :: l').map fun y ↦ 1 - p y).prod) *
            (4 : ℝ) ^ (-B) =
          (∏ x ∈ S, (1 - p x)) * p u * (4 : ℝ) ^ (-B) +
          (∏ x ∈ S, (1 - p x)) * (1 - p u) * (1 - (l'.map fun y ↦ 1 - p y).prod) *
            (4 : ℝ) ^ (-B) := by
        simp only [List.map_cons, List.prod_cons]
        ring
      linarith
  have hbase := hlist L.toList (Finset.nodup_toList L)
    (fun u hu ↦ by
      have huL : u ∈ L := Finset.mem_toList.mp hu
      convert hB u huL)
    ∅ (fun _ _ h ↦ Finset.notMem_empty _ h)
  simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    true_and] at hbase
  have hprod_eq : (L.toList.map fun u ↦ 1 - p u).prod = ∏ u ∈ L, (1 - p u) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hexp : ∏ u ∈ L, (1 - p u) ≤ Real.exp (-(∑ u ∈ L, p u)) :=
    prod_one_sub_le_exp_neg_sum L p (fun u _ ↦ hp1' u)
  have hev_eq : {m : V → Bool | ∃ u ∈ L.toList, m u = true ∧ ∀ w, G.Adj u w → m w = false} =
      {m : V → Bool | ExistsIsolatedMarked G L m} := by
    ext m
    simp [ExistsIsolatedMarked, Finset.mem_toList]
  rw [hprod_eq, hev_eq] at hbase
  have h1 : (1 - Real.exp (-(∑ u ∈ L, p u))) * (4 : ℝ) ^ (-B) ≤
      (1 - ∏ u ∈ L, (1 - p u)) * (4 : ℝ) ^ (-B) := by
    have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ (-B) := by positivity
    nlinarith
  exact h1.trans hbase

/-- Marking event that guarantees `v` leaves the graph (either `v` itself is marked with no
marked neighbor, or some neighbor `u` of `v` is marked with no marked neighbor). -/
def MarkRemoves {V : Type*} (G : SimpleGraph V) (v : V) (m : V → Bool) : Prop :=
  (m v = true ∧ ∀ u, G.Adj v u → m u = false) ∨
  ∃ u, G.Adj v u ∧ m u = true ∧ ∀ w, G.Adj u w → m w = false

theorem markRemoves_elim {V : Type*} {G : SimpleGraph V} {v : V} {m : V → Bool}
    (h : MarkRemoves G v m) :
    (m v = true ∧ ∀ u, G.Adj v u → m u = false) ∨
    ∃ u, G.Adj v u ∧ m u = true ∧ ∀ w, G.Adj u w → m w = false := h

/-- **Lemma `lem:goldengood` (Part 1, `main.tex:625-640`)**: in any marking-time golden round
(`IsGoldenRound G cfg v`), the marking step satisfies `MarkRemoves G v` (hence removes `v`
whenever `Decay` succeeds) with probability at least `1 / 8004`. -/
theorem golden_round_removal_prob_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) (cfg : V → RMISNodeState) (v : V)
    (hg : IsGoldenRound G cfg v) :
    (1 / 8004 : ℝ) ≤
      ((Cslib.Probability.PMF.pi fun u ↦
        if (cfg u).live then bernoulliReal (rmisDesire (cfg u)) else PMF.pure false).toOuterMeasure
        {m | MarkRemoves G v m}).toReal := by
  classical
  let p : V → ℝ := fun u ↦ rmisDesire (cfg u)
  have hpmf : (Cslib.Probability.PMF.pi fun u ↦
      if (cfg u).live then bernoulliReal (rmisDesire (cfg u)) else PMF.pure false) =
      Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u) := by
    congr 1; funext u
    by_cases hl : (cfg u).live = true
    · simp [p, hl]
    · have hp0 : p u = 0 := by simp [p, rmisDesire, hl]
      simp only [hl, Bool.false_eq_true, ↓reduceIte, hp0]
      ext b; cases b
      · simp [bernoulliReal_false le_rfl zero_le_one]
      · simp [bernoulliReal_true le_rfl zero_le_one]
  rw [hpmf]
  have hp0 : ∀ u, 0 ≤ p u := fun u ↦ rmisDesire_nonneg (cfg u)
  have hp1 : ∀ u, p u ≤ 1 / 2 := fun u ↦ rmisDesire_le_half (cfg u)
  have hp1' : ∀ u, p u ≤ 1 := fun u ↦ by linarith [hp1 u]
  rcases hg with ⟨hlv, hdv, hlev0⟩ | ⟨_, hdv, hLsum⟩
  · have hsub : {m : V → Bool | m v = true ∧ ∀ u ∈ G.neighborFinset v, m u = false} ⊆
        {m : V → Bool | MarkRemoves G v m} := by
      intro m hm
      exact Or.inl ⟨hm.1, fun u hvu ↦ hm.2 u ((G.mem_neighborFinset v u).mpr hvu)⟩
    have hmono :
        ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
          {m | m v = true ∧ ∀ u ∈ G.neighborFinset v, m u = false}).toReal ≤
        ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
          {m | MarkRemoves G v m}).toReal :=
      ENNReal.toReal_mono
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub)
    have hcyl := prob_pi_bernoulli_true_false p hp0 hp1' v (G.neighborFinset v)
      (by simp [SimpleGraph.mem_neighborFinset])
    have hpv : p v = 1 / 2 := by simp [p, rmisDesire, hlv, hlev0]
    have h4 : (1 / 4 : ℝ) ≤ ∏ u ∈ G.neighborFinset v, (1 - p u) := by
      have h1 := four_rpow_neg_sum_le_prod_one_sub (G.neighborFinset v) p
        (fun u _ ↦ hp0 u) (fun u _ ↦ hp1 u)
      have hsum : ∑ u ∈ G.neighborFinset v, p u = rmisEffDeg G cfg v :=
        (rmisEffDeg_eq_sum G cfg v).symm
      rw [hsum] at h1
      have h2 : (4 : ℝ) ^ (-(1 : ℝ)) ≤ (4 : ℝ) ^ (-(rmisEffDeg G cfg v)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by norm_num
      exact h3 ▸ h2.trans h1
    rw [hpv] at hcyl
    linarith
  · let L := (G.neighborFinset v).filter (fun u ↦ (cfg u).live = true ∧ IsLowDegree G cfg u)
    have hsub : {m : V → Bool | ExistsIsolatedMarked G L m} ⊆
        {m : V → Bool | MarkRemoves G v m} := by
      rintro m ⟨u, hu, hmu, hnu⟩
      exact Or.inr ⟨u, (G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu).1, hmu, hnu⟩
    have hmono :
        ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
          {m | ExistsIsolatedMarked G L m}).toReal ≤
        ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
          {m | MarkRemoves G v m}).toReal :=
      ENNReal.toReal_mono
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub)
    have hge := prob_existsIsolatedMarked_ge G p hp0 hp1 L 1 (fun u hu ↦ by
      have hlow : rmisEffDeg G cfg u < 1 := (Finset.mem_filter.mp hu).2.2
      have hsum : ∑ w ∈ G.neighborFinset u, p w = rmisEffDeg G cfg u :=
        (rmisEffDeg_eq_sum G cfg u).symm
      linarith)
    have hsum_ge : (1 / 2000 : ℝ) ≤ ∑ u ∈ L, p u := by linarith
    have hexp_le : Real.exp (-(∑ u ∈ L, p u)) ≤ 2000 / 2001 := by
      have h1 : Real.exp (-(∑ u ∈ L, p u)) ≤ Real.exp (-(1 / 2000 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : 1 + (1 / 2000 : ℝ) ≤ Real.exp (1 / 2000 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 2000 : ℝ)]
      have h3 : Real.exp (-(1 / 2000 : ℝ)) = (Real.exp (1 / 2000 : ℝ))⁻¹ := Real.exp_neg _
      have h4 : (Real.exp (1 / 2000 : ℝ))⁻¹ ≤ (1 + 1 / 2000 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h2
      have h5 : (1 + 1 / 2000 : ℝ)⁻¹ = 2000 / 2001 := by norm_num
      linarith
    have h4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by norm_num
    rw [h4] at hge
    linarith

/-- Marking-round removal bound for `IsNextRoundGolden G cfg v`: probability at least `1 / 64016`
(using `B = 2` for relaxed Type-2 rounds following a post-removal Type-2 golden round). -/
theorem nextRoundGolden_removal_prob_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) (cfg : V → RMISNodeState) (v : V)
    (hg : IsNextRoundGolden G cfg v) :
    (1 / 64016 : ℝ) ≤
      ((Cslib.Probability.PMF.pi fun u ↦
        if (cfg u).live then bernoulliReal (rmisDesire (cfg u)) else PMF.pure false).toOuterMeasure
        {m | MarkRemoves G v m}).toReal := by
  classical
  rcases hg with hg1 | ⟨_, L, hLsub, hLdeg, hLsum⟩
  · have h := golden_round_removal_prob_ge G cfg v (Or.inl hg1)
    linarith
  · let p : V → ℝ := fun u ↦ rmisDesire (cfg u)
    have hpmf : (Cslib.Probability.PMF.pi fun u ↦
        if (cfg u).live then bernoulliReal (rmisDesire (cfg u)) else PMF.pure false) =
        Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u) := by
      congr 1; funext u
      by_cases hl : (cfg u).live = true
      · simp [p, hl]
      · have hp0 : p u = 0 := by simp [p, rmisDesire, hl]
        simp only [hl, Bool.false_eq_true, ↓reduceIte, hp0]
        ext b; cases b
        · simp [bernoulliReal_false le_rfl zero_le_one]
        · simp [bernoulliReal_true le_rfl zero_le_one]
    rw [hpmf]
    have hp0 : ∀ u, 0 ≤ p u := fun u ↦ rmisDesire_nonneg (cfg u)
    have hp1 : ∀ u, p u ≤ 1 / 2 := fun u ↦ rmisDesire_le_half (cfg u)
    have hsub : {m : V → Bool | ExistsIsolatedMarked G L m} ⊆
        {m : V → Bool | MarkRemoves G v m} := by
      rintro m ⟨u, hu, hmu, hnu⟩
      exact Or.inr ⟨u, (G.mem_neighborFinset v u).mp (hLsub hu), hmu, hnu⟩
    have hmono :
        ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
          {m | ExistsIsolatedMarked G L m}).toReal ≤
        ((Cslib.Probability.PMF.pi fun u ↦ bernoulliReal (p u)).toOuterMeasure
          {m | MarkRemoves G v m}).toReal :=
      ENNReal.toReal_mono
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub)
    have hge := prob_existsIsolatedMarked_ge G p hp0 hp1 L 2 (fun u hu ↦ by
      have hlow : rmisEffDeg G cfg u < 2 := (hLdeg u hu).2
      have hsum : ∑ w ∈ G.neighborFinset u, p w = rmisEffDeg G cfg u :=
        (rmisEffDeg_eq_sum G cfg u).symm
      linarith)
    have hexp_le : Real.exp (-(∑ u ∈ L, p u)) ≤ 4000 / 4001 := by
      have h1 : Real.exp (-(∑ u ∈ L, p u)) ≤ Real.exp (-(1 / 4000 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : 1 + (1 / 4000 : ℝ) ≤ Real.exp (1 / 4000 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 4000 : ℝ)]
      have h3 : Real.exp (-(1 / 4000 : ℝ)) = (Real.exp (1 / 4000 : ℝ))⁻¹ := Real.exp_neg _
      have h4 : (Real.exp (1 / 4000 : ℝ))⁻¹ ≤ (1 + 1 / 4000 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h2
      have h5 : (1 + 1 / 4000 : ℝ)⁻¹ = 4000 / 4001 := by norm_num
      linarith
    have h4 : (4 : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by norm_num
    rw [h4] at hge
    linarith

end GoldenGood

end Papers.arxiv_2303_16832
