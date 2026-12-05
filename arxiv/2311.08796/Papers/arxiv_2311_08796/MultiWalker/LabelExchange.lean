module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2311_08796.MultiWalker.Events
public import Papers.arxiv_2311_08796.MultiWalker.LawInvariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure

/-!
# Interacting Edge-Reinforced Random Walks on $\mathbb{Z}$: Label Exchange Lemma

Formalization of the label-exchange argument for two walkers in a $K$-walker interacting ERRW on
$\mathbb{Z}$ (Gantert--Michel--Reis, `arXiv:2311.08796v1`, Lemma `\label{lem:labelExchange}`).
Whenever two walkers meet infinitely often, randomizing whether their labels are swapped on each
inter-meeting excursion preserves the path-space law (`IsMultiWalkerERRW.map_eq_canonical`),
forcing both walkers to share finite/infinite range, infinitely-often visited sites, and
recurrence almost surely. All results are proved under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2311_08796

private theorem measurable_finset_sum_with {ι β : Type*} (m : MeasurableSpace β)
    (s : Finset ι) {f : ι → β → ℕ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact @measurable_const ℕ β _ m 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem fun_swap_eq_of_eq {α : Type*} {K : ℕ} {f : Fin K → α} {i₁ i₂ : Fin K}
    (h : f i₁ = f i₂) (j : Fin K) : f (Equiv.swap i₁ i₂ j) = f j := by
  by_cases h1 : j = i₁
  · subst h1; simp [h]
  · by_cases h2 : j = i₂
    · subst h2; simp [h]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem multiHistory_congr {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X Y : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n))
    (hY : ∀ i n, Measurable (Y i n)) (hXY : ∀ i n ω, X i n ω = Y i n ω) :
    multiHistory X hX = multiHistory Y hY := by
  have heq : X = Y := funext fun i ↦ funext fun n ↦ funext fun ω ↦ hXY i n ω
  subst heq; rfl

/-! ### Meeting Count and Label-Switched Coupling -/

/-- Number of meeting times strictly before `n` at which walkers `i₁` and `i₂` occupy the same
integer position. -/
def meetCount {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i₁ i₂ : Fin K)
    (n : ℕ) (ω : Ω) : ℕ :=
  #{r ∈ Finset.range n | X i₁ r ω = X i₂ r ω}
/-- Unfolding identity for `meetCount`. -/
theorem meetCount_def {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i₁ i₂ : Fin K)
    (n : ℕ) (ω : Ω) :
    meetCount X i₁ i₂ n ω = #{r ∈ Finset.range n | X i₁ r ω = X i₂ r ω} := by rfl
/-- At time `0`, two walkers have met zero times strictly before time `0`. -/
@[simp] theorem meetCount_zero {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i₁ i₂ : Fin K)
    (ω : Ω) : meetCount X i₁ i₂ 0 ω = 0 := by simp [meetCount_def]
/-- One-step recursion for `meetCount`. -/
theorem meetCount_succ {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i₁ i₂ : Fin K)
    (n : ℕ) (ω : Ω) : meetCount X i₁ i₂ (n + 1) ω =
      meetCount X i₁ i₂ n ω + if X i₁ n ω = X i₂ n ω then 1 else 0 := by
  simp only [meetCount_def, Finset.card_filter, Finset.sum_range_succ]
/-- Monotonicity of `meetCount` in the time index. -/
theorem meetCount_mono {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (i₁ i₂ : Fin K)
    (ω : Ω) : Monotone (fun n ↦ meetCount X i₁ i₂ n ω) :=
  monotone_nat_of_le_succ fun n ↦ by rw [meetCount_succ]; exact Nat.le_add_right _ _

/-- Measurability of `meetCount X i₁ i₂ (n + 1)` with respect to `multiHistory X hX n`. -/
theorem measurable_meetCount_history {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i₁ i₂ : Fin K) (n : ℕ) :
    Measurable[multiHistory X hX n] (meetCount X i₁ i₂ (n + 1)) := by
  rw [show meetCount X i₁ i₂ (n + 1) = fun ω ↦ ∑ r ∈ Finset.range (n + 1),
      if X i₁ r ω = X i₂ r ω then 1 else 0 from funext fun _ ↦ by
        rw [meetCount_def, Finset.card_filter]]
  refine measurable_finset_sum_with _ (Finset.range (n + 1)) fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact Measurable.ite (((measurable_coord_multiHistory hX i₁ hrn).prodMk
      (measurable_coord_multiHistory hX i₂ hrn))
      (MeasurableSet.of_discrete : MeasurableSet {p : ℤ × ℤ | p.1 = p.2}))
    measurable_const measurable_const

/-- Ambient measurability of `meetCount X i₁ i₂ n`. -/
theorem measurable_meetCount {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i₁ i₂ : Fin K) :
    ∀ n : ℕ, Measurable (meetCount X i₁ i₂ n)
  | 0 => by rw [funext (meetCount_zero X i₁ i₂)]; exact measurable_const
  | m + 1 => (measurable_meetCount_history hX i₁ i₂ m).mono ((multiHistory X hX).le m) le_rfl

/-- Coin indicator applied at meeting count `m`: `false` before the first meeting (`m = 0`), and
`b (m - 1)` on the `m`-th inter-meeting excursion for `m ≥ 1`. -/
def coinAt (b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => b m
/-- At meeting count `0`, `coinAt` equals `false`. -/
@[simp] theorem coinAt_zero (b : ℕ → Bool) : coinAt b 0 = false := by rfl
/-- At positive meeting count `m + 1`, `coinAt` equals `b m`. -/
@[simp] theorem coinAt_succ (b : ℕ → Bool) (m : ℕ) : coinAt b (m + 1) = b m := by rfl

/-- Label permutation applied at time `n` under coin sequence `b`. -/
def switchPerm {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool) (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (ω : Ω) : Equiv.Perm (Fin K) :=
  if coinAt b (meetCount X i₁ i₂ n ω) then Equiv.swap i₁ i₂ else 1
/-- Unfolding identity for `switchPerm`. -/
theorem switchPerm_def {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : switchPerm i₁ i₂ b X n ω =
      if coinAt b (meetCount X i₁ i₂ n ω) then Equiv.swap i₁ i₂ else 1 := by rfl
/-- At time `0`, `switchPerm` is the identity permutation. -/
@[simp] theorem switchPerm_zero {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (ω : Ω) : switchPerm i₁ i₂ b X 0 ω = 1 := by simp [switchPerm_def]
/-- Every `switchPerm` is an involution on `Fin K`. -/
theorem switchPerm_involutive {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) (j : Fin K) :
    switchPerm i₁ i₂ b X n ω (switchPerm i₁ i₂ b X n ω j) = j := by
  rw [switchPerm_def]; split_ifs <;> simp

/-- Coupled walker process exchanging the labels of `i₁` and `i₂` on excursions where the
corresponding `coinAt` bit is `true`. -/
def switchedWalk {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (j : Fin K) (n : ℕ) (ω : Ω) : ℤ :=
  X (switchPerm i₁ i₂ b X n ω j) n ω
/-- Unfolding identity for `switchedWalk`. -/
theorem switchedWalk_def {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (j : Fin K) (n : ℕ) (ω : Ω) :
    switchedWalk i₁ i₂ b X j n ω = X (switchPerm i₁ i₂ b X n ω j) n ω := by rfl
/-- At time `0`, `switchedWalk` agrees with `X`. -/
@[simp] theorem switchedWalk_zero {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (j : Fin K) (ω : Ω) :
    switchedWalk i₁ i₂ b X j 0 ω = X j 0 ω := by simp [switchedWalk_def]

/-- Across a single step from `n` to `n + 1`, `switchedWalk` reads both time `n` and time `n + 1`
through the common permutation `switchPerm i₁ i₂ b X (n + 1) ω`. -/
theorem switchedWalk_at_step {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (j : Fin K) (n : ℕ) (ω : Ω) :
    switchedWalk i₁ i₂ b X j n ω = X (switchPerm i₁ i₂ b X (n + 1) ω j) n ω ∧
      switchedWalk i₁ i₂ b X j (n + 1) ω = X (switchPerm i₁ i₂ b X (n + 1) ω j) (n + 1) ω := by
  refine ⟨?_, rfl⟩
  by_cases heq : X i₁ n ω = X i₂ n ω
  · have hswap := fun_swap_eq_of_eq (f := fun r ↦ X r n ω) heq j
    simp only [switchedWalk_def, switchPerm_def]; split_ifs <;> simp [hswap]
  · simp only [switchedWalk_def, switchPerm_def, meetCount_succ,
      ite_eq_right_iff.mpr fun h ↦ absurd h heq, add_zero]

/-- Walkers `i₁` and `i₂` meet in `switchedWalk` at time `r` iff they meet in `X` at time `r`. -/
theorem switchedWalk_meet_iff {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (r : ℕ) (ω : Ω) :
    (switchedWalk i₁ i₂ b X i₁ r ω = switchedWalk i₁ i₂ b X i₂ r ω) ↔ (X i₁ r ω = X i₂ r ω) := by
  simp only [switchedWalk_def, switchPerm_def]; split_ifs <;> simp [eq_comm]

/-- `switchedWalk` preserves `meetCount` for `(i₁, i₂)`. -/
@[simp] theorem meetCount_switchedWalk {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    meetCount (switchedWalk i₁ i₂ b X) i₁ i₂ n ω = meetCount X i₁ i₂ n ω := by
  simp only [meetCount_def, Finset.card_filter, switchedWalk_meet_iff]

/-- `switchedWalk` preserves the meeting-infinitely-often event for `(i₁, i₂)`. -/
@[simp] theorem meetInfinitelyOften_switchedWalk {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K)
    (b : ℕ → Bool) (X : Fin K → ℕ → Ω → ℤ) :
    MeetInfinitelyOften (switchedWalk i₁ i₂ b X) i₁ i₂ = MeetInfinitelyOften X i₁ i₂ := by
  ext ω; simp [mem_meetInfinitelyOften_iff, switchedWalk_meet_iff]

/-- Applying `switchedWalk i₁ i₂ b` twice recovers `X`. -/
theorem switchedWalk_switchedWalk {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K) (b : ℕ → Bool)
    (X : Fin K → ℕ → Ω → ℤ) (j : Fin K) (n : ℕ) (ω : Ω) :
    switchedWalk i₁ i₂ b (switchedWalk i₁ i₂ b X) j n ω = X j n ω := by
  have hperm : switchPerm i₁ i₂ b (switchedWalk i₁ i₂ b X) n ω = switchPerm i₁ i₂ b X n ω := by
    simp [switchPerm_def]
  rw [switchedWalk_def, hperm, switchedWalk_def, switchPerm_involutive]

/-- `switchedWalk` preserves total edge-crossing counts at every time and edge. -/
@[simp] theorem multiCrossingCount_switchedWalk {K : ℕ} {Ω : Type*} (i₁ i₂ : Fin K)
    (b : ℕ → Bool) (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (z : ℤ) (ω : Ω) :
    multiCrossingCount (switchedWalk i₁ i₂ b X) n z ω = multiCrossingCount X n z ω := by
  simp only [multiCrossingCount_def]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let σ := switchPerm i₁ i₂ b X (m + 1) ω
  have hstep := fun j ↦ switchedWalk_at_step i₁ i₂ b X j m ω
  simp_rw [fun j ↦ (hstep j).1, fun j ↦ (hstep j).2]
  exact Equiv.sum_comp σ fun j ↦ if edgeTraversed (X j m ω) (X j (m + 1) ω) z then 1 else 0

/-- `switchedWalk` preserves shared edge weights at every time and edge. -/
@[simp] theorem multiEdgeWeight_switchedWalk {K : ℕ} {Ω : Type*} (W : ℤ → ℕ → ℝ)
    (i₁ i₂ : Fin K) (b : ℕ → Bool) (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (z : ℤ) (ω : Ω) :
    multiEdgeWeight W (switchedWalk i₁ i₂ b X) n z ω = multiEdgeWeight W X n z ω := by
  simp [multiEdgeWeight_def]

/-- Measurability of `switchedWalk i₁ i₂ b X j m` with respect to `multiHistory X hX n` for
`m ≤ n`. -/
theorem measurable_switchedWalk_history {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i₁ i₂ : Fin K)
    (b : ℕ → Bool) (j : Fin K) {m n : ℕ} (hmn : m ≤ n) :
    Measurable[multiHistory X hX n] (switchedWalk i₁ i₂ b X j m) := by
  cases m with
  | zero =>
    rw [funext (switchedWalk_zero i₁ i₂ b X j)]; exact measurable_coord_multiHistory hX j hmn
  | succ r =>
    have hmc : Measurable[multiHistory X hX n] (meetCount X i₁ i₂ (r + 1)) :=
      (measurable_meetCount_history hX i₁ i₂ r).mono
        ((multiHistory X hX).mono (Nat.le_of_succ_le hmn)) le_rfl
    have hset : MeasurableSet[multiHistory X hX n]
        {ω | coinAt b (meetCount X i₁ i₂ (r + 1) ω) = true} :=
      hmc (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | coinAt b k = true})
    rw [show switchedWalk i₁ i₂ b X j (r + 1) = fun ω ↦
        if coinAt b (meetCount X i₁ i₂ (r + 1) ω) = true
        then X (Equiv.swap i₁ i₂ j) (r + 1) ω else X j (r + 1) ω from funext fun ω ↦ by
      simp only [switchedWalk_def, switchPerm_def]; split_ifs <;> rfl]
    exact Measurable.ite hset (measurable_coord_multiHistory hX (Equiv.swap i₁ i₂ j) hmn)
      (measurable_coord_multiHistory hX j hmn)

/-- Ambient measurability of `switchedWalk i₁ i₂ b X j n`. -/
theorem measurable_switchedWalk {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i₁ i₂ : Fin K)
    (b : ℕ → Bool) (j : Fin K) (n : ℕ) :
    Measurable (switchedWalk i₁ i₂ b X j n) :=
  (measurable_switchedWalk_history hX i₁ i₂ b j le_rfl).mono ((multiHistory X hX).le n) le_rfl

private theorem multiHistory_switchedWalk_le {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i₁ i₂ : Fin K) (b : ℕ → Bool) :
    multiHistory (switchedWalk i₁ i₂ b X) (measurable_switchedWalk hX i₁ i₂ b) ≤
      multiHistory X hX := fun n ↦ by
  rw [multiHistory_apply]
  exact iSup₂_le fun m hm ↦ iSup_le fun j ↦
    (measurable_switchedWalk_history hX i₁ i₂ b j hm).comap_le

/-- `switchedWalk` preserves the natural joint filtration `multiHistory`. -/
theorem multiHistory_switchedWalk {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i₁ i₂ : Fin K) (b : ℕ → Bool) :
    multiHistory (switchedWalk i₁ i₂ b X) (measurable_switchedWalk hX i₁ i₂ b) =
      multiHistory X hX := by
  let Y := switchedWalk i₁ i₂ b X
  have hY : ∀ i n, Measurable (Y i n) := measurable_switchedWalk hX i₁ i₂ b
  refine Filtration.ext (funext fun n ↦
    le_antisymm (multiHistory_switchedWalk_le hX i₁ i₂ b n) ?_)
  have hback := multiHistory_switchedWalk_le hY i₁ i₂ b n
  rwa [multiHistory_congr (measurable_switchedWalk hY i₁ i₂ b) hX
    (switchedWalk_switchedWalk i₁ i₂ b X)] at hback

namespace IsMultiWalkerERRW
variable {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

private theorem switchedWalk_condProb (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K)
    (b : ℕ → Bool) (n : ℕ) (i : Fin K) (dir : Bool) :
    let Y := switchedWalk i₁ i₂ b X
    let d : ℤ := if dir then 1 else -1
    let E : Set Ω := {ω | Y i (n + 1) ω = Y i n ω + d ∧ ∀ j ≠ i, Y j (n + 1) ω = Y j n ω}
    P[E.indicator (1 : Ω → ℝ) |
        multiHistory Y (measurable_switchedWalk h.measurable_X i₁ i₂ b) n] =ᵐ[P]
      fun ω ↦ (1 / (K : ℝ)) *
        ((if dir then multiEdgeWeight W Y n (Y i n ω) ω
          else multiEdgeWeight W Y n (Y i n ω - 1) ω) /
        (multiEdgeWeight W Y n (Y i n ω - 1) ω + multiEdgeWeight W Y n (Y i n ω) ω)) := by
  intro Y d E
  let ℱX := multiHistory X h.measurable_X
  let A_T : Set Ω := {ω | coinAt b (meetCount X i₁ i₂ (n + 1) ω) = true}
  let A_F : Set Ω := {ω | coinAt b (meetCount X i₁ i₂ (n + 1) ω) = false}
  let i' := Equiv.swap i₁ i₂ i
  let E_X (k : Fin K) : Set Ω :=
    {ω | X k (n + 1) ω = X k n ω + d ∧ ∀ j ≠ k, X j (n + 1) ω = X j n ω}
  have hAT_meas : MeasurableSet[ℱX n] A_T :=
    (measurable_meetCount_history h.measurable_X i₁ i₂ n)
      (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | coinAt b k = true})
  have hAF_meas : MeasurableSet[ℱX n] A_F :=
    (measurable_meetCount_history h.measurable_X i₁ i₂ n)
      (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | coinAt b k = false})
  have hEX_meas : ∀ k, MeasurableSet (E_X k) := fun k ↦ h.measurableSet_stepEvent n k d
  have hint : ∀ k, Integrable ((E_X k).indicator (1 : Ω → ℝ)) P :=
    fun k ↦ (integrable_const (1 : ℝ)).indicator (hEX_meas k)
  have hind : E.indicator (1 : Ω → ℝ) =
      A_T.indicator ((E_X i').indicator (1 : Ω → ℝ)) +
        A_F.indicator ((E_X i).indicator (1 : Ω → ℝ)) := by
    ext ω
    simp only [Pi.add_apply, Set.indicator_apply, Pi.one_apply, E, E_X, A_T, A_F,
      Set.mem_ofPred_eq]
    have hs : ∀ j, Y j n ω = X (switchPerm i₁ i₂ b X (n + 1) ω j) n ω ∧
        Y j (n + 1) ω = X (switchPerm i₁ i₂ b X (n + 1) ω j) (n + 1) ω :=
      fun j ↦ switchedWalk_at_step i₁ i₂ b X j n ω
    by_cases hc : coinAt b (meetCount X i₁ i₂ (n + 1) ω) = true
    · have hperm : switchPerm i₁ i₂ b X (n + 1) ω = Equiv.swap i₁ i₂ := by
        simp [switchPerm_def, hc]
      have heqv : (Y i (n + 1) ω = Y i n ω + d ∧ ∀ j ≠ i, Y j (n + 1) ω = Y j n ω) ↔
          (X i' (n + 1) ω = X i' n ω + d ∧ ∀ j ≠ i', X j (n + 1) ω = X j n ω) := by
        simp_rw [fun j ↦ (hs j).1, fun j ↦ (hs j).2, hperm]
        refine and_congr_right fun _ ↦ ⟨fun hall j hj ↦ ?_, fun hall j hj ↦ ?_⟩
        · simpa [i', Equiv.swap_apply_self] using hall (Equiv.swap i₁ i₂ j)
            (fun h' ↦ hj (by rw [← Equiv.swap_apply_self i₁ i₂ j, h']))
        · exact hall (Equiv.swap i₁ i₂ j) (fun h' ↦ hj ((Equiv.swap i₁ i₂).injective h'))
      simp [hc, heqv]
    · have hperm : switchPerm i₁ i₂ b X (n + 1) ω = 1 := by simp [switchPerm_def, hc]
      have heqv : (Y i (n + 1) ω = Y i n ω + d ∧ ∀ j ≠ i, Y j (n + 1) ω = Y j n ω) ↔
          (X i (n + 1) ω = X i n ω + d ∧ ∀ j ≠ i, X j (n + 1) ω = X j n ω) := by
        simp_rw [fun j ↦ (hs j).1, fun j ↦ (hs j).2, hperm, Equiv.Perm.coe_one, id_eq]
      simp [hc, heqv]
  have hXprob : ∀ k, P[(E_X k).indicator (1 : Ω → ℝ) | ℱX n] =ᵐ[P] fun ω ↦
      (1 / (K : ℝ)) *
        ((if dir then multiEdgeWeight W X n (X k n ω) ω
          else multiEdgeWeight W X n (X k n ω - 1) ω) /
        (multiEdgeWeight W X n (X k n ω - 1) ω + multiEdgeWeight W X n (X k n ω) ω)) := by
    intro k
    cases dir
    · simpa [E_X, d, sub_eq_add_neg, ℱX] using h.condProb_left n k
    · simpa [E_X, d, ℱX] using h.condProb_right n k
  have hℱ_le := ℱX.le n
  have hsum := condExp_add ((hint i').indicator (hℱ_le _ hAT_meas))
    ((hint i).indicator (hℱ_le _ hAF_meas)) (ℱX n)
  have hindT := condExp_indicator (hint i') hAT_meas
  have hindF := condExp_indicator (hint i) hAF_meas
  have hfilt : multiHistory Y (measurable_switchedWalk h.measurable_X i₁ i₂ b) n = ℱX n :=
    congrArg (fun F : Filtration ℕ mΩ ↦ F n) (multiHistory_switchedWalk h.measurable_X i₁ i₂ b)
  rw [hfilt, hind]
  filter_upwards [hsum, hindT, hindF, hXprob i', hXprob i] with ω h1 h2 h3 h4 h5
  rw [h1]
  dsimp only [Pi.add_apply] at h2 h3 ⊢
  rw [h2, h3]
  have hs : Y i n ω = X (switchPerm i₁ i₂ b X (n + 1) ω i) n ω :=
    (switchedWalk_at_step i₁ i₂ b X i n ω).1
  by_cases hc : coinAt b (meetCount X i₁ i₂ (n + 1) ω) = true
  · have hmemT : ω ∈ A_T := hc
    have hnotF : ω ∉ A_F := by simp [A_F, hc]
    have hYeq : Y i n ω = X i' n ω := by simp [hs, switchPerm_def, hc, i']
    simp [hmemT, hnotF, h4, hYeq, Y, multiEdgeWeight_switchedWalk]
  · have hnotT : ω ∉ A_T := hc
    have hmemF : ω ∈ A_F := Bool.eq_false_iff.mpr hc
    have hYeq : Y i n ω = X i n ω := by simp [hs, switchPerm_def, hc]
    simp [hnotT, hmemF, h5, hYeq, Y, multiEdgeWeight_switchedWalk]

/-- For every deterministic coin sequence `b`, `switchedWalk i₁ i₂ b X` is again a `K`-walker
interacting ERRW with the same scheme `W` and initial state `x₀`. -/
theorem isMultiWalkerERRW_switchedWalk (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K)
    (b : ℕ → Bool) :
    IsMultiWalkerERRW W x₀ (switchedWalk i₁ i₂ b X) P where
  scheme := h.scheme
  measurable_X := measurable_switchedWalk h.measurable_X i₁ i₂ b
  init_pos := by filter_upwards [h.init_pos] with ω hω j; simp [hω j]
  step_support n := by
    filter_upwards [h.step_support n] with ω ⟨i, hi, hne⟩
    let σ := switchPerm i₁ i₂ b X (n + 1) ω
    refine ⟨σ i, ?_, fun j hj ↦ ?_⟩
    · have hst := switchedWalk_at_step i₁ i₂ b X (σ i) n ω
      have hss : σ (σ i) = i := switchPerm_involutive i₁ i₂ b X (n + 1) ω i
      rw [hst.1, hst.2, hss]; exact hi
    · have hst := switchedWalk_at_step i₁ i₂ b X j n ω
      rw [hst.1, hst.2]
      refine hne (σ j) fun h' ↦ hj ?_
      calc j = σ (σ j) := (switchPerm_involutive i₁ i₂ b X (n + 1) ω j).symm
        _ = σ i := congrArg σ h'
  condProb_right n i := by
    filter_upwards [h.switchedWalk_condProb i₁ i₂ b n i true] with ω hω
    simpa using hω
  condProb_left n i := by
    filter_upwards [h.switchedWalk_condProb i₁ i₂ b n i false] with ω hω
    simpa [sub_eq_add_neg] using hω

/-- For every deterministic coin sequence `b`, `switchedWalk i₁ i₂ b X` has the same path-space
law as `X`. -/
theorem map_switchedWalk_eq (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) (b : ℕ → Bool) :
    P.map (fun ω n j ↦ switchedWalk i₁ i₂ b X j n ω) = P.map (fun ω n j ↦ X j n ω) := by
  rw [(h.isMultiWalkerERRW_switchedWalk i₁ i₂ b).map_eq_canonical, h.map_eq_canonical]

end IsMultiWalkerERRW

/-! ### Fair-Coin Product Measure and Fubini Reduction -/

private noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
private theorem coinMeasure_def :
    coinMeasure = Measure.infinitePi fun _ : ℕ ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by rfl
private instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure := by
  rw [coinMeasure_def]; infer_instance

private theorem bernoulli_half_singleton (c : Bool) :
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ {c} = (2⁻¹ : ℝ≥0∞) := by
  cases c
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) (by simp)]
    have hnn : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) =
        (2⁻¹ : NNReal) := by ext; simp [unitInterval.coe_symm_eq]; norm_num
    rw [hnn]; simp
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (by simp) (by simp)]
    have hnn : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (2⁻¹ : NNReal) := by ext; norm_num
    rw [hnn]; simp

private theorem coinMeasure_eventually_eq_const_zero {m : ℕ → ℕ} (hm : StrictMono m) (c : Bool) :
    coinMeasure {b : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, b (m k) = c} = 0 := by
  rw [show {b : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, b (m k) = c} =
      ⋃ N : ℕ, {b : ℕ → Bool | ∀ k ≥ N, b (m k) = c} from by ext b; simp]
  refine measure_iUnion_null fun N ↦ ?_
  let T : Set (ℕ → Bool) := {b | ∀ k ≥ N, b (m k) = c}
  have hle : ∀ r : ℕ, coinMeasure T ≤ (2⁻¹ : ℝ≥0∞) ^ r := fun r ↦ by
    let s : Finset ℕ := (Finset.Ico N (N + r)).image m
    have hsub : T ⊆ Set.pi (↑s) fun _ ↦ ({c} : Set Bool) := fun b hb x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_Ico, s] at hx
      obtain ⟨k, ⟨hkN, _⟩, rfl⟩ := hx; exact hb k hkN
    calc coinMeasure T
        ≤ coinMeasure (Set.pi (↑s) fun _ ↦ ({c} : Set Bool)) := measure_mono hsub
      _ = ∏ _x ∈ s, ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ {c} := by
          rw [coinMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton c]
      _ = (2⁻¹ : ℝ≥0∞) ^ s.card := by simp_rw [bernoulli_half_singleton]; rw [Finset.prod_const]
      _ = (2⁻¹ : ℝ≥0∞) ^ r := by
          rw [Finset.card_image_of_injective _ hm.injective, Nat.card_Ico,
            Nat.add_sub_cancel_left]
  have htend : Tendsto (fun r : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ r) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) bot_le

private theorem measurable_switchedWalk_prod {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i₁ i₂ : Fin K) :
    Measurable (fun p : Ω × (ℕ → Bool) ↦ fun n j ↦ switchedWalk i₁ i₂ p.2 X j n p.1) := by
  refine measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hcoin : Measurable (fun p : Ω × (ℕ → Bool) ↦ coinAt p.2 (meetCount X i₁ i₂ n p.1)) := by
    refine measurable_to_countable' fun c ↦ ?_
    have hpre : (fun p : Ω × (ℕ → Bool) ↦ coinAt p.2 (meetCount X i₁ i₂ n p.1)) ⁻¹' {c} =
        ⋃ k : ℕ, ({ω | meetCount X i₁ i₂ n ω = k} ×ˢ {b | coinAt b k = c}) := by
      ext ⟨ω, b⟩; simp
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.prod
      ((measurable_meetCount hX i₁ i₂ n) (measurableSet_singleton k)) ?_
    cases k with
    | zero =>
      simp only [coinAt_zero]
      exact (measurable_const (a := false)) (measurableSet_singleton c)
    | succ m =>
      simp only [coinAt_succ]
      exact (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) m) (measurableSet_singleton c)
  have heq : (fun p : Ω × (ℕ → Bool) ↦ switchedWalk i₁ i₂ p.2 X j n p.1) =
      fun p ↦ if coinAt p.2 (meetCount X i₁ i₂ n p.1) = true
        then X (Equiv.swap i₁ i₂ j) n p.1 else X j n p.1 := by
    ext ⟨ω, b⟩; simp only [switchedWalk_def, switchPerm_def]; split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite (hcoin (measurableSet_singleton true))
    ((hX (Equiv.swap i₁ i₂ j) n).comp measurable_fst)
    ((hX j n).comp measurable_fst)

private theorem IsMultiWalkerERRW.measure_preimage_eq_zero_of_ae_coin {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ}
    {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K)
    {S : Set (MultiPathSpace K)} (hS : MeasurableSet S)
    (hae : ∀ᵐ ω ∂P, ∀ᵐ b ∂coinMeasure, (fun n j ↦ switchedWalk i₁ i₂ b X j n ω) ∉ S) :
    P {ω | (fun n j ↦ X j n ω) ∈ S} = 0 := by
  let Φ : Ω × (ℕ → Bool) → MultiPathSpace K := fun p n j ↦ switchedWalk i₁ i₂ p.2 X j n p.1
  have hΦ : Measurable Φ := measurable_switchedWalk_prod h.measurable_X i₁ i₂
  let E : Set (Ω × (ℕ → Bool)) := Φ ⁻¹' S
  have hE : MeasurableSet E := hΦ hS
  have hX_meas : Measurable (fun ω n j ↦ X j n ω) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun j ↦ h.measurable_X j n
  have hrow : ∀ b : ℕ → Bool,
      P ((fun ω ↦ (ω, b)) ⁻¹' E) = P {ω | (fun n j ↦ X j n ω) ∈ S} := fun b ↦ by
    have hlaw := h.map_switchedWalk_eq i₁ i₂ b
    have hY_meas : Measurable (fun ω n j ↦ switchedWalk i₁ i₂ b X j n ω) :=
      measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun j ↦
        measurable_switchedWalk h.measurable_X i₁ i₂ b j n
    rw [show (fun ω ↦ (ω, b)) ⁻¹' E = (fun ω n j ↦ switchedWalk i₁ i₂ b X j n ω) ⁻¹' S from rfl,
      ← Measure.map_apply hY_meas hS, hlaw, Measure.map_apply hX_meas hS]; rfl
  have hprod_lhs : (P.prod coinMeasure) E = P {ω | (fun n j ↦ X j n ω) ∈ S} := by
    rw [Measure.prod_apply_symm hE]
    simp_rw [hrow]
    rw [lintegral_const, measure_univ, mul_one]
  have hprod_rhs : (P.prod coinMeasure) E = 0 := by
    rw [Measure.prod_apply hE]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae] with ω hω
    have hpre : Prod.mk ω ⁻¹' E = {b | (fun n j ↦ switchedWalk i₁ i₂ b X j n ω) ∈ S} := rfl
    rw [hpre]
    simpa only [ae_iff, not_not, Pi.zero_apply] using hω
  exact hprod_lhs.symm.trans hprod_rhs

/-! ### Excursion Selection and Lemma `labelExchange` -/

private theorem exists_time_lt_meetCount {K : ℕ} {Ω : Type*} {X : Fin K → ℕ → Ω → ℤ}
    {i₁ i₂ : Fin K} {ω : Ω} (hmeet : ω ∈ MeetInfinitelyOften X i₁ i₂) (r : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, r < meetCount X i₁ i₂ n ω := by
  rw [mem_meetInfinitelyOften_iff] at hmeet
  have hbase : ∃ N : ℕ, r < meetCount X i₁ i₂ N ω := by
    induction r with
    | zero =>
      obtain ⟨n, hn⟩ := hmeet.nonempty; have hne : X i₁ n ω = X i₂ n ω := hn
      refine ⟨n + 1, ?_⟩
      rw [meetCount_succ, ite_eq_left_iff.mpr fun h ↦ absurd hne h]; omega
    | succ r ih =>
      obtain ⟨N, hN⟩ := ih; obtain ⟨n, hn, hgt⟩ := hmeet.exists_gt N
      have hne : X i₁ n ω = X i₂ n ω := hn
      have hle : meetCount X i₁ i₂ N ω ≤ meetCount X i₁ i₂ n ω := meetCount_mono X i₁ i₂ ω hgt.le
      refine ⟨n + 1, ?_⟩
      rw [meetCount_succ, ite_eq_left_iff.mpr fun h ↦ absurd hne h]; omega
  obtain ⟨N, hN⟩ := hbase
  exact ⟨N, fun n hn ↦ hN.trans_le (meetCount_mono X i₁ i₂ ω hn)⟩

private def iterPair (step : ℕ → ℕ × ℕ → ℕ × ℕ) (init : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => init
  | k + 1 => step k (iterPair step init k)

private theorem exists_excursion_abs_ge {K : ℕ} {Ω : Type*} {X : Fin K → ℕ → Ω → ℤ}
    {i₁ i₂ i : Fin K} {ω : Ω} (hmeet : ω ∈ MeetInfinitelyOften X i₁ i₂)
    (hinf : ω ∉ HasFiniteRangeWalker X i) :
    ∃ (m t : ℕ → ℕ), StrictMono m ∧ (∀ k, meetCount X i₁ i₂ (t k) ω = m k + 1) ∧
      (∀ k : ℕ, (k : ℤ) ≤ |X i (t k) ω|) := by
  classical
  have hstep : ∀ (r k : ℕ), ∃ t : ℕ, r < meetCount X i₁ i₂ t ω ∧ (k : ℤ) ≤ |X i t ω| :=
    fun r k ↦ by
      obtain ⟨N, hN⟩ := exists_time_lt_meetCount hmeet r
      let B : ℕ := max k ((Finset.range N).sup (fun n ↦ (X i n ω).natAbs))
      have hnot := (hasFiniteRangeWalker_iff_exists_abs_le X i ω).not.mp hinf
      push Not at hnot; obtain ⟨t, ht⟩ := hnot B
      have ht_ge : N ≤ t := by
        by_contra hlt
        have hle : (X i t ω).natAbs ≤ B := (Finset.le_sup (f := fun n ↦ (X i n ω).natAbs)
          (Finset.mem_range.mpr (not_le.mp hlt))).trans (le_max_right _ _)
        rw [← Int.natCast_natAbs (X i t ω)] at ht
        exact absurd ht (not_lt.mpr (Int.ofNat_le.mpr hle))
      refine ⟨t, hN t ht_ge, ?_⟩
      rw [← Int.natCast_natAbs (X i t ω)] at ht ⊢
      have hkB : k ≤ B := le_max_left _ _; omega
  choose stepFn hstepFn using hstep
  let seq : ℕ → ℕ × ℕ := iterPair
    (fun k prev ↦ let t' := stepFn (prev.1 + 1) (k + 1); (meetCount X i₁ i₂ t' ω - 1, t'))
    (let t₀ := stepFn 0 0; (meetCount X i₁ i₂ t₀ ω - 1, t₀))
  let m : ℕ → ℕ := fun k ↦ (seq k).1
  let t : ℕ → ℕ := fun k ↦ (seq k).2
  have hprop : ∀ k : ℕ, meetCount X i₁ i₂ (t k) ω = m k + 1 ∧ (k : ℤ) ≤ |X i (t k) ω|
    | 0 => ⟨by
        obtain ⟨hgt, _⟩ := hstepFn 0 0
        change meetCount X i₁ i₂ (stepFn 0 0) ω = (meetCount X i₁ i₂ (stepFn 0 0) ω - 1) + 1
        omega, (hstepFn 0 0).2⟩
    | k + 1 => ⟨by
        obtain ⟨hgt, _⟩ := hstepFn (m k + 1) (k + 1)
        change meetCount X i₁ i₂ (stepFn (m k + 1) (k + 1)) ω =
          (meetCount X i₁ i₂ (stepFn (m k + 1) (k + 1)) ω - 1) + 1
        omega, (hstepFn (m k + 1) (k + 1)).2⟩
  refine ⟨m, t, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ (hprop k).1, fun k ↦ (hprop k).2⟩
  have hgt := (hstepFn (m k + 1) (k + 1)).1; have heq := (hprop (k + 1)).1
  change m k + 1 < meetCount X i₁ i₂ (t (k + 1)) ω at hgt; omega

private theorem exists_excursion_eq {K : ℕ} {Ω : Type*} {X : Fin K → ℕ → Ω → ℤ}
    {i₁ i₂ i : Fin K} {ω : Ω} {z : ℤ} (hmeet : ω ∈ MeetInfinitelyOften X i₁ i₂)
    (hinf : {n : ℕ | X i n ω = z}.Infinite) :
    ∃ (m t : ℕ → ℕ), StrictMono m ∧ StrictMono t ∧
      (∀ k, meetCount X i₁ i₂ (t k) ω = m k + 1) ∧ (∀ k, X i (t k) ω = z) := by
  classical
  have hstep : ∀ (r T : ℕ), ∃ t : ℕ, r < meetCount X i₁ i₂ t ω ∧ T ≤ t ∧ X i t ω = z :=
    fun r T ↦ by
      obtain ⟨N, hN⟩ := exists_time_lt_meetCount hmeet r
      obtain ⟨t, ht_eq, ht_gt⟩ := hinf.exists_gt (max N T)
      exact ⟨t, hN t (by omega), by omega, ht_eq⟩
  choose stepFn hstepFn using hstep
  let seq : ℕ → ℕ × ℕ := iterPair
    (fun _ prev ↦ let t' := stepFn (prev.1 + 1) (prev.2 + 1); (meetCount X i₁ i₂ t' ω - 1, t'))
    (let t₀ := stepFn 0 0; (meetCount X i₁ i₂ t₀ ω - 1, t₀))
  let m : ℕ → ℕ := fun k ↦ (seq k).1
  let t : ℕ → ℕ := fun k ↦ (seq k).2
  have hprop : ∀ k : ℕ, meetCount X i₁ i₂ (t k) ω = m k + 1 ∧ X i (t k) ω = z
    | 0 => ⟨by
        obtain ⟨hgt, _, _⟩ := hstepFn 0 0
        change meetCount X i₁ i₂ (stepFn 0 0) ω = (meetCount X i₁ i₂ (stepFn 0 0) ω - 1) + 1
        omega, (hstepFn 0 0).2.2⟩
    | k + 1 => ⟨by
        obtain ⟨hgt, _, _⟩ := hstepFn (m k + 1) (t k + 1)
        change meetCount X i₁ i₂ (stepFn (m k + 1) (t k + 1)) ω =
          (meetCount X i₁ i₂ (stepFn (m k + 1) (t k + 1)) ω - 1) + 1
        omega, (hstepFn (m k + 1) (t k + 1)).2.2⟩
  have hm : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
    have hgt := (hstepFn (m k + 1) (t k + 1)).1; have heq := (hprop (k + 1)).1
    change m k + 1 < meetCount X i₁ i₂ (t (k + 1)) ω at hgt; omega
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun k ↦ by
    have hle := (hstepFn (m k + 1) (t k + 1)).2.1; change t k + 1 ≤ t (k + 1) at hle; omega
  exact ⟨m, t, hm, ht, fun k ↦ (hprop k).1, fun k ↦ (hprop k).2⟩

namespace IsMultiWalkerERRW
variable {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

private theorem mem_meetInfinitelyOften_path_iff {K : ℕ} {Ω : Type*} {X : Fin K → ℕ → Ω → ℤ}
    {i₁ i₂ : Fin K} {ω : Ω} :
    (fun n j ↦ X j n ω) ∈ MeetInfinitelyOften multiCoord i₁ i₂ ↔
      ω ∈ MeetInfinitelyOften X i₁ i₂ := by
  simp only [mem_meetInfinitelyOften_iff, multiCoord_apply]

private theorem mem_hasFiniteRangeWalker_path_iff {K : ℕ} {Ω : Type*} {X : Fin K → ℕ → Ω → ℤ}
    {i : Fin K} {ω : Ω} :
    (fun n j ↦ X j n ω) ∈ HasFiniteRangeWalker multiCoord i ↔
      ω ∈ HasFiniteRangeWalker X i := by
  simp only [mem_hasFiniteRangeWalker_iff, multiCoord_apply]

private theorem labelExchange_bothInf_asymm (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ → ω ∉ HasFiniteRangeWalker X i₁ →
      ω ∉ HasFiniteRangeWalker X i₂ := by
  let S : Set (MultiPathSpace K) := MeetInfinitelyOften multiCoord i₁ i₂ ∩
    (HasFiniteRangeWalker multiCoord i₁)ᶜ ∩ HasFiniteRangeWalker multiCoord i₂
  have hS : MeasurableSet S :=
    ((measurableSet_meetInfinitelyOften measurable_multiCoord i₁ i₂).inter
      (measurableSet_hasFiniteRangeWalker measurable_multiCoord i₁).compl).inter
      (measurableSet_hasFiniteRangeWalker measurable_multiCoord i₂)
  have hzero : P {ω | (fun n j ↦ X j n ω) ∈ S} = 0 := by
    refine h.measure_preimage_eq_zero_of_ae_coin i₁ i₂ hS (ae_of_all _ fun ω ↦ ?_)
    by_cases hmeet : ω ∈ MeetInfinitelyOften X i₁ i₂
    · by_cases h1 : ω ∉ HasFiniteRangeWalker X i₁
      · obtain ⟨m, t, hm, hmc, hbd⟩ := exists_excursion_abs_ge hmeet h1
        have hsub : {b : ℕ → Bool | (fun n j ↦ switchedWalk i₁ i₂ b X j n ω) ∈ S} ⊆
            {b : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, b (m k) = false} := by
          rintro b ⟨⟨_, _⟩, hb_fin⟩
          obtain ⟨M, hM⟩ := (hasFiniteRangeWalker_iff_exists_abs_le multiCoord i₂ _).mp hb_fin
          refine ⟨M + 1, fun k hk ↦ ?_⟩; by_contra htrue
          have hbt : b (m k) = true := Bool.eq_true_of_not_eq_false htrue
          have hsw : switchedWalk i₁ i₂ b X i₂ (t k) ω = X i₁ (t k) ω := by
            simp [switchedWalk_def, switchPerm_def, hmc k, hbt]
          have hle1 := hbd k; have hle2 : |switchedWalk i₁ i₂ b X i₂ (t k) ω| ≤ (M : ℤ) := by
            simpa using hM (t k)
          rw [hsw] at hle2; omega
        exact ae_iff.mpr (by
          simpa only [not_not] using
            measure_mono_null hsub (coinMeasure_eventually_eq_const_zero hm false))
      · by_cases h2 : ω ∉ HasFiniteRangeWalker X i₂
        · obtain ⟨m, t, hm, hmc, hbd⟩ := exists_excursion_abs_ge hmeet h2
          have hsub : {b : ℕ → Bool | (fun n j ↦ switchedWalk i₁ i₂ b X j n ω) ∈ S} ⊆
              {b : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, b (m k) = true} := by
            rintro b ⟨⟨_, _⟩, hb_fin⟩
            obtain ⟨M, hM⟩ := (hasFiniteRangeWalker_iff_exists_abs_le multiCoord i₂ _).mp hb_fin
            refine ⟨M + 1, fun k hk ↦ ?_⟩; by_contra hfalse
            have hbf : b (m k) = false := Bool.eq_false_iff.mpr hfalse
            have hsw : switchedWalk i₁ i₂ b X i₂ (t k) ω = X i₂ (t k) ω := by
              simp [switchedWalk_def, switchPerm_def, hmc k, hbf]
            have hle1 := hbd k; have hle2 : |switchedWalk i₁ i₂ b X i₂ (t k) ω| ≤ (M : ℤ) := by
              simpa using hM (t k)
            rw [hsw] at hle2; omega
          exact ae_iff.mpr (by
            simpa only [not_not] using
              measure_mono_null hsub (coinMeasure_eventually_eq_const_zero hm true))
        · push Not at h1 h2; rw [mem_hasFiniteRangeWalker_iff] at h1 h2
          refine ae_of_all _ fun b ⟨⟨_, hb_not⟩, _⟩ ↦ hb_not ?_
          rw [mem_hasFiniteRangeWalker_iff]; refine (h1.union h2).subset ?_
          rintro z ⟨n, rfl⟩; simp only [multiCoord_apply, switchedWalk_def, switchPerm_def]
          split_ifs <;> [rw [Equiv.swap_apply_left i₁ i₂]; skip] <;> [exact Or.inr ⟨n, rfl⟩;
            exact Or.inl ⟨n, rfl⟩]
    · refine ae_of_all _ fun b ⟨⟨hb_meet, _⟩, _⟩ ↦ hmeet ?_
      have hsw := mem_meetInfinitelyOften_path_iff.mp hb_meet
      rwa [meetInfinitelyOften_switchedWalk] at hsw
  have hae : ∀ᵐ ω ∂P, (fun n j ↦ X j n ω) ∉ S := ae_iff.mpr (by simpa only [not_not] using hzero)
  filter_upwards [hae] with ω hω hm h1 h2
  exact hω ⟨⟨mem_meetInfinitelyOften_path_iff.mpr hm,
    fun h' ↦ h1 (mem_hasFiniteRangeWalker_path_iff.mp h')⟩,
    mem_hasFiniteRangeWalker_path_iff.mpr h2⟩

private theorem labelExchange_bothVisInf_asymm (h : IsMultiWalkerERRW W x₀ X P)
    (i₁ i₂ : Fin K) (z : ℤ) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      {n : ℕ | X i₁ n ω = z}.Infinite → {n : ℕ | X i₂ n ω = z}.Infinite := by
  let V₁ : Set (MultiPathSpace K) := {p | {n : ℕ | multiCoord i₁ n p = z}.Infinite}
  let F₂ : Set (MultiPathSpace K) := {p | {n : ℕ | multiCoord i₂ n p = z}.Finite}
  let S : Set (MultiPathSpace K) := MeetInfinitelyOften multiCoord i₁ i₂ ∩ V₁ ∩ F₂
  have hV₁ : MeasurableSet V₁ := by
    rw [show V₁ = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), {p | multiCoord i₁ n p = z} from by
      ext p; simp only [V₁, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hp N ↦ by obtain ⟨n, hn, hgt⟩ := hp.exists_gt N; exact ⟨n, hgt.le, hn⟩,
        fun hp ↦ Set.infinite_of_forall_exists_gt fun N ↦
          by obtain ⟨n, hle, hn⟩ := hp (N + 1); exact ⟨n, hn, by omega⟩⟩]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ (measurable_multiCoord i₁ n) (measurableSet_singleton z)
  have hF₂ : MeasurableSet F₂ := by
    rw [show F₂ = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {p | multiCoord i₂ n p ≠ z} from by
      ext p; simp only [F₂, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun hp ↦ ?_, fun ⟨N, hN⟩ ↦ (Set.finite_lt_nat N).subset fun n hn ↦
        by by_contra hle; exact hN n (not_lt.mp hle) hn⟩
      obtain ⟨N, hN⟩ := hp.bddAbove; exact ⟨N + 1, fun n hn heq ↦ absurd (hN heq) (by omega)⟩]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      ((measurable_multiCoord i₂ n) (measurableSet_singleton z)).compl
  have hS : MeasurableSet S :=
    ((measurableSet_meetInfinitelyOften measurable_multiCoord i₁ i₂).inter hV₁).inter hF₂
  have hzero : P {ω | (fun n j ↦ X j n ω) ∈ S} = 0 := by
    refine h.measure_preimage_eq_zero_of_ae_coin i₁ i₂ hS (ae_of_all _ fun ω ↦ ?_)
    by_cases hmeet : ω ∈ MeetInfinitelyOften X i₁ i₂
    · by_cases h1 : {n : ℕ | X i₁ n ω = z}.Infinite
      · obtain ⟨m, t, hm, ht, hmc, heq⟩ := exists_excursion_eq hmeet h1
        have hsub : {b : ℕ → Bool | (fun n j ↦ switchedWalk i₁ i₂ b X j n ω) ∈ S} ⊆
            {b : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, b (m k) = false} := by
          rintro b ⟨⟨_, _⟩, hb_fin⟩
          obtain ⟨B, hB⟩ := (by simpa [F₂] using hb_fin :
            {n : ℕ | switchedWalk i₁ i₂ b X i₂ n ω = z}.Finite).bddAbove
          refine ⟨B + 1, fun k hk ↦ ?_⟩; by_contra htrue
          have hbt : b (m k) = true := Bool.eq_true_of_not_eq_false htrue
          have hsw : switchedWalk i₁ i₂ b X i₂ (t k) ω = z := by
            simp [switchedWalk_def, switchPerm_def, hmc k, hbt, heq k]
          have hle : t k ≤ B := hB hsw; have hkt : k ≤ t k := ht.id_le k; omega
        exact ae_iff.mpr (by
          simpa only [not_not] using
            measure_mono_null hsub (coinMeasure_eventually_eq_const_zero hm false))
      · by_cases h2 : {n : ℕ | X i₂ n ω = z}.Infinite
        · obtain ⟨m, t, hm, ht, hmc, heq⟩ := exists_excursion_eq hmeet h2
          have hsub : {b : ℕ → Bool | (fun n j ↦ switchedWalk i₁ i₂ b X j n ω) ∈ S} ⊆
              {b : ℕ → Bool | ∃ N : ℕ, ∀ k ≥ N, b (m k) = true} := by
            rintro b ⟨⟨_, _⟩, hb_fin⟩
            obtain ⟨B, hB⟩ := (by simpa [F₂] using hb_fin :
              {n : ℕ | switchedWalk i₁ i₂ b X i₂ n ω = z}.Finite).bddAbove
            refine ⟨B + 1, fun k hk ↦ ?_⟩; by_contra hfalse
            have hbf : b (m k) = false := Bool.eq_false_iff.mpr hfalse
            have hsw : switchedWalk i₁ i₂ b X i₂ (t k) ω = z := by
              simp [switchedWalk_def, switchPerm_def, hmc k, hbf, heq k]
            have hle : t k ≤ B := hB hsw; have hkt : k ≤ t k := ht.id_le k; omega
          exact ae_iff.mpr (by
            simpa only [not_not] using
              measure_mono_null hsub (coinMeasure_eventually_eq_const_zero hm true))
        · simp only [Set.not_infinite] at h1 h2
          refine ae_of_all _ fun b ⟨⟨_, hb_inf⟩, _⟩ ↦ ?_
          have hinf_sw : {n : ℕ | switchedWalk i₁ i₂ b X i₁ n ω = z}.Infinite := by
            simpa [V₁] using hb_inf
          refine hinf_sw ((h1.union h2).subset fun n hn ↦ ?_)
          simp only [Set.mem_ofPred_eq, Set.mem_union, switchedWalk_def, switchPerm_def] at hn ⊢
          split_ifs at hn <;> [exact Or.inr (Equiv.swap_apply_left i₁ i₂ ▸ hn); exact Or.inl hn]
    · refine ae_of_all _ fun b ⟨⟨hb_meet, _⟩, _⟩ ↦ hmeet ?_
      have hsw := mem_meetInfinitelyOften_path_iff.mp hb_meet
      rwa [meetInfinitelyOften_switchedWalk] at hsw
  have hae : ∀ᵐ ω ∂P, (fun n j ↦ X j n ω) ∉ S := ae_iff.mpr (by simpa only [not_not] using hzero)
  filter_upwards [hae] with ω hω hm h1
  by_contra h2
  exact hω ⟨⟨mem_meetInfinitelyOften_path_iff.mpr hm, by simpa [V₁] using h1⟩,
    by simpa [F₂] using h2⟩

/-- Part (i) of the label-exchange lemma for an arbitrary pair of walkers: on
`MeetInfinitelyOften X i₁ i₂`, almost surely one walker has infinite range iff both do. -/
theorem labelExchange_bothInf_pair (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      (ω ∉ HasFiniteRangeWalker X i₁ ∨ ω ∉ HasFiniteRangeWalker X i₂) →
      ω ∉ HasFiniteRangeWalker X i₁ ∧ ω ∉ HasFiniteRangeWalker X i₂ := by
  have h12 := labelExchange_bothInf_asymm h i₁ i₂
  have h21 := labelExchange_bothInf_asymm h i₂ i₁
  filter_upwards [h12, h21] with ω hω12 hω21 hmeet hor
  rw [meetInfinitelyOften_symm] at hω21
  rcases hor with h1 | h2
  · exact ⟨h1, hω12 hmeet h1⟩
  · exact ⟨hω21 hmeet h2, h2⟩

/-- Equivalence form of part (i) for an arbitrary pair of walkers: on
`MeetInfinitelyOften X i₁ i₂`, almost surely `i₁` has finite range iff `i₂` does. -/
theorem labelExchange_hasFiniteRange_iff_pair (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      (ω ∈ HasFiniteRangeWalker X i₁ ↔ ω ∈ HasFiniteRangeWalker X i₂) := by
  filter_upwards [h.labelExchange_bothInf_pair i₁ i₂] with ω hω hmeet
  constructor <;> intro hfin <;> by_contra hnot
  · exact (hω hmeet (Or.inr hnot)).1 hfin
  · exact (hω hmeet (Or.inl hnot)).2 hfin

/-- Part (ii) of the label-exchange lemma for an arbitrary pair of walkers: on
`MeetInfinitelyOften X i₁ i₂`, almost surely any integer visited infinitely often by one walker is
visited infinitely often by both. -/
theorem labelExchange_bothVisInf_pair (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ → ∀ z : ℤ,
      ({n : ℕ | X i₁ n ω = z}.Infinite ∨ {n : ℕ | X i₂ n ω = z}.Infinite) →
      {n : ℕ | X i₁ n ω = z}.Infinite ∧ {n : ℕ | X i₂ n ω = z}.Infinite := by
  have hall : ∀ z : ℤ, ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      ({n : ℕ | X i₁ n ω = z}.Infinite ∨ {n : ℕ | X i₂ n ω = z}.Infinite) →
      {n : ℕ | X i₁ n ω = z}.Infinite ∧ {n : ℕ | X i₂ n ω = z}.Infinite := fun z ↦ by
    have h12 := labelExchange_bothVisInf_asymm h i₁ i₂ z
    have h21 := labelExchange_bothVisInf_asymm h i₂ i₁ z
    filter_upwards [h12, h21] with ω hω12 hω21 hmeet hor
    rw [meetInfinitelyOften_symm] at hω21
    rcases hor with h1 | h2
    · exact ⟨h1, hω12 hmeet h1⟩
    · exact ⟨hω21 hmeet h2, h2⟩
  filter_upwards [ae_all_iff.mpr hall] with ω hω hmeet z hor
  exact hω z hmeet hor

/-- Equivalence form of part (ii) for an arbitrary pair of walkers: on
`MeetInfinitelyOften X i₁ i₂`, almost surely every integer is visited infinitely often by `i₁`
iff it is visited infinitely often by `i₂`. -/
theorem labelExchange_visInf_iff_pair (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ → ∀ z : ℤ,
      ({n : ℕ | X i₁ n ω = z}.Infinite ↔ {n : ℕ | X i₂ n ω = z}.Infinite) := by
  filter_upwards [h.labelExchange_bothVisInf_pair i₁ i₂] with ω hω hmeet z
  exact ⟨fun h1 ↦ (hω hmeet z (Or.inl h1)).2, fun h2 ↦ (hω hmeet z (Or.inr h2)).1⟩

/-- Strong form of part (iii) for an arbitrary pair of walkers: on `MeetInfinitelyOften X i₁ i₂`,
almost surely if every integer is visited infinitely often by one of the two walkers, then both
walkers are recurrent. -/
theorem labelExchange_bothRec_forall_pair (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      (∀ z : ℤ, {n : ℕ | X i₁ n ω = z}.Infinite ∨ {n : ℕ | X i₂ n ω = z}.Infinite) →
      ω ∈ IsRecurrentWalker X i₁ ∧ ω ∈ IsRecurrentWalker X i₂ := by
  filter_upwards [h.labelExchange_bothVisInf_pair i₁ i₂] with ω hω hmeet hall
  rw [mem_isRecurrentWalker_iff, mem_isRecurrentWalker_iff]
  exact ⟨fun z ↦ (hω hmeet z (hall z)).1, fun z ↦ (hω hmeet z (hall z)).2⟩

/-- Part (iii) of the label-exchange lemma for an arbitrary pair of walkers: on
`MeetInfinitelyOften X i₁ i₂`, almost surely if one walker is recurrent then both are
recurrent. -/
theorem labelExchange_bothRec_pair (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      (ω ∈ IsRecurrentWalker X i₁ ∨ ω ∈ IsRecurrentWalker X i₂) →
      ω ∈ IsRecurrentWalker X i₁ ∧ ω ∈ IsRecurrentWalker X i₂ := by
  filter_upwards [h.labelExchange_bothRec_forall_pair i₁ i₂] with ω hω hmeet hor
  rw [mem_isRecurrentWalker_iff, mem_isRecurrentWalker_iff] at hor
  refine hω hmeet fun z ↦ ?_
  rcases hor with h1 | h2
  · exact Or.inl (h1 z)
  · exact Or.inr (h2 z)

/-- Equivalence form of part (iii) for an arbitrary pair of walkers: on
`MeetInfinitelyOften X i₁ i₂`, almost surely `i₁` is recurrent iff `i₂` is recurrent. -/
theorem labelExchange_isRecurrent_iff_pair (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      (ω ∈ IsRecurrentWalker X i₁ ↔ ω ∈ IsRecurrentWalker X i₂) := by
  filter_upwards [h.labelExchange_bothRec_pair i₁ i₂] with ω hω hmeet
  exact ⟨fun h1 ↦ (hω hmeet (Or.inl h1)).2, fun h2 ↦ (hω hmeet (Or.inr h2)).1⟩

/-- Combined label-exchange lemma for any pair of walkers `(i₁, i₂)`: on the event that `i₁`
and `i₂` meet infinitely often, almost surely (i) infinite range propagates between them,
(ii) visiting any integer infinitely often propagates between them, and (iii) recurrence
propagates between them. -/
theorem labelExchange_pair (h : IsMultiWalkerERRW W x₀ X P) (i₁ i₂ : Fin K) :
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₁ i₂ →
      (((ω ∉ HasFiniteRangeWalker X i₁ ∨ ω ∉ HasFiniteRangeWalker X i₂) →
          ω ∉ HasFiniteRangeWalker X i₁ ∧ ω ∉ HasFiniteRangeWalker X i₂) ∧
       (∀ z : ℤ, ({n : ℕ | X i₁ n ω = z}.Infinite ∨ {n : ℕ | X i₂ n ω = z}.Infinite) →
          {n : ℕ | X i₁ n ω = z}.Infinite ∧ {n : ℕ | X i₂ n ω = z}.Infinite) ∧
       ((ω ∈ IsRecurrentWalker X i₁ ∨ ω ∈ IsRecurrentWalker X i₂) →
          ω ∈ IsRecurrentWalker X i₁ ∧ ω ∈ IsRecurrentWalker X i₂)) := by
  filter_upwards [h.labelExchange_bothInf_pair i₁ i₂, h.labelExchange_bothVisInf_pair i₁ i₂,
    h.labelExchange_bothRec_pair i₁ i₂] with ω h1 h2 h3 hmeet
  exact ⟨h1 hmeet, h2 hmeet, h3 hmeet⟩

/-- Part (i) of the label-exchange lemma for the first two walkers in a system of `K ≥ 2`
walkers: on `MeetInfinitelyOften`, almost surely if one walker does not have finite range then
neither does. -/
theorem labelExchange_bothInf (h : IsMultiWalkerERRW W x₀ X P) (hK : 2 ≤ K) :
    let i₀ : Fin K := ⟨0, by omega⟩
    let i₁ : Fin K := ⟨1, by omega⟩
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₀ i₁ →
      (ω ∉ HasFiniteRangeWalker X i₀ ∨ ω ∉ HasFiniteRangeWalker X i₁) →
      ω ∉ HasFiniteRangeWalker X i₀ ∧ ω ∉ HasFiniteRangeWalker X i₁ :=
  h.labelExchange_bothInf_pair ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Part (ii) of the label-exchange lemma for the first two walkers in a system of `K ≥ 2`
walkers: on `MeetInfinitelyOften`, almost surely any integer visited infinitely often by one of
the two walkers is visited infinitely often by both. -/
theorem labelExchange_bothVisInf (h : IsMultiWalkerERRW W x₀ X P) (hK : 2 ≤ K) :
    let i₀ : Fin K := ⟨0, by omega⟩
    let i₁ : Fin K := ⟨1, by omega⟩
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₀ i₁ → ∀ z : ℤ,
      ({n : ℕ | X i₀ n ω = z}.Infinite ∨ {n : ℕ | X i₁ n ω = z}.Infinite) →
      {n : ℕ | X i₀ n ω = z}.Infinite ∧ {n : ℕ | X i₁ n ω = z}.Infinite :=
  h.labelExchange_bothVisInf_pair ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Part (iii) of the label-exchange lemma for the first two walkers in a system of `K ≥ 2`
walkers: on `MeetInfinitelyOften`, almost surely if one walker is recurrent (or every integer is
visited infinitely often by at least one of the two walkers) then both walkers are recurrent. -/
theorem labelExchange_bothRec (h : IsMultiWalkerERRW W x₀ X P) (hK : 2 ≤ K) :
    let i₀ : Fin K := ⟨0, by omega⟩
    let i₁ : Fin K := ⟨1, by omega⟩
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₀ i₁ →
      (((ω ∈ IsRecurrentWalker X i₀ ∨ ω ∈ IsRecurrentWalker X i₁) →
          ω ∈ IsRecurrentWalker X i₀ ∧ ω ∈ IsRecurrentWalker X i₁) ∧
       ((∀ z : ℤ, {n : ℕ | X i₀ n ω = z}.Infinite ∨ {n : ℕ | X i₁ n ω = z}.Infinite) →
          ω ∈ IsRecurrentWalker X i₀ ∧ ω ∈ IsRecurrentWalker X i₁)) := by
  filter_upwards [h.labelExchange_bothRec_pair ⟨0, by omega⟩ ⟨1, by omega⟩,
    h.labelExchange_bothRec_forall_pair ⟨0, by omega⟩ ⟨1, by omega⟩] with ω h1 h2 hmeet
  exact ⟨h1 hmeet, h2 hmeet⟩

/-- Combined label-exchange lemma for the first two walkers in a system of `K ≥ 2` walkers:
on the event that walkers `0` and `1` meet infinitely often, almost surely (i) infinite range
propagates between them, (ii) visiting any integer infinitely often propagates between them, and
(iii) recurrence propagates between them. -/
theorem labelExchange (h : IsMultiWalkerERRW W x₀ X P) (hK : 2 ≤ K) :
    let i₀ : Fin K := ⟨0, by omega⟩
    let i₁ : Fin K := ⟨1, by omega⟩
    ∀ᵐ ω ∂P, ω ∈ MeetInfinitelyOften X i₀ i₁ →
      (((ω ∉ HasFiniteRangeWalker X i₀ ∨ ω ∉ HasFiniteRangeWalker X i₁) →
          ω ∉ HasFiniteRangeWalker X i₀ ∧ ω ∉ HasFiniteRangeWalker X i₁) ∧
       (∀ z : ℤ, ({n : ℕ | X i₀ n ω = z}.Infinite ∨ {n : ℕ | X i₁ n ω = z}.Infinite) →
          {n : ℕ | X i₀ n ω = z}.Infinite ∧ {n : ℕ | X i₁ n ω = z}.Infinite) ∧
       ((ω ∈ IsRecurrentWalker X i₀ ∨ ω ∈ IsRecurrentWalker X i₁) →
          ω ∈ IsRecurrentWalker X i₀ ∧ ω ∈ IsRecurrentWalker X i₁)) :=
  h.labelExchange_pair ⟨0, by omega⟩ ⟨1, by omega⟩

end IsMultiWalkerERRW

end Papers.arxiv_2311_08796

end
