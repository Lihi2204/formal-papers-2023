module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Eguchi, Fukuhito Ooshita, Michiko
   Inoue, Sébastien Tixeuil, "Meeting Times of Non-atomic Random Walks", arXiv:2305.11590 (v1),
   https://arxiv.org/abs/2305.11590. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11590.Defs
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import TauCeti.Probability.Kernel.ClosedClass.Basic

/-!
# Impossibility of Meeting Restricted to Original Vertices

This module formalizes Section 3 (`sec:impposibility`, lines 153--167) of Ryota Eguchi, Fukuhito
Ooshita, Michiko Inoue, and Sébastien Tixeuil, *Meeting Times of Non-atomic Random Walks*
(`arXiv:2305.11590v1`):

* `avoidOrigMeetingStrategy`: the deterministic adversarial scheduler strategy that activates the
  agent at an original vertex `v` whenever the other agent occupies an incoming intermediate state
  `s_{uv}` (`d.toProd.2 = v`), and activates the first agent otherwise.
* `isDeterministic_avoidOrigMeetingStrategy`: proof that `avoidOrigMeetingStrategy` is a
  deterministic strategy (`S(c) ∈ {0, 1}`).
* `twoAgentKernel_avoidOrigMeeting_apply_singleton_eq_zero` and `isClosedSet_not_isOrigMeeting`:
  one-step closedness of the complement of original-vertex meeting configurations under
  `twoAgentKernel G (avoidOrigMeetingStrategy G)`.
* `impossibility_orig_vertex_meeting`, `impossibility_orig_vertex_meeting_of_ne`,
  `theorem_impossibility`, and `theorem_impossibility_of_ne`: Theorem 1 of Section 3, showing that
  if meetings are restricted to original vertices (`V × V` diagonal) on a connected nontrivial
  finite graph `G`, there exists a deterministic adversarial strategy under which the two agents
  almost surely never meet at an original vertex at any round `n : ℕ` and the expected
  original-vertex hitting time is `⊤`.
* `IsTwoFair`, `twoFairAlternatingSchedule`, `twoFairAlternating_isTwoFair`,
  `IsScheduledTrajectory`, and `impossibility_orig_vertex_meeting_twoFair`: the Section 3 remark
  showing that restricting the scheduler to be `2`-fair does not enable original-vertex meeting.
* `nonvacuity_impossibility_completeGraph_two`: standing-hypothesis non-vacuity witness on `K₂`.

## Source correspondence

* `arxiv.tex`, Section 3 (`sec:impposibility`, lines 153--167).
-/

public section

namespace Papers.arxiv_2305_11590

open ProbabilityTheory MeasureTheory ENNReal TauCeti.Probability

section Strategy

private noncomputable def avoidOrigMeetingProb {V : Type*} (G : SimpleGraph V)
    (c : Config G) : ℝ :=
  let _ := Classical.decEq V
  match c with
  | (Sum.inl _, Sum.inr _) => 1
  | (Sum.inr d, Sum.inl v) => if d.toProd.2 = v then 0 else 1
  | _ => 1

private lemma avoidOrigMeetingProb_mem_Icc {V : Type*} (G : SimpleGraph V) (c : Config G) :
    0 ≤ avoidOrigMeetingProb G c ∧ avoidOrigMeetingProb G c ≤ 1 := by
  rcases c with ⟨s₁, s₂⟩
  cases s₁ with
  | inl u =>
    cases s₂ with
    | inl v => simp [avoidOrigMeetingProb]
    | inr _ => simp [avoidOrigMeetingProb]
  | inr d =>
    cases s₂ with
    | inl v => simp only [avoidOrigMeetingProb]; split_ifs <;> norm_num
    | inr d₂ => simp [avoidOrigMeetingProb]

/-- Deterministic adversarial strategy that prevents agents from ever meeting at an original
vertex: whenever one agent is at an original vertex `v` and the other is at an incoming intermediate
state `s_{uv}` (`d.toProd.2 = v`), it activates the agent at `v` with probability `1`; in all
other configurations it activates the first agent. -/
noncomputable def avoidOrigMeetingStrategy {V : Type*} (G : SimpleGraph V) : Strategy G :=
  ⟨avoidOrigMeetingProb G, avoidOrigMeetingProb_mem_Icc G⟩

@[simp]
theorem avoidOrigMeetingStrategy_apply_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (avoidOrigMeetingStrategy G).1 (Sum.inl u, Sum.inl v) = 1 := by
  simp [avoidOrigMeetingStrategy, avoidOrigMeetingProb]

@[simp]
theorem avoidOrigMeetingStrategy_apply_inl_inr {V : Type*} (G : SimpleGraph V) (v : V)
    (d : G.Dart) :
    (avoidOrigMeetingStrategy G).1 (Sum.inl v, Sum.inr d) = 1 := by
  simp [avoidOrigMeetingStrategy, avoidOrigMeetingProb]

@[simp]
theorem avoidOrigMeetingStrategy_apply_inr_inl_of_eq {V : Type*} (G : SimpleGraph V)
    (d : G.Dart) {v : V} (hv : d.toProd.2 = v) :
    (avoidOrigMeetingStrategy G).1 (Sum.inr d, Sum.inl v) = 0 := by
  classical
  simp [avoidOrigMeetingStrategy, avoidOrigMeetingProb, hv]

@[simp]
theorem avoidOrigMeetingStrategy_apply_inr_inl_of_ne {V : Type*} (G : SimpleGraph V)
    (d : G.Dart) {v : V} (hv : d.toProd.2 ≠ v) :
    (avoidOrigMeetingStrategy G).1 (Sum.inr d, Sum.inl v) = 1 := by
  classical
  simp [avoidOrigMeetingStrategy, avoidOrigMeetingProb, hv]

@[simp]
theorem avoidOrigMeetingStrategy_apply_inr_inr {V : Type*} (G : SimpleGraph V)
    (d₁ d₂ : G.Dart) :
    (avoidOrigMeetingStrategy G).1 (Sum.inr d₁, Sum.inr d₂) = 1 := by
  simp [avoidOrigMeetingStrategy, avoidOrigMeetingProb]

/-- `avoidOrigMeetingStrategy` is a deterministic adversarial scheduler strategy. -/
theorem isDeterministic_avoidOrigMeetingStrategy {V : Type*} (G : SimpleGraph V) :
    IsDeterministic G (avoidOrigMeetingStrategy G) := by
  intro c
  rcases c with ⟨s₁, s₂⟩
  cases s₁ with
  | inl u =>
    cases s₂ with
    | inl v => exact Or.inr (avoidOrigMeetingStrategy_apply_inl_inl G u v)
    | inr d => exact Or.inr (avoidOrigMeetingStrategy_apply_inl_inr G u d)
  | inr d =>
    cases s₂ with
    | inl v =>
      by_cases hdv : d.toProd.2 = v
      · exact Or.inl (avoidOrigMeetingStrategy_apply_inr_inl_of_eq G d hdv)
      · exact Or.inr (avoidOrigMeetingStrategy_apply_inr_inl_of_ne G d hdv)
    | inr d₂ => exact Or.inr (avoidOrigMeetingStrategy_apply_inr_inr G d d₂)

end Strategy

section Impossibility

/-- Discrete measurable space on graph darts. -/
local instance instMeasurableSpaceDartImpossibility {V : Type*} {G : SimpleGraph V} :
    MeasurableSpace G.Dart := ⊤

local instance instMeasurableSingletonClassDartImpossibility {V : Type*} {G : SimpleGraph V} :
    MeasurableSingletonClass G.Dart := ⟨fun _ ↦ trivial⟩

local instance instMeasurableSingletonClassWalkStateImpossibility {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} :
    MeasurableSingletonClass (WalkState G) := by
  refine ⟨fun s ↦ ?_⟩
  cases s with
  | inl v =>
    have h : ({Sum.inl v} : Set (WalkState G)) = Sum.inl '' ({v} : Set V) := by simp
    rw [h]
    exact MeasurableSet.inl_image (measurableSet_singleton v)
  | inr d =>
    have h : ({Sum.inr d} : Set (WalkState G)) = Sum.inr '' ({d} : Set G.Dart) := by simp
    rw [h]
    exact MeasurableSet.inr_image (measurableSet_singleton d)

local instance instMeasurableSingletonClassConfigImpossibility {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} :
    MeasurableSingletonClass (Config G) := by
  refine ⟨fun c ↦ ?_⟩
  have h : ({c} : Set (Config G)) = ({c.1} : Set (WalkState G)) ×ˢ ({c.2} : Set (WalkState G)) :=
    Set.singleton_prod_singleton.symm
  rw [h]
  exact (measurableSet_singleton c.1).prod (measurableSet_singleton c.2)

local instance instCountableDartImpossibility {V : Type*} [Countable V] {G : SimpleGraph V} :
    Countable G.Dart :=
  Function.Injective.countable SimpleGraph.Dart.toProd_injective

private lemma stepPMF_inl_apply_inl_eq_zero {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) :
    stepPMF G (Sum.inl u) (Sum.inl v) = 0 := by
  have hdeg : 0 < stateDegree G (Sum.inl u) :=
    lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG (Sum.inl u))
  rw [← nonAtomicWalkKernel_apply_singleton,
    nonAtomicWalkKernel_apply_singleton_of_pos G hdeg (Sum.inl v)]
  have hnotmem : (Sum.inl v : WalkState G) ∉ adjacentStates G (Sum.inl u) := by
    rw [mem_adjacentStates_inl_iff]
    rintro ⟨d, _, h⟩
    cases h
  split_ifs with h
  · exact absurd h hnotmem
  · rfl

private lemma stepPMF_inr_apply_inl_eq_zero {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (d : G.Dart) {v : V}
    (hdv : d.toProd.2 ≠ v) :
    stepPMF G (Sum.inr d) (Sum.inl v) = 0 := by
  rw [← nonAtomicWalkKernel_apply_singleton, nonAtomicWalkKernel_inr_apply_singleton]
  split_ifs with h
  · simp at h
    exact absurd h.symm hdv
  · rfl

/-- One-step transition probability from any non-original-meeting configuration `c` to any
original-vertex meeting configuration `c'` vanishes under `avoidOrigMeetingStrategy`. -/
theorem twoAgentKernel_avoidOrigMeeting_apply_singleton_eq_zero {V : Type*} [Fintype V]
    [Nontrivial V] [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    (hG : G.Connected) {c c' : Config G} (hc : ¬ IsOrigMeeting G c) (hc' : IsOrigMeeting G c') :
    twoAgentKernel G (avoidOrigMeetingStrategy G) c {c'} = 0 := by
  obtain ⟨v, rfl⟩ := hc'
  rw [twoAgentKernel_apply_singleton_eq]
  rcases c with ⟨s₁, s₂⟩
  cases s₁ with
  | inl x =>
    cases s₂ with
    | inl y =>
      have h1 :
          (@ite ℝ≥0∞ ((Sum.inl v : WalkState G) = Sum.inl y) (Classical.propDecidable _)
            (stepPMF G (Sum.inl x) (Sum.inl v)) 0) = 0 := by
        split_ifs with h
        · exact stepPMF_inl_apply_inl_eq_zero hG x v
        · rfl
      have h2 :
          (@ite ℝ≥0∞ ((Sum.inl v : WalkState G) = Sum.inl x) (Classical.propDecidable _)
            (stepPMF G (Sum.inl y) (Sum.inl v)) 0) = 0 := by
        split_ifs with h
        · exact stepPMF_inl_apply_inl_eq_zero hG y v
        · rfl
      rw [h1, h2]
      simp
    | inr d =>
      simp [avoidOrigMeetingStrategy_apply_inl_inr]
  | inr d =>
    cases s₂ with
    | inl x =>
      have h2 :
          (@ite ℝ≥0∞ ((Sum.inl v : WalkState G) = Sum.inr d) (Classical.propDecidable _)
            (stepPMF G (Sum.inl x) (Sum.inl v)) 0) = 0 := by
        simp only [reduceCtorEq, ↓reduceIte]
      rw [h2, mul_zero, add_zero]
      by_cases hdx : d.toProd.2 = x
      · rw [avoidOrigMeetingStrategy_apply_inr_inl_of_eq G d hdx, ENNReal.ofReal_zero, zero_mul]
      · rw [avoidOrigMeetingStrategy_apply_inr_inl_of_ne G d hdx, ENNReal.ofReal_one, one_mul]
        split_ifs with h
        · injection h with hxv
          exact stepPMF_inr_apply_inl_eq_zero G d (hxv ▸ hdx)
        · rfl
    | inr d₂ =>
      have h1 :
          (@ite ℝ≥0∞ ((Sum.inl v : WalkState G) = Sum.inr d₂) (Classical.propDecidable _)
            (stepPMF G (Sum.inr d) (Sum.inl v)) 0) = 0 := by
        simp only [reduceCtorEq, ↓reduceIte]
      have h2 :
          (@ite ℝ≥0∞ ((Sum.inl v : WalkState G) = Sum.inr d) (Classical.propDecidable _)
            (stepPMF G (Sum.inr d₂) (Sum.inl v)) 0) = 0 := by
        simp only [reduceCtorEq, ↓reduceIte]
      rw [h1, h2]
      simp

/-- The set of non-original-meeting configurations `{c : Config G | ¬ IsOrigMeeting G c}` is
closed under `twoAgentKernel G (avoidOrigMeetingStrategy G)`. -/
theorem isClosedSet_not_isOrigMeeting {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) :
    (twoAgentKernel G (avoidOrigMeetingStrategy G)).IsClosedSet
      {c : Config G | ¬ IsOrigMeeting G c} := by
  rw [ProbabilityTheory.Kernel.isClosedSet_def]
  intro c hc
  have hcompl :
      ({c' : Config G | ¬ IsOrigMeeting G c'})ᶜ = {c' : Config G | IsOrigMeeting G c'} :=
    compl_compl {c' : Config G | IsOrigMeeting G c'}
  rw [hcompl, ← Set.biUnion_of_singleton {c' : Config G | IsOrigMeeting G c'},
    measure_biUnion_null_iff (Set.to_countable _)]
  intro c' hc'
  exact twoAgentKernel_avoidOrigMeeting_apply_singleton_eq_zero hG hc hc'

/-- Starting from any configuration `c₀` that is not an original-vertex meeting, almost surely
under `avoidOrigMeetingStrategy` the agents never occupy the same original vertex at any round
`n : ℕ`. -/
theorem ae_not_isOrigMeeting_avoidOrigMeetingStrategy {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {c₀ : Config G} (hc₀ : ¬ IsOrigMeeting G c₀) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac c₀) (twoAgentKernel G (avoidOrigMeetingStrategy G)),
      ∀ n : ℕ, ¬ IsOrigMeeting G (ω n) := by
  rw [ae_all_iff]
  intro n
  let κ := twoAgentKernel G (avoidOrigMeetingStrategy G)
  let s : Set (Config G) := {c : Config G | ¬ IsOrigMeeting G c}
  have hs : MeasurableSet s := (Set.to_countable s).measurableSet
  have hpow : (κ ^ n) c₀ sᶜ = 0 :=
    ProbabilityTheory.Kernel.pow_apply_compl_eq_zero κ hs (isClosedSet_not_isOrigMeeting hG) n hc₀
  have hmap :
      markovChainLaw (Measure.dirac c₀) κ {ω | ¬ ¬ IsOrigMeeting G (ω n)} =
        ((markovChainLaw (Measure.dirac c₀) κ).map (fun ω : ℕ → Config G ↦ ω n)) sᶜ := by
    rw [Measure.map_apply (measurable_pi_apply n) hs.compl]
    rfl
  rw [ae_iff, hmap, Measure.markovChainLaw_map_eval (ν := Measure.dirac c₀) (κ := κ) n,
    Measure.bind_apply hs.compl (κ ^ n).aemeasurable, lintegral_dirac, hpow]

/-- Under `avoidOrigMeetingStrategy`, the expected hitting time of
`{c : Config G | IsOrigMeeting G c}` starting from any non-original-meeting configuration `c₀` is
`⊤`. -/
theorem meanSetHittingTime_isOrigMeeting_avoidOrigMeetingStrategy {V : Type*} [Fintype V]
    [Nontrivial V] [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    (hG : G.Connected) {c₀ : Config G} (hc₀ : ¬ IsOrigMeeting G c₀) :
    (twoAgentKernel G (avoidOrigMeetingStrategy G)).meanSetHittingTime
      {c : Config G | IsOrigMeeting G c} c₀ = ⊤ := by
  rw [ProbabilityTheory.Kernel.meanSetHittingTime_def]
  have hae :
      (fun ω : ℕ → Config G ↦
        ENat.toENNReal
          (hittingAfter (fun n ω ↦ ω n) {c : Config G | IsOrigMeeting G c} 0 ω)) =ᵐ[
        markovChainLaw (Measure.dirac c₀) (twoAgentKernel G (avoidOrigMeetingStrategy G))]
      fun _ ↦ (⊤ : ℝ≥0∞) := by
    filter_upwards [ae_not_isOrigMeeting_avoidOrigMeetingStrategy hG hc₀] with ω hω
    have hhit : hittingAfter (fun n ω ↦ ω n) {c : Config G | IsOrigMeeting G c} 0 ω = ⊤ := by
      classical
      rw [MeasureTheory.hittingAfter_def]
      dsimp only
      split_ifs with h
      · rcases h with ⟨j, _, hj⟩
        exact absurd hj (hω j)
      · rfl
    rw [hhit]
    exact ENat.toENNReal_top
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Impossibility of meeting restricted to original vertices (Section 3, `sec:impposibility`):
for any connected nontrivial finite graph `G` and any non-original-meeting initial configuration
`c₀`, under `avoidOrigMeetingStrategy` the agents almost surely never meet at an original vertex
at any round `n : ℕ`, and the expected original-vertex hitting time is `⊤`. -/
theorem impossibility_orig_vertex_meeting {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {c₀ : Config G} (hc₀ : ¬ IsOrigMeeting G c₀) :
    (∀ᵐ ω ∂markovChainLaw (Measure.dirac c₀) (twoAgentKernel G (avoidOrigMeetingStrategy G)),
      ∀ n : ℕ, ¬ IsOrigMeeting G (ω n)) ∧
    (twoAgentKernel G (avoidOrigMeetingStrategy G)).meanSetHittingTime
      {c : Config G | IsOrigMeeting G c} c₀ = ⊤ :=
  ⟨ae_not_isOrigMeeting_avoidOrigMeetingStrategy hG hc₀,
   meanSetHittingTime_isOrigMeeting_avoidOrigMeetingStrategy hG hc₀⟩

/-- Specialization of `impossibility_orig_vertex_meeting` to distinct initial original vertices
`x ≠ y`. -/
theorem impossibility_orig_vertex_meeting_of_ne {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {x y : V} (hxy : x ≠ y) :
    (∀ᵐ ω ∂markovChainLaw (Measure.dirac (Sum.inl x, Sum.inl y))
        (twoAgentKernel G (avoidOrigMeetingStrategy G)),
      ∀ n : ℕ, ¬ IsOrigMeeting G (ω n)) ∧
    (twoAgentKernel G (avoidOrigMeetingStrategy G)).meanSetHittingTime
      {c : Config G | IsOrigMeeting G c} (Sum.inl x, Sum.inl y) = ⊤ :=
  impossibility_orig_vertex_meeting hG (by simp [hxy])

/-- Existential formulation of Theorem 1 (Section 3, `sec:impposibility`): on any connected
nontrivial finite graph `G`, there exists a deterministic adversarial scheduler strategy `S` such
that starting from any non-original-meeting configuration `c₀`, the agents almost surely never
meet at an original vertex and the expected original-vertex hitting time is `⊤`. -/
theorem theorem_impossibility {V : Type*} [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ S : Strategy G, IsDeterministic G S ∧
      ∀ ⦃c₀ : Config G⦄, ¬ IsOrigMeeting G c₀ →
        (∀ᵐ ω ∂markovChainLaw (Measure.dirac c₀) (twoAgentKernel G S),
          ∀ n : ℕ, ¬ IsOrigMeeting G (ω n)) ∧
        (twoAgentKernel G S).meanSetHittingTime {c : Config G | IsOrigMeeting G c} c₀ = ⊤ :=
  ⟨avoidOrigMeetingStrategy G, isDeterministic_avoidOrigMeetingStrategy G,
   fun _ hc₀ ↦ impossibility_orig_vertex_meeting hG hc₀⟩

/-- Existential formulation of Theorem 1 specialized to distinct initial original vertices
`x ≠ y`. -/
theorem theorem_impossibility_of_ne {V : Type*} [Fintype V] [Nontrivial V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {x y : V} (hxy : x ≠ y) :
    ∃ S : Strategy G, IsDeterministic G S ∧
      (∀ᵐ ω ∂markovChainLaw (Measure.dirac (Sum.inl x, Sum.inl y)) (twoAgentKernel G S),
        ∀ n : ℕ, ¬ IsOrigMeeting G (ω n)) ∧
      (twoAgentKernel G S).meanSetHittingTime
        {c : Config G | IsOrigMeeting G c} (Sum.inl x, Sum.inl y) = ⊤ :=
  ⟨avoidOrigMeetingStrategy G, isDeterministic_avoidOrigMeetingStrategy G,
   impossibility_orig_vertex_meeting_of_ne hG hxy⟩

end Impossibility

section TwoFair

/-- A deterministic activation schedule `sched : ℕ → Bool` is `2`-fair (Section 3,
`sec:impposibility`) if both agents (`true` and `false`) are selected infinitely often, and
between any two consecutive selections of an agent the other agent is selected at most twice. -/
@[expose] def IsTwoFair (sched : ℕ → Bool) : Prop :=
  (∀ N : ℕ, ∃ n ≥ N, sched n = true) ∧
  (∀ N : ℕ, ∃ n ≥ N, sched n = false) ∧
  ∀ (b : Bool) (i j : ℕ), i < j → sched i = b → sched j = b →
    (∀ k ∈ Finset.Ioo i j, sched k = !b) → (Finset.Ioo i j).card ≤ 2

/-- Explicit `2`-fair alternating schedule from Section 3 (`sec:impposibility`): activates agent `1`
(`true`) at round `0`, agent `2` (`false`) at round `1`, and thereafter alternates between two
consecutive activations of agent `1` and two consecutive activations of agent `2`. -/
@[expose] def twoFairAlternatingSchedule : ℕ → Bool
  | 0 => true
  | 1 => false
  | n + 2 => decide ((n / 2) % 2 = 0)

private lemma twoFairAlternatingSchedule_four_mul_add_two (k : ℕ) :
    twoFairAlternatingSchedule (4 * k + 2) = true := by
  simp only [twoFairAlternatingSchedule, decide_eq_true_eq]
  omega

private lemma twoFairAlternatingSchedule_four_mul_add_three (k : ℕ) :
    twoFairAlternatingSchedule (4 * k + 3) = true := by
  simp only [twoFairAlternatingSchedule, decide_eq_true_eq]
  omega

private lemma twoFairAlternatingSchedule_four_mul_add_four (k : ℕ) :
    twoFairAlternatingSchedule (4 * k + 4) = false := by
  have h : 4 * k + 4 = (4 * k + 2) + 2 := by omega
  rw [h]
  simp only [twoFairAlternatingSchedule, decide_eq_false_iff_not]
  omega

private lemma twoFairAlternatingSchedule_four_mul_add_five (k : ℕ) :
    twoFairAlternatingSchedule (4 * k + 5) = false := by
  have h : 4 * k + 5 = (4 * k + 3) + 2 := by omega
  rw [h]
  simp only [twoFairAlternatingSchedule, decide_eq_false_iff_not]
  omega

private lemma twoFairAlternatingSchedule_not_three_eq (i : ℕ) (b : Bool)
    (h1 : twoFairAlternatingSchedule (i + 1) = b)
    (h2 : twoFairAlternatingSchedule (i + 2) = b)
    (h3 : twoFairAlternatingSchedule (i + 3) = b) : False := by
  rcases i with _ | _ | i <;> cases b <;>
    simp [twoFairAlternatingSchedule] at h1 h2 h3 <;> omega

/-- `twoFairAlternatingSchedule` satisfies the `2`-fairness condition. -/
theorem twoFairAlternating_isTwoFair : IsTwoFair twoFairAlternatingSchedule := by
  refine ⟨?_, ?_, ?_⟩
  · intro N
    refine ⟨4 * N + 2, by omega, twoFairAlternatingSchedule_four_mul_add_two N⟩
  · intro N
    refine ⟨4 * N + 4, by omega, twoFairAlternatingSchedule_four_mul_add_four N⟩
  · intro b i j _ _ _ hmid
    by_cases hij : j ≤ i + 3
    · rw [Nat.card_Ioo]
      omega
    · have hi1 : i + 1 ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      have hi2 : i + 2 ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      have hi3 : i + 3 ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      exact False.elim (twoFairAlternatingSchedule_not_three_eq i (!b)
        (hmid (i + 1) hi1) (hmid (i + 2) hi2) (hmid (i + 3) hi3))

/-- A configuration sequence `ω : ℕ → Config G` is a valid execution trajectory under a
deterministic schedule `sched : ℕ → Bool` if at every round `n`, the agent selected by `sched n`
moves to an adjacent state in `adjacentStates` while the other agent remains stationary. -/
@[expose] def IsScheduledTrajectory {V : Type*} [Fintype V] (G : SimpleGraph V)
    (sched : ℕ → Bool) (ω : ℕ → Config G) : Prop :=
  ∀ n : ℕ,
    (sched n = true → (ω (n + 1)).2 = (ω n).2 ∧ (ω (n + 1)).1 ∈ adjacentStates G (ω n).1) ∧
    (sched n = false → (ω (n + 1)).1 = (ω n).1 ∧ (ω (n + 1)).2 ∈ adjacentStates G (ω n).2)

private lemma twoFairAlternating_step_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x y : V} {ω : ℕ → Config G} (h0 : ω 0 = (Sum.inl x, Sum.inl y))
    (hrun : IsScheduledTrajectory G twoFairAlternatingSchedule ω) :
    ∃ d₁ : G.Dart, ω 1 = (Sum.inr d₁, Sum.inl y) := by
  obtain ⟨h2, h1⟩ := (hrun 0).1 rfl
  rw [h0] at h1 h2
  obtain ⟨d₁, _, hd₁⟩ := (mem_adjacentStates_inl_iff G x (ω 1).1).mp h1
  exact ⟨d₁, Prod.ext hd₁ h2⟩

private lemma twoFairAlternating_step_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x y : V} {ω : ℕ → Config G} (h0 : ω 0 = (Sum.inl x, Sum.inl y))
    (hrun : IsScheduledTrajectory G twoFairAlternatingSchedule ω) :
    ∃ d₁ d₂ : G.Dart, ω 2 = (Sum.inr d₁, Sum.inr d₂) := by
  obtain ⟨d₁, h1⟩ := twoFairAlternating_step_one G h0 hrun
  obtain ⟨ha, hb⟩ := (hrun 1).2 rfl
  rw [h1] at ha hb
  obtain ⟨d₂, _, hd₂⟩ := (mem_adjacentStates_inl_iff G y (ω 2).2).mp hb
  exact ⟨d₁, d₂, Prod.ext ha hd₂⟩

private lemma twoFairAlternating_four_step {V : Type*} [Fintype V] (G : SimpleGraph V)
    {ω : ℕ → Config G} (hrun : IsScheduledTrajectory G twoFairAlternatingSchedule ω)
    (k : ℕ) {d₁ d₂ : G.Dart} (hk : ω (4 * k + 2) = (Sum.inr d₁, Sum.inr d₂)) :
    (ω (4 * k + 3) = (Sum.inl d₁.toProd.2, Sum.inr d₂)) ∧
    ∃ d₁' : G.Dart, ω (4 * k + 4) = (Sum.inr d₁', Sum.inr d₂) ∧
      ω (4 * k + 5) = (Sum.inr d₁', Sum.inl d₂.toProd.2) ∧
      ∃ d₂' : G.Dart, ω (4 * k + 6) = (Sum.inr d₁', Sum.inr d₂') := by
  obtain ⟨ha3, hb3⟩ := (hrun (4 * k + 2)).1 (twoFairAlternatingSchedule_four_mul_add_two k)
  rw [hk] at ha3 hb3
  dsimp only at ha3 hb3
  rw [mem_adjacentStates_inr_iff] at hb3
  have h3 : ω (4 * k + 3) = (Sum.inl d₁.toProd.2, Sum.inr d₂) := Prod.ext hb3 ha3
  obtain ⟨ha4, hb4⟩ := (hrun (4 * k + 3)).1 (twoFairAlternatingSchedule_four_mul_add_three k)
  rw [h3] at ha4 hb4
  dsimp only at ha4 hb4
  obtain ⟨d₁', _, hd₁'⟩ := (mem_adjacentStates_inl_iff G d₁.toProd.2 (ω (4 * k + 4)).1).mp hb4
  have h4 : ω (4 * k + 4) = (Sum.inr d₁', Sum.inr d₂) := Prod.ext hd₁' ha4
  obtain ⟨ha5, hb5⟩ := (hrun (4 * k + 4)).2 (twoFairAlternatingSchedule_four_mul_add_four k)
  rw [h4] at ha5 hb5
  dsimp only at ha5 hb5
  rw [mem_adjacentStates_inr_iff] at hb5
  have h5 : ω (4 * k + 5) = (Sum.inr d₁', Sum.inl d₂.toProd.2) := Prod.ext ha5 hb5
  obtain ⟨ha6, hb6⟩ := (hrun (4 * k + 5)).2 (twoFairAlternatingSchedule_four_mul_add_five k)
  rw [h5] at ha6 hb6
  dsimp only at ha6 hb6
  obtain ⟨d₂', _, hd₂'⟩ := (mem_adjacentStates_inl_iff G d₂.toProd.2 (ω (4 * k + 6)).2).mp hb6
  exact ⟨h3, d₁', h4, h5, d₂', Prod.ext ha6 hd₂'⟩

private lemma twoFairAlternating_both_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x y : V} {ω : ℕ → Config G} (h0 : ω 0 = (Sum.inl x, Sum.inl y))
    (hrun : IsScheduledTrajectory G twoFairAlternatingSchedule ω) (k : ℕ) :
    ∃ d₁ d₂ : G.Dart, ω (4 * k + 2) = (Sum.inr d₁, Sum.inr d₂) := by
  induction k with
  | zero => exact twoFairAlternating_step_two G h0 hrun
  | succ k ih =>
    obtain ⟨d₁, d₂, hk⟩ := ih
    obtain ⟨_, d₁', _, _, d₂', h6⟩ := twoFairAlternating_four_step G hrun k hk
    have hidx : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
    rw [hidx]
    exact ⟨d₁', d₂', h6⟩

/-- Impossibility remark for `2`-fair schedulers (Section 3, `sec:impposibility`): under the
`2`-fair alternating schedule `twoFairAlternatingSchedule`, any valid execution starting from
distinct original vertices `(x, y)` keeps at least one agent on an intermediate state at every
positive round, so the two agents never meet at an original vertex. -/
theorem impossibility_orig_vertex_meeting_twoFair {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x y : V} (hxy : x ≠ y) {ω : ℕ → Config G} (h0 : ω 0 = (Sum.inl x, Sum.inl y))
    (hrun : IsScheduledTrajectory G twoFairAlternatingSchedule ω) (n : ℕ) :
    ¬ IsOrigMeeting G (ω n) := by
  rcases n with _ | _ | m
  · rw [h0]
    simp [hxy]
  · obtain ⟨d₁, h1⟩ := twoFairAlternating_step_one G h0 hrun
    rw [h1]
    simp
  · obtain ⟨d₁, d₂, hk⟩ := twoFairAlternating_both_inr G h0 hrun (m / 4)
    obtain ⟨h3, d₁', h4, h5, _, _⟩ := twoFairAlternating_four_step G hrun (m / 4) hk
    have hmod : m % 4 < 4 := Nat.mod_lt m (by decide)
    have hm : m + 2 = 4 * (m / 4) + 2 + m % 4 := by omega
    rw [hm]
    rcases hr : m % 4 with _ | _ | _ | _ | r
    · rw [Nat.add_zero, hk]
      simp
    · have hidx : 4 * (m / 4) + 2 + 1 = 4 * (m / 4) + 3 := by omega
      rw [hidx, h3]
      simp
    · have hidx : 4 * (m / 4) + 2 + 2 = 4 * (m / 4) + 4 := by omega
      rw [hidx, h4]
      simp
    · have hidx : 4 * (m / 4) + 2 + 3 = 4 * (m / 4) + 5 := by omega
      rw [hidx, h5]
      simp
    · omega

end TwoFair

section NonVacuity

/-- Discrete measurable space on graph darts for the non-vacuity witness. -/
local instance instMeasurableSpaceDartNonVacuity {V : Type*} {G : SimpleGraph V} :
    MeasurableSpace G.Dart := ⊤

/-- Non-vacuity witness for the impossibility results: on the complete graph `K₂` (`⊤` on
`Fin 2`) with distinct initial vertices `0 ≠ 1`, all hypotheses of
`impossibility_orig_vertex_meeting_of_ne` are satisfied and the conclusion holds. -/
theorem nonvacuity_impossibility_completeGraph_two :
    (∀ᵐ ω ∂markovChainLaw (Measure.dirac (Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)))
        (twoAgentKernel (⊤ : SimpleGraph (Fin 2))
          (avoidOrigMeetingStrategy (⊤ : SimpleGraph (Fin 2)))),
      ∀ n : ℕ, ¬ IsOrigMeeting (⊤ : SimpleGraph (Fin 2)) (ω n)) ∧
    (twoAgentKernel (⊤ : SimpleGraph (Fin 2))
      (avoidOrigMeetingStrategy (⊤ : SimpleGraph (Fin 2)))).meanSetHittingTime
      {c : Config (⊤ : SimpleGraph (Fin 2)) |
        IsOrigMeeting (⊤ : SimpleGraph (Fin 2)) c}
      (Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)) = ⊤ :=
  impossibility_orig_vertex_meeting_of_ne SimpleGraph.connected_top
    (by decide : (0 : Fin 2) ≠ 1)

/-- Explicit `2`-fair scheduled trajectory on `K₂` starting from distinct vertices `(0, 1)`. -/
@[expose] def twoFairWitnessTrajK2 : ℕ → Config (⊤ : SimpleGraph (Fin 2))
  | 0 => (Sum.inl 0, Sum.inl 1)
  | 1 => (Sum.inr ⟨(0, 1), by decide⟩, Sum.inl 1)
  | n + 2 =>
      match n % 8 with
      | 0 => (Sum.inr ⟨(0, 1), by decide⟩, Sum.inr ⟨(1, 0), by decide⟩)
      | 1 => (Sum.inl 1, Sum.inr ⟨(1, 0), by decide⟩)
      | 2 => (Sum.inr ⟨(1, 0), by decide⟩, Sum.inr ⟨(1, 0), by decide⟩)
      | 3 => (Sum.inr ⟨(1, 0), by decide⟩, Sum.inl 0)
      | 4 => (Sum.inr ⟨(1, 0), by decide⟩, Sum.inr ⟨(0, 1), by decide⟩)
      | 5 => (Sum.inl 0, Sum.inr ⟨(0, 1), by decide⟩)
      | 6 => (Sum.inr ⟨(0, 1), by decide⟩, Sum.inr ⟨(0, 1), by decide⟩)
      | _ => (Sum.inr ⟨(0, 1), by decide⟩, Sum.inl 1)

/-- Proof that `twoFairWitnessTrajK2` is a valid scheduled trajectory under
`twoFairAlternatingSchedule`. -/
theorem twoFairWitnessTrajK2_isScheduled :
    IsScheduledTrajectory (⊤ : SimpleGraph (Fin 2))
      twoFairAlternatingSchedule twoFairWitnessTrajK2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  let d01 : G.Dart := ⟨(0, 1), by decide⟩
  let d10 : G.Dart := ⟨(1, 0), by decide⟩
  have h01 : (Sum.inr d01 : WalkState G) ∈ adjacentStates G (Sum.inl 0) :=
    (mem_adjacentStates_inl_iff G 0 (Sum.inr d01)).mpr ⟨d01, rfl, rfl⟩
  have h10 : (Sum.inr d10 : WalkState G) ∈ adjacentStates G (Sum.inl 1) :=
    (mem_adjacentStates_inl_iff G 1 (Sum.inr d10)).mpr ⟨d10, rfl, rfl⟩
  have h1 : (Sum.inl 1 : WalkState G) ∈ adjacentStates G (Sum.inr d01) :=
    (mem_adjacentStates_inr_iff G d01 (Sum.inl 1)).mpr rfl
  have h0 : (Sum.inl 0 : WalkState G) ∈ adjacentStates G (Sum.inr d10) :=
    (mem_adjacentStates_inr_iff G d10 (Sum.inl 0)).mpr rfl
  intro n
  rcases n with _ | _ | m
  · constructor
    · intro _; exact ⟨rfl, h01⟩
    · intro h; simp [twoFairAlternatingSchedule] at h
  · constructor
    · intro h; simp [twoFairAlternatingSchedule] at h
    · intro _; exact ⟨rfl, h10⟩
  · have hsucc : (m + 2) + 1 = (m + 1) + 2 := by omega
    rw [hsucc]
    simp only [twoFairAlternatingSchedule, twoFairWitnessTrajK2]
    set q := m / 8
    have hm_lt : m % 8 < 8 := Nat.mod_lt m (by decide)
    have hdiv_eq : ∀ r : ℕ, r < 8 → (8 * q + r) / 2 % 2 = r / 2 % 2 := fun r _ ↦ by omega
    have hmod_eq : ∀ r : ℕ, r < 8 → (8 * q + r) % 8 = r := fun r hr ↦ by omega
    have hmod1_eq : ∀ r : ℕ, r < 8 → (8 * q + r + 1) % 8 = (r + 1) % 8 := fun r hr ↦ by omega
    obtain ⟨r, hr_eq, hr_lt⟩ : ∃ r, m = 8 * q + r ∧ r < 8 := ⟨m % 8, by omega, hm_lt⟩
    rw [hr_eq, hdiv_eq r hr_lt, hmod_eq r hr_lt, hmod1_eq r hr_lt]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r
    all_goals try omega
    · exact ⟨fun _ ↦ ⟨rfl, h1⟩, fun h ↦ by simp at h⟩
    · exact ⟨fun _ ↦ ⟨rfl, h10⟩, fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨rfl, h0⟩⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨rfl, h01⟩⟩
    · exact ⟨fun _ ↦ ⟨rfl, h0⟩, fun h ↦ by simp at h⟩
    · exact ⟨fun _ ↦ ⟨rfl, h01⟩, fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨rfl, h1⟩⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨rfl, h10⟩⟩

/-- Non-vacuity witness for the `2`-fair impossibility result: exhibits an explicit scheduled
trajectory on `K₂` starting at `(0, 1)` and proves it never meets at an original vertex. -/
theorem nonvacuity_twoFair_completeGraph_two :
    ∃ ω : ℕ → Config (⊤ : SimpleGraph (Fin 2)),
      ω 0 = (Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)) ∧
      IsScheduledTrajectory (⊤ : SimpleGraph (Fin 2)) twoFairAlternatingSchedule ω ∧
      ∀ n : ℕ, ¬ IsOrigMeeting (⊤ : SimpleGraph (Fin 2)) (ω n) :=
  ⟨twoFairWitnessTrajK2, rfl, twoFairWitnessTrajK2_isScheduled,
    impossibility_orig_vertex_meeting_twoFair (⊤ : SimpleGraph (Fin 2))
      (by decide : (0 : Fin 2) ≠ 1) rfl twoFairWitnessTrajK2_isScheduled⟩

end NonVacuity

end Papers.arxiv_2305_11590
