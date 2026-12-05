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
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Probability.CoveringHittingTimes.TailBounds

/-!
# Destination Value and Optimal Deterministic Adversarial Strategies

This module formalizes the first part of Subsection 4.3 (`subsec:main`, lines 288--372) and
Appendix A (`apd:meeteq`, lines 426--454) of Ryota Eguchi, Fukuhito Ooshita, Michiko Inoue, and
Sébastien Tixeuil, *Meeting Times of Non-atomic Random Walks* (`arXiv:2305.11590v1`):

* `destValue`: the destination distance potential `d(s₁, s₂)` on configurations `(V ∪ S_intm)^2`.
* `strategyMeetingTime_ne_top`: finiteness of the expected meeting time `M̃_S(x, y)` under every
  strategy `S : Strategy G` on a connected nontrivial finite graph `G`.
* `strategyMeetingTimeReal_eq_one_add`: the one-step Bellman recurrence for `M̃_S(x, y)`.
* `optimalStrategy` and `lemma_optimal` (`lma:optimal`): existence of an optimal deterministic
  strategy `S*` maximizing `M̃_S(x, y)` over all randomized strategies `S`.
* `lemma_meeteq` (`lma:meeteq`): one-step neighborhood average identity when an optimal strategy
  assigns positive probability to moving the first agent.
* `proposition_averagemeet` (`prop:averagemeet`): one-step recurrence for `M̃_G(s₁, s₂)` under an
  optimal deterministic strategy `S*`.

## Source correspondence

* `arxiv.tex`, Subsection 4.3 (`subsec:main`, lines 288--372) and
  Appendix A (`apd:meeteq`, lines 426--454).
-/

public section

namespace Papers.arxiv_2305_11590

open ProbabilityTheory MeasureTheory Finset ENNReal

section DestinationValue

variable {V : Type*} (G : SimpleGraph V)

/-- Edge-subdivision offset `dist(s, g(s))`: `0` for original vertices and `1` for intermediate
states. -/
@[expose] def stateOffset : WalkState G → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

@[simp]
theorem stateOffset_inl (v : V) : stateOffset G (Sum.inl v) = 0 := rfl

@[simp]
theorem stateOffset_inr (d : G.Dart) : stateOffset G (Sum.inr d) = 1 := rfl

/-- Destination value `d(s₁, s₂) = dist(s₁, g(s₁)) + 2 * dist_G(g(s₁), g(s₂)) + dist(s₂, g(s₂))`
measuring hop distance to destination alignment in `G̃`. -/
@[expose] noncomputable def destValue (s₁ s₂ : WalkState G) : ℕ :=
  stateOffset G s₁ + 2 * G.dist (destVertex G s₁) (destVertex G s₂) + stateOffset G s₂

theorem destValue_def (s₁ s₂ : WalkState G) :
    destValue G s₁ s₂ =
      stateOffset G s₁ + 2 * G.dist (destVertex G s₁) (destVertex G s₂) + stateOffset G s₂ := rfl

theorem destValue_comm (s₁ s₂ : WalkState G) :
    destValue G s₁ s₂ = destValue G s₂ s₁ := by
  simp only [destValue_def, SimpleGraph.dist_comm]
  omega

/-- Destination value expressed directly in terms of hop distances in the subdivided graph `G̃`. -/
theorem destValue_eq_subdividedGraph_dist {G : SimpleGraph V} (hG : G.Connected)
    (s₁ s₂ : WalkState G) :
    destValue G s₁ s₂ =
      (subdividedGraph G).dist (statePos G s₁) (Sum.inl (destVertex G s₁)) +
        (subdividedGraph G).dist (Sum.inl (destVertex G s₁)) (Sum.inl (destVertex G s₂)) +
        (subdividedGraph G).dist (statePos G s₂) (Sum.inl (destVertex G s₂)) := by
  have h1 : (subdividedGraph G).dist (statePos G s₁) (Sum.inl (destVertex G s₁)) =
      stateOffset G s₁ := by
    cases s₁ with
    | inl v => simp
    | inr d => exact subdividedGraph_dist_statePos_inr d
  have h2 : (subdividedGraph G).dist (statePos G s₂) (Sum.inl (destVertex G s₂)) =
      stateOffset G s₂ := by
    cases s₂ with
    | inl v => simp
    | inr d => exact subdividedGraph_dist_statePos_inr d
  rw [destValue_def, h1, h2, subdividedGraph_dist_inl_inl hG]

/-- Destination alignment projection inequality `d(g(s₁), g(s₂)) ≤ d(s₁, s₂)`. -/
theorem destValue_ge_destVertex (s₁ s₂ : WalkState G) :
    destValue G (Sum.inl (destVertex G s₁)) (Sum.inl (destVertex G s₂)) ≤ destValue G s₁ s₂ := by
  simp only [destValue_def, stateOffset_inl, destVertex_inl]
  omega

theorem exists_adj_fst_progress [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {x y : WalkState G} (hmeet : ¬ IsMeeting G (x, y)) :
    ∃ z ∈ adjacentStates G x, IsMeeting G (z, y) ∨ destValue G z y < destValue G x y := by
  classical
  cases x with
  | inr d =>
    refine ⟨Sum.inl d.toProd.2, (mem_adjacentStates_inr_iff G d _).mpr rfl, Or.inr ?_⟩
    simp only [destValue_def, stateOffset_inl, stateOffset_inr, destVertex_inl, destVertex_inr]
    omega
  | inl v =>
    by_cases hdest : destVertex G y = v
    · cases y with
      | inl w =>
        simp only [destVertex_inl] at hdest
        exact absurd (by simp [hdest]) hmeet
      | inr d =>
        simp only [destVertex_inr] at hdest
        refine ⟨Sum.inr d.symm,
          (mem_adjacentStates_inl_iff G v (Sum.inr d.symm)).mpr ⟨d.symm, hdest, rfl⟩,
          Or.inl (Or.inr ?_)⟩
        simp
    · obtain ⟨p, hp⟩ := (hG.preconnected v (destVertex G y)).exists_walk_length_eq_dist
      cases p with
      | nil => exact absurd rfl (Ne.symm hdest)
      | @cons _ w _ hadj q =>
        let d : G.Dart := ⟨(v, w), hadj⟩
        refine ⟨Sum.inr d,
          (mem_adjacentStates_inl_iff G v (Sum.inr d)).mpr ⟨d, rfl, rfl⟩, Or.inr ?_⟩
        simp only [destValue_def, stateOffset_inl, stateOffset_inr, destVertex_inl, destVertex_inr]
        have hdist_le : G.dist w (destVertex G y) ≤ q.length := SimpleGraph.dist_le q
        simp only [SimpleGraph.Walk.length_cons] at hp
        change 1 + 2 * G.dist w (destVertex G y) + stateOffset G y <
          0 + 2 * G.dist v (destVertex G y) + stateOffset G y
        omega

theorem exists_adj_snd_progress [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {x y : WalkState G} (hmeet : ¬ IsMeeting G (x, y)) :
    ∃ w ∈ adjacentStates G y, IsMeeting G (x, w) ∨ destValue G x w < destValue G x y := by
  have hmeet' : ¬ IsMeeting G (y, x) := fun h ↦ hmeet (isMeeting_symm G h)
  obtain ⟨w, hw, hprog⟩ := exists_adj_fst_progress hG hmeet'
  refine ⟨w, hw, ?_⟩
  rcases hprog with hm | hlt
  · exact Or.inl (isMeeting_symm G hm)
  · right
    rw [destValue_comm G x w, destValue_comm G x y]
    exact hlt

end DestinationValue

section BellmanAndOptimality

attribute [local instance] instMeasurableSpaceDart instMeasurableSingletonClassDart
  instMeasurableSingletonClassWalkState instMeasurableSingletonClassConfig

private lemma measurableSet_config {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (A : Set (Config G)) : MeasurableSet A := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite (Config G) := Finite.of_fintype (Config G)
  exact (Set.toFinite A).measurableSet

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V}

private lemma exists_pos_twoAgentKernel_fst [Nontrivial V] (hG : G.Connected)
    {S : Strategy G} {x y z : WalkState G}
    (hp : 0 < S.1 (x, y)) (hz : z ∈ adjacentStates G x) :
    0 < twoAgentKernel G S (x, y) {(z, y)} := by
  classical
  rw [twoAgentKernel_apply_singleton_eq, ite_eq_left rfl]
  have hstep : 0 < stepPMF G x z := by
    rw [← nonAtomicWalkKernel_apply_singleton]
    have hdeg := one_le_stateDegree_of_connected hG x
    rw [nonAtomicWalkKernel_apply_singleton_of_pos G (lt_of_lt_of_le Nat.zero_lt_one hdeg) z,
      ite_eq_left hz]
    exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hp' : 0 < ENNReal.ofReal (S.1 (x, y)) := ENNReal.ofReal_pos.mpr hp
  exact lt_of_lt_of_le (ENNReal.mul_pos hp'.ne' hstep.ne') le_self_add

private lemma exists_pos_twoAgentKernel_snd [Nontrivial V] (hG : G.Connected)
    {S : Strategy G} {x y w : WalkState G}
    (hq : 0 < 1 - S.1 (x, y)) (hw : w ∈ adjacentStates G y) :
    0 < twoAgentKernel G S (x, y) {(x, w)} := by
  classical
  rw [twoAgentKernel_apply_singleton_eq, ite_eq_left rfl]
  have hstep : 0 < stepPMF G y w := by
    rw [← nonAtomicWalkKernel_apply_singleton]
    have hdeg := one_le_stateDegree_of_connected hG y
    rw [nonAtomicWalkKernel_apply_singleton_of_pos G (lt_of_lt_of_le Nat.zero_lt_one hdeg) w,
      ite_eq_left hw]
    exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hq' : 0 < ENNReal.ofReal (1 - S.1 (x, y)) := ENNReal.ofReal_pos.mpr hq
  exact lt_of_lt_of_le (ENNReal.mul_pos hq'.ne' hstep.ne') le_add_self

private lemma exists_pos_pow_meeting_aux [Nontrivial V] (hG : G.Connected) (S : Strategy G) :
    ∀ (k : ℕ) (c : Config G), destValue G c.1 c.2 ≤ k →
      ∃ n : ℕ, 0 < ((twoAgentKernel G S) ^ n) c {c' : Config G | IsMeeting G c'} := by
  intro k
  induction k with
  | zero =>
    intro c hk
    rcases c with ⟨x, y⟩
    dsimp only at hk
    by_cases hmeet : IsMeeting G (x, y)
    · refine ⟨0, ?_⟩
      rw [pow_zero]
      change 0 < Kernel.id (x, y) {c' : Config G | IsMeeting G c'}
      rw [Kernel.id_apply, Measure.dirac_apply_of_mem hmeet]
      exact zero_lt_one
    · obtain ⟨z, hz, hprog⟩ := exists_adj_fst_progress hG hmeet
      rcases hprog with hm | hlt
      · by_cases hp : 0 < S.1 (x, y)
        · refine ⟨1, ?_⟩
          rw [pow_one]
          exact lt_of_lt_of_le (exists_pos_twoAgentKernel_fst hG hp hz)
            (measure_mono (Set.singleton_subset_iff.mpr hm))
        · have hq : 0 < 1 - S.1 (x, y) := by linarith [(S.2 (x, y)).1]
          obtain ⟨w, hw, hprog2⟩ := exists_adj_snd_progress hG hmeet
          rcases hprog2 with hm2 | hlt2
          · refine ⟨1, ?_⟩
            rw [pow_one]
            exact lt_of_lt_of_le (exists_pos_twoAgentKernel_snd hG hq hw)
              (measure_mono (Set.singleton_subset_iff.mpr hm2))
          · exact absurd hlt2 (by omega)
      · exact absurd hlt (by omega)
  | succ k ih =>
    intro c hk
    rcases c with ⟨x, y⟩
    dsimp only at hk
    by_cases hmeet : IsMeeting G (x, y)
    · refine ⟨0, ?_⟩
      rw [pow_zero]
      change 0 < Kernel.id (x, y) {c' : Config G | IsMeeting G c'}
      rw [Kernel.id_apply, Measure.dirac_apply_of_mem hmeet]
      exact zero_lt_one
    · by_cases hp : 0 < S.1 (x, y)
      · obtain ⟨z, hz, hprog⟩ := exists_adj_fst_progress hG hmeet
        have hstep : 0 < twoAgentKernel G S (x, y) {(z, y)} :=
          exists_pos_twoAgentKernel_fst hG hp hz
        rcases hprog with hm | hlt
        · refine ⟨1, ?_⟩
          rw [pow_one]
          exact lt_of_lt_of_le hstep (measure_mono (Set.singleton_subset_iff.mpr hm))
        · obtain ⟨n, hn⟩ := ih (z, y) (by dsimp only; omega)
          refine ⟨n + 1, ?_⟩
          rw [pow_succ]
          change 0 < (((twoAgentKernel G S) ^ n) ∘ₖ twoAgentKernel G S) (x, y)
            {c' : Config G | IsMeeting G c'}
          rw [Kernel.comp_apply,
            Measure.bind_apply (measurableSet_config _)
              ((twoAgentKernel G S) ^ n).measurable.aemeasurable]
          have hind :
              ({(z, y)} : Set (Config G)).indicator
                  (fun u ↦ ((twoAgentKernel G S) ^ n) u {c'' | IsMeeting G c''}) =
                ({(z, y)} : Set (Config G)).indicator
                  (fun _ ↦ ((twoAgentKernel G S) ^ n) (z, y) {c'' | IsMeeting G c''}) := by
            ext u
            simp only [Set.indicator, Set.mem_singleton_iff]
            split_ifs with hu
            · subst hu; rfl
            · rfl
          have hle :
              twoAgentKernel G S (x, y) {(z, y)} *
                ((twoAgentKernel G S) ^ n) (z, y) {c' | IsMeeting G c'} ≤
                ∫⁻ c', ((twoAgentKernel G S) ^ n) c' {c'' | IsMeeting G c''} ∂
                  twoAgentKernel G S (x, y) := by
            calc twoAgentKernel G S (x, y) {(z, y)} *
                    ((twoAgentKernel G S) ^ n) (z, y) {c' | IsMeeting G c'}
                = ∫⁻ c', ({(z, y)} : Set (Config G)).indicator
                    (fun _ ↦ ((twoAgentKernel G S) ^ n) (z, y) {c'' | IsMeeting G c''}) c' ∂
                    twoAgentKernel G S (x, y) := by
                  rw [lintegral_indicator_const (measurableSet_singleton _), mul_comm]
              _ = ∫⁻ c', ({(z, y)} : Set (Config G)).indicator
                    (fun u ↦ ((twoAgentKernel G S) ^ n) u {c'' | IsMeeting G c''}) c' ∂
                    twoAgentKernel G S (x, y) := by
                  rw [hind]
              _ ≤ ∫⁻ c', ((twoAgentKernel G S) ^ n) c' {c'' | IsMeeting G c''} ∂
                    twoAgentKernel G S (x, y) :=
                  lintegral_mono fun u ↦ Set.indicator_le_self _ _ u
          exact lt_of_lt_of_le (ENNReal.mul_pos hstep.ne' hn.ne') hle
      · have hq : 0 < 1 - S.1 (x, y) := by linarith [(S.2 (x, y)).1]
        obtain ⟨w, hw, hprog⟩ := exists_adj_snd_progress hG hmeet
        have hstep : 0 < twoAgentKernel G S (x, y) {(x, w)} :=
          exists_pos_twoAgentKernel_snd hG hq hw
        rcases hprog with hm | hlt
        · refine ⟨1, ?_⟩
          rw [pow_one]
          exact lt_of_lt_of_le hstep (measure_mono (Set.singleton_subset_iff.mpr hm))
        · obtain ⟨n, hn⟩ := ih (x, w) (by dsimp only; omega)
          refine ⟨n + 1, ?_⟩
          rw [pow_succ]
          change 0 < (((twoAgentKernel G S) ^ n) ∘ₖ twoAgentKernel G S) (x, y)
            {c' : Config G | IsMeeting G c'}
          rw [Kernel.comp_apply,
            Measure.bind_apply (measurableSet_config _)
              ((twoAgentKernel G S) ^ n).measurable.aemeasurable]
          have hind :
              ({(x, w)} : Set (Config G)).indicator
                  (fun u ↦ ((twoAgentKernel G S) ^ n) u {c'' | IsMeeting G c''}) =
                ({(x, w)} : Set (Config G)).indicator
                  (fun _ ↦ ((twoAgentKernel G S) ^ n) (x, w) {c'' | IsMeeting G c''}) := by
            ext u
            simp only [Set.indicator, Set.mem_singleton_iff]
            split_ifs with hu
            · subst hu; rfl
            · rfl
          have hle :
              twoAgentKernel G S (x, y) {(x, w)} *
                ((twoAgentKernel G S) ^ n) (x, w) {c' | IsMeeting G c'} ≤
                ∫⁻ c', ((twoAgentKernel G S) ^ n) c' {c'' | IsMeeting G c''} ∂
                  twoAgentKernel G S (x, y) := by
            calc twoAgentKernel G S (x, y) {(x, w)} *
                    ((twoAgentKernel G S) ^ n) (x, w) {c' | IsMeeting G c'}
                = ∫⁻ c', ({(x, w)} : Set (Config G)).indicator
                    (fun _ ↦ ((twoAgentKernel G S) ^ n) (x, w) {c'' | IsMeeting G c''}) c' ∂
                    twoAgentKernel G S (x, y) := by
                  rw [lintegral_indicator_const (measurableSet_singleton _), mul_comm]
              _ = ∫⁻ c', ({(x, w)} : Set (Config G)).indicator
                    (fun u ↦ ((twoAgentKernel G S) ^ n) u {c'' | IsMeeting G c''}) c' ∂
                    twoAgentKernel G S (x, y) := by
                  rw [hind]
              _ ≤ ∫⁻ c', ((twoAgentKernel G S) ^ n) c' {c'' | IsMeeting G c''} ∂
                    twoAgentKernel G S (x, y) :=
                  lintegral_mono fun u ↦ Set.indicator_le_self _ _ u
          exact lt_of_lt_of_le (ENNReal.mul_pos hstep.ne' hn.ne') hle

/-- Every strategy `S : Strategy G` reaches a meeting configuration in finite expected time from
any starting configuration `c : Config G`. -/
theorem strategyMeetingTime_ne_top [Nontrivial V] (hG : G.Connected) (S : Strategy G)
    (c : Config G) :
    strategyMeetingTime G S c ≠ ⊤ := by
  classical
  have : Finite (Config G) := Finite.of_fintype (Config G)
  rw [strategyMeetingTime_def]
  exact (twoAgentKernel G S).meanSetHittingTime_ne_top_of_finite (measurableSet_config _)
    (fun c' ↦ exists_pos_pow_meeting_aux hG S (destValue G c'.1 c'.2) c' le_rfl) c

@[simp]
theorem strategyMeetingTimeReal_of_isMeeting (S : Strategy G) {x y : WalkState G}
    (hm : IsMeeting G (x, y)) :
    strategyMeetingTimeReal G S x y = 0 := by
  rw [strategyMeetingTimeReal_def, strategyMeetingTime_def,
    (twoAgentKernel G S).meanSetHittingTime_eq_zero_of_mem (measurableSet_config _) hm,
    ENNReal.toReal_zero]

theorem strategyMeetingTimeReal_nonneg (S : Strategy G) (x y : WalkState G) :
    0 ≤ strategyMeetingTimeReal G S x y :=
  ENNReal.toReal_nonneg

/-- **One-step Bellman equation for `strategyMeetingTimeReal`.** At any non-meeting configuration
`(x, y)`, `M̃_S(x, y)` equals `1` plus the `S(x, y)`-weighted combination of the neighbor averages
of `M̃_S(·, y)` and `M̃_S(x, ·)`. -/
theorem strategyMeetingTimeReal_eq_one_add [Nontrivial V] (hG : G.Connected)
    (S : Strategy G) {x y : WalkState G} (hmeet : ¬ IsMeeting G (x, y)) :
    strategyMeetingTimeReal G S x y =
      1 + S.1 (x, y) * ((1 / (stateDegree G x : ℝ)) *
            ∑ z ∈ adjacentStates G x, strategyMeetingTimeReal G S z y) +
          (1 - S.1 (x, y)) * ((1 / (stateDegree G y : ℝ)) *
            ∑ w ∈ adjacentStates G y, strategyMeetingTimeReal G S x w) := by
  classical
  have h1 := (twoAgentKernel G S).meanSetHittingTime_eq_one_add_lintegral
    (A := {c' : Config G | IsMeeting G c'}) (measurableSet_config _) hmeet
  simp_rw [← strategyMeetingTime_def] at h1
  have hsum_lint :
      ∫⁻ c', strategyMeetingTime G S c' ∂twoAgentKernel G S (x, y) =
        ∑ c' : Config G, twoAgentKernel G S (x, y) {c'} * strategyMeetingTime G S c' := by
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun c' _ ↦ by rw [mul_comm]
  rw [hsum_lint] at h1
  have hfin_sum :
      (∑ c' : Config G, twoAgentKernel G S (x, y) {c'} * strategyMeetingTime G S c') ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro c' _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (strategyMeetingTime_ne_top hG S c')
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add ENNReal.one_ne_top hfin_sum, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun c' _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (strategyMeetingTime_ne_top hG S c'))] at hreal
  have hdx_pos : 0 < stateDegree G x :=
    lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG x)
  have hdy_pos : 0 < stateDegree G y :=
    lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG y)
  have hterm :
      ∀ c' : Config G,
        (twoAgentKernel G S (x, y) {c'} * strategyMeetingTime G S c').toReal =
          S.1 (x, y) * (if c'.2 = y then
            (if c'.1 ∈ adjacentStates G x then (stateDegree G x : ℝ)⁻¹ else 0) *
              strategyMeetingTimeReal G S c'.1 c'.2 else 0) +
          (1 - S.1 (x, y)) * (if c'.1 = x then
            (if c'.2 ∈ adjacentStates G y then (stateDegree G y : ℝ)⁻¹ else 0) *
              strategyMeetingTimeReal G S c'.1 c'.2 else 0) := by
    intro c'
    rw [ENNReal.toReal_mul, twoAgentKernel_apply_singleton_eq]
    dsimp only
    have hstep1 : (stepPMF G x c'.1).toReal =
        if c'.1 ∈ adjacentStates G x then (stateDegree G x : ℝ)⁻¹ else 0 := by
      rw [← nonAtomicWalkKernel_apply_singleton,
        nonAtomicWalkKernel_apply_singleton_of_pos G hdx_pos c'.1]
      split_ifs <;> simp
    have hstep2 : (stepPMF G y c'.2).toReal =
        if c'.2 ∈ adjacentStates G y then (stateDegree G y : ℝ)⁻¹ else 0 := by
      rw [← nonAtomicWalkKernel_apply_singleton,
        nonAtomicWalkKernel_apply_singleton_of_pos G hdy_pos c'.2]
      split_ifs <;> simp
    rw [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (S.2 (x, y)).1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (S.2 (x, y)).2)]
    · simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, hstep1, hstep2]
      change (_ + _) * strategyMeetingTimeReal G S c'.1 c'.2 = _
      split_ifs <;> ring
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact zero_ne_top)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact zero_ne_top)
  simp_rw [hterm, Finset.sum_add_distrib] at hreal
  have hs1 :
      (∑ c' : Config G, S.1 (x, y) * (if c'.2 = y then
        (if c'.1 ∈ adjacentStates G x then (stateDegree G x : ℝ)⁻¹ else 0) *
          strategyMeetingTimeReal G S c'.1 c'.2 else 0)) =
        S.1 (x, y) * ((1 / (stateDegree G x : ℝ)) *
          ∑ z ∈ adjacentStates G x, strategyMeetingTimeReal G S z y) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      one_div]
  have hs2 :
      (∑ c' : Config G, (1 - S.1 (x, y)) * (if c'.1 = x then
        (if c'.2 ∈ adjacentStates G y then (stateDegree G y : ℝ)⁻¹ else 0) *
          strategyMeetingTimeReal G S c'.1 c'.2 else 0)) =
        (1 - S.1 (x, y)) * ((1 / (stateDegree G y : ℝ)) *
          ∑ w ∈ adjacentStates G y, strategyMeetingTimeReal G S x w) := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      one_div]
  rw [hs1, hs2, ← add_assoc] at hreal
  exact hreal

private abbrev DetStrategy (G : SimpleGraph V) := Config G → Bool

private noncomputable def detToStrategy (D : DetStrategy G) : Strategy G :=
  ⟨fun c ↦ if D c then 1 else 0, fun c ↦ by
    change 0 ≤ (if D c then (1 : ℝ) else 0) ∧ (if D c then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num⟩

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma isDeterministic_detToStrategy (D : DetStrategy G) :
    IsDeterministic G (detToStrategy D) := by
  intro c
  change (if D c then (1 : ℝ) else 0) = 0 ∨ (if D c then (1 : ℝ) else 0) = 1
  split_ifs <;> simp

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma sub_le_of_bellman_subsolution [Nontrivial V] (hG : G.Connected)
    {f g : WalkState G → WalkState G → ℝ}
    (hf_meet : ∀ x y, IsMeeting G (x, y) → f x y = 0)
    (hg_meet : ∀ x y, IsMeeting G (x, y) → g x y = 0)
    (hstep : ∀ x y, ¬ IsMeeting G (x, y) →
      ∃ p ∈ Set.Icc (0 : ℝ) 1,
        f x y ≤ 1 + p * ((1 / (stateDegree G x : ℝ)) * ∑ z ∈ adjacentStates G x, f z y) +
          (1 - p) * ((1 / (stateDegree G y : ℝ)) * ∑ w ∈ adjacentStates G y, f x w) ∧
        1 + p * ((1 / (stateDegree G x : ℝ)) * ∑ z ∈ adjacentStates G x, g z y) +
          (1 - p) * ((1 / (stateDegree G y : ℝ)) * ∑ w ∈ adjacentStates G y, g x w) ≤ g x y)
    (x y : WalkState G) :
    f x y ≤ g x y := by
  classical
  by_contra hnot
  push Not at hnot
  let δ : Config G → ℝ := fun c ↦ f c.1 c.2 - g c.1 c.2
  have : Nonempty (Config G) := ⟨(x, y)⟩
  obtain ⟨c_max, hc_max⟩ := Finite.exists_max δ
  set α : ℝ := δ c_max
  have hα_pos : 0 < α := lt_of_lt_of_le (sub_pos.mpr hnot) (hc_max (x, y))
  let M : Finset (Config G) := Finset.univ.filter fun c ↦ δ c = α
  have hM_ne : M.Nonempty := ⟨c_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    Finset.exists_min_image M (fun c : Config G ↦ destValue G c.1 c.2) hM_ne
  rcases c₀ with ⟨x₀, y₀⟩
  have hδ₀ : δ (x₀, y₀) = α := (Finset.mem_filter.mp hc₀_mem).2
  have hmeet₀ : ¬ IsMeeting G (x₀, y₀) := by
    intro hm
    have h0 : δ (x₀, y₀) = 0 := by simp [δ, hf_meet x₀ y₀ hm, hg_meet x₀ y₀ hm]
    linarith
  have hdx_pos : (0 : ℝ) < stateDegree G x₀ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG x₀))
  have hdy_pos : (0 : ℝ) < stateDegree G y₀ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG y₀))
  have havg1 :
      (1 / (stateDegree G x₀ : ℝ)) * ∑ z ∈ adjacentStates G x₀, δ (z, y₀) < α := by
    obtain ⟨z', hz', hprog⟩ := exists_adj_fst_progress hG hmeet₀
    have hlt_z' : δ (z', y₀) < α := by
      by_contra hge
      push Not at hge
      have heq : δ (z', y₀) = α := le_antisymm (hc_max (z', y₀)) hge
      rcases hprog with hm' | hlt_d
      · have h0 : δ (z', y₀) = 0 := by simp [δ, hf_meet z' y₀ hm', hg_meet z' y₀ hm']
        linarith
      · have hmem' : (z', y₀) ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        exact absurd (hc₀_min (z', y₀) hmem') (Nat.not_le_of_lt hlt_d)
    have hsum_lt :
        ∑ z ∈ adjacentStates G x₀, δ (z, y₀) < ∑ _z ∈ adjacentStates G x₀, α :=
      Finset.sum_lt_sum (fun z _ ↦ hc_max (z, y₀)) ⟨z', hz', hlt_z'⟩
    rw [Finset.sum_const, nsmul_eq_mul, ← stateDegree_def] at hsum_lt
    calc (1 / (stateDegree G x₀ : ℝ)) * ∑ z ∈ adjacentStates G x₀, δ (z, y₀)
        < (1 / (stateDegree G x₀ : ℝ)) * ((stateDegree G x₀ : ℝ) * α) :=
          mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = α := by field_simp
  have havg2 :
      (1 / (stateDegree G y₀ : ℝ)) * ∑ w ∈ adjacentStates G y₀, δ (x₀, w) < α := by
    obtain ⟨w', hw', hprog⟩ := exists_adj_snd_progress hG hmeet₀
    have hlt_w' : δ (x₀, w') < α := by
      by_contra hge
      push Not at hge
      have heq : δ (x₀, w') = α := le_antisymm (hc_max (x₀, w')) hge
      rcases hprog with hm' | hlt_d
      · have h0 : δ (x₀, w') = 0 := by simp [δ, hf_meet x₀ w' hm', hg_meet x₀ w' hm']
        linarith
      · have hmem' : (x₀, w') ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        exact absurd (hc₀_min (x₀, w') hmem') (Nat.not_le_of_lt hlt_d)
    have hsum_lt :
        ∑ w ∈ adjacentStates G y₀, δ (x₀, w) < ∑ _w ∈ adjacentStates G y₀, α :=
      Finset.sum_lt_sum (fun w _ ↦ hc_max (x₀, w)) ⟨w', hw', hlt_w'⟩
    rw [Finset.sum_const, nsmul_eq_mul, ← stateDegree_def] at hsum_lt
    calc (1 / (stateDegree G y₀ : ℝ)) * ∑ w ∈ adjacentStates G y₀, δ (x₀, w)
        < (1 / (stateDegree G y₀ : ℝ)) * ((stateDegree G y₀ : ℝ) * α) :=
          mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = α := by field_simp
  obtain ⟨p, hp_mem, hfp, hgp⟩ := hstep x₀ y₀ hmeet₀
  have hconv :
      p * ((1 / (stateDegree G x₀ : ℝ)) * ∑ z ∈ adjacentStates G x₀, δ (z, y₀)) +
        (1 - p) * ((1 / (stateDegree G y₀ : ℝ)) * ∑ w ∈ adjacentStates G y₀, δ (x₀, w)) < α := by
    by_cases hp0 : p = 0
    · subst hp0
      simpa using havg2
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_mem.1 (Ne.symm hp0)
      have h1_lt := mul_lt_mul_of_pos_left havg1 hp_pos
      have h2_le := mul_le_mul_of_nonneg_left havg2.le (sub_nonneg.mpr hp_mem.2)
      linarith
  have hdiff_le :
      δ (x₀, y₀) ≤
        p * ((1 / (stateDegree G x₀ : ℝ)) * ∑ z ∈ adjacentStates G x₀, δ (z, y₀)) +
          (1 - p) * ((1 / (stateDegree G y₀ : ℝ)) * ∑ w ∈ adjacentStates G y₀, δ (x₀, w)) := by
    dsimp [δ]
    simp only [Finset.sum_sub_distrib, mul_sub]
    linarith
  linarith

private noncomputable def improveDet (D : DetStrategy G) : DetStrategy G :=
  fun c ↦ decide
    ((1 / (stateDegree G c.1 : ℝ)) *
        ∑ z ∈ adjacentStates G c.1, strategyMeetingTimeReal G (detToStrategy D) z c.2 ≥
      (1 / (stateDegree G c.2 : ℝ)) *
        ∑ w ∈ adjacentStates G c.2, strategyMeetingTimeReal G (detToStrategy D) c.1 w)

private lemma improveDet_ge [Nontrivial V] (hG : G.Connected) (D : DetStrategy G)
    (x y : WalkState G) :
    strategyMeetingTimeReal G (detToStrategy D) x y ≤
      strategyMeetingTimeReal G (detToStrategy (improveDet D)) x y := by
  refine sub_le_of_bellman_subsolution hG
    (fun a b hm ↦ strategyMeetingTimeReal_of_isMeeting _ hm)
    (fun a b hm ↦ strategyMeetingTimeReal_of_isMeeting _ hm)
    (fun a b hm ↦ ?_) x y
  let D' := improveDet D
  refine ⟨(detToStrategy D').1 (a, b), (detToStrategy D').2 (a, b), ?_,
    (strategyMeetingTimeReal_eq_one_add hG (detToStrategy D') hm).ge⟩
  rw [strategyMeetingTimeReal_eq_one_add hG (detToStrategy D) hm]
  change 1 + (if D (a, b) then (1 : ℝ) else 0) * _ +
      (1 - if D (a, b) then (1 : ℝ) else 0) * _ ≤
    1 + (if D' (a, b) then (1 : ℝ) else 0) * _ +
      (1 - if D' (a, b) then (1 : ℝ) else 0) * _
  dsimp [D', improveDet]
  simp only [decide_eq_true_eq]
  split_ifs <;> linarith

private noncomputable def optimalDet : DetStrategy G := by
  classical
  have : Nonempty (DetStrategy G) := ⟨fun _ ↦ true⟩
  exact Classical.choose (Finite.exists_max
    fun D : DetStrategy G ↦ ∑ c : Config G, strategyMeetingTimeReal G (detToStrategy D) c.1 c.2)

private lemma optimalDet_bellman [Nontrivial V] (hG : G.Connected) {x y : WalkState G}
    (hmeet : ¬ IsMeeting G (x, y)) :
    strategyMeetingTimeReal G (detToStrategy optimalDet) x y =
      1 + max
        ((1 / (stateDegree G x : ℝ)) *
          ∑ z ∈ adjacentStates G x, strategyMeetingTimeReal G (detToStrategy optimalDet) z y)
        ((1 / (stateDegree G y : ℝ)) *
          ∑ w ∈ adjacentStates G y, strategyMeetingTimeReal G (detToStrategy optimalDet) x w) := by
  classical
  have : Nonempty (DetStrategy G) := ⟨fun _ ↦ true⟩
  have hmax : ∀ D : DetStrategy G,
      (∑ c : Config G, strategyMeetingTimeReal G (detToStrategy D) c.1 c.2) ≤
        ∑ c : Config G, strategyMeetingTimeReal G (detToStrategy optimalDet) c.1 c.2 :=
    Classical.choose_spec (Finite.exists_max
      fun D : DetStrategy G ↦ ∑ c : Config G, strategyMeetingTimeReal G (detToStrategy D) c.1 c.2)
  let Dstar : DetStrategy G := optimalDet
  let D' : DetStrategy G := improveDet Dstar
  have hge_pt : ∀ c : Config G,
      strategyMeetingTimeReal G (detToStrategy Dstar) c.1 c.2 ≤
        strategyMeetingTimeReal G (detToStrategy D') c.1 c.2 :=
    fun c ↦ improveDet_ge hG Dstar c.1 c.2
  have heq_pt : ∀ c : Config G,
      strategyMeetingTimeReal G (detToStrategy D') c.1 c.2 =
        strategyMeetingTimeReal G (detToStrategy Dstar) c.1 c.2 := by
    by_contra hne
    push Not at hne
    obtain ⟨c₀, hc₀⟩ := hne
    have hlt₀ : strategyMeetingTimeReal G (detToStrategy Dstar) c₀.1 c₀.2 <
        strategyMeetingTimeReal G (detToStrategy D') c₀.1 c₀.2 :=
      lt_of_le_of_ne (hge_pt c₀) (Ne.symm hc₀)
    have hsum_lt :
        (∑ c : Config G, strategyMeetingTimeReal G (detToStrategy Dstar) c.1 c.2) <
          ∑ c : Config G, strategyMeetingTimeReal G (detToStrategy D') c.1 c.2 :=
      Finset.sum_lt_sum (fun c _ ↦ hge_pt c) ⟨c₀, Finset.mem_univ c₀, hlt₀⟩
    linarith [hmax D']
  change strategyMeetingTimeReal G (detToStrategy Dstar) x y = _
  rw [← heq_pt (x, y), strategyMeetingTimeReal_eq_one_add hG (detToStrategy D') hmeet]
  have heq_f : ∀ a b : WalkState G,
      strategyMeetingTimeReal G (detToStrategy D') a b =
        strategyMeetingTimeReal G (detToStrategy Dstar) a b :=
    fun a b ↦ heq_pt (a, b)
  simp_rw [heq_f]
  change 1 + (if D' (x, y) then (1 : ℝ) else 0) * _ +
    (1 - if D' (x, y) then (1 : ℝ) else 0) * _ = _
  dsimp [D', improveDet]
  simp only [decide_eq_true_eq]
  split_ifs with hcond
  · simp only [one_mul, sub_self, zero_mul, add_zero]
    dsimp only [Dstar] at hcond ⊢
    rw [max_eq_left hcond]
  · push Not at hcond
    simp only [zero_mul, add_zero, sub_zero, one_mul]
    dsimp only [Dstar] at hcond ⊢
    rw [max_eq_right hcond.le]

/-- Canonical optimal deterministic adversarial strategy `S*` for `G`. -/
noncomputable def optimalStrategy : Strategy G :=
  detToStrategy optimalDet

/-- **Lemma (`lma:optimal`).** For any connected nontrivial finite graph `G`, `optimalStrategy`
is deterministic and maximizes the expected non-atomic meeting time among all strategies `S`. -/
theorem lemma_optimal [Nontrivial V] (hG : G.Connected) :
    IsDeterministic G optimalStrategy ∧
      ∀ (S : Strategy G) (x y : WalkState G),
        strategyMeetingTimeReal G S x y ≤ strategyMeetingTimeReal G optimalStrategy x y := by
  refine ⟨isDeterministic_detToStrategy optimalDet, fun S x y ↦ ?_⟩
  refine sub_le_of_bellman_subsolution hG
    (fun a b hm ↦ strategyMeetingTimeReal_of_isMeeting _ hm)
    (fun a b hm ↦ strategyMeetingTimeReal_of_isMeeting _ hm)
    (fun a b hm ↦ ?_) x y
  refine ⟨S.1 (a, b), S.2 (a, b),
    (strategyMeetingTimeReal_eq_one_add hG S hm).le, ?_⟩
  have hbell := optimalDet_bellman hG hm
  change _ ≤ strategyMeetingTimeReal G (detToStrategy optimalDet) a b
  rw [hbell]
  change 1 + S.1 (a, b) * ((1 / (stateDegree G a : ℝ)) *
        ∑ z ∈ adjacentStates G a, strategyMeetingTimeReal G (detToStrategy optimalDet) z b) +
      (1 - S.1 (a, b)) * ((1 / (stateDegree G b : ℝ)) *
        ∑ w ∈ adjacentStates G b, strategyMeetingTimeReal G (detToStrategy optimalDet) a w) ≤ _
  have hp1 := (S.2 (a, b)).1
  have hp2 : 0 ≤ 1 - S.1 (a, b) := sub_nonneg.mpr (S.2 (a, b)).2
  have hm1 := le_max_left
    ((1 / (stateDegree G a : ℝ)) *
      ∑ z ∈ adjacentStates G a, strategyMeetingTimeReal G (detToStrategy optimalDet) z b)
    ((1 / (stateDegree G b : ℝ)) *
      ∑ w ∈ adjacentStates G b, strategyMeetingTimeReal G (detToStrategy optimalDet) a w)
  have hm2 := le_max_right
    ((1 / (stateDegree G a : ℝ)) *
      ∑ z ∈ adjacentStates G a, strategyMeetingTimeReal G (detToStrategy optimalDet) z b)
    ((1 / (stateDegree G b : ℝ)) *
      ∑ w ∈ adjacentStates G b, strategyMeetingTimeReal G (detToStrategy optimalDet) a w)
  nlinarith

/-- The worst-case meeting time `M̃_G(x, y)` is attained by `optimalStrategy`. -/
theorem worstMeetingTime_eq_optimalStrategy [Nontrivial V] (hG : G.Connected)
    (x y : WalkState G) :
    worstMeetingTime G x y = strategyMeetingTimeReal G optimalStrategy x y := by
  rw [worstMeetingTime_def]
  refine le_antisymm ?_
    (le_csSup ⟨strategyMeetingTimeReal G optimalStrategy x y, ?_⟩ ⟨_, rfl⟩)
  · refine csSup_le ⟨strategyMeetingTimeReal G optimalStrategy x y, ⟨_, rfl⟩⟩ ?_
    rintro _ ⟨S, rfl⟩
    exact (lemma_optimal hG).2 S x y
  · rintro _ ⟨S, rfl⟩
    exact (lemma_optimal hG).2 S x y

/-- `optimalStrategy` is an optimal adversarial strategy (`IsOptimal G optimalStrategy`). -/
theorem isOptimal_optimalStrategy [Nontrivial V] (hG : G.Connected) :
    IsOptimal G optimalStrategy :=
  fun x y ↦ worstMeetingTime_eq_optimalStrategy hG x y

/-- Existential formulation of optimal deterministic strategy existence. -/
theorem lemma_optimal_exists [Nontrivial V] (hG : G.Connected) :
    ∃ S : Strategy G, IsDeterministic G S ∧ IsOptimal G S :=
  ⟨optimalStrategy, (lemma_optimal hG).1, isOptimal_optimalStrategy hG⟩

theorem worstMeetingTime_comm [Nontrivial V] (hG : G.Connected) (x y : WalkState G) :
    worstMeetingTime G x y = worstMeetingTime G y x := by
  have hle : ∀ u v : WalkState G, worstMeetingTime G u v ≤ worstMeetingTime G v u := by
    intro u v
    rw [worstMeetingTime_eq_optimalStrategy hG u v, worstMeetingTime_eq_optimalStrategy hG v u]
    refine sub_le_of_bellman_subsolution hG
      (fun a b hm ↦ strategyMeetingTimeReal_of_isMeeting _ hm)
      (fun a b hm ↦ strategyMeetingTimeReal_of_isMeeting _ (isMeeting_symm G hm))
      (fun a b hm ↦ ?_) u v
    have hm' : ¬ IsMeeting G (b, a) := fun h ↦ hm (isMeeting_symm G h)
    refine ⟨(optimalStrategy (G := G)).1 (a, b), (optimalStrategy (G := G)).2 (a, b),
      (strategyMeetingTimeReal_eq_one_add hG optimalStrategy hm).le, ?_⟩
    have hbell := optimalDet_bellman hG hm'
    change _ ≤ strategyMeetingTimeReal G (detToStrategy optimalDet) b a
    rw [hbell]
    change 1 + (optimalStrategy (G := G)).1 (a, b) * ((1 / (stateDegree G a : ℝ)) *
          ∑ z ∈ adjacentStates G a,
            strategyMeetingTimeReal G (detToStrategy optimalDet) b z) +
        (1 - (optimalStrategy (G := G)).1 (a, b)) * ((1 / (stateDegree G b : ℝ)) *
          ∑ w ∈ adjacentStates G b,
            strategyMeetingTimeReal G (detToStrategy optimalDet) w a) ≤ _
    have hp1 := ((optimalStrategy (G := G)).2 (a, b)).1
    have hp2 : 0 ≤ 1 - (optimalStrategy (G := G)).1 (a, b) :=
      sub_nonneg.mpr ((optimalStrategy (G := G)).2 (a, b)).2
    have hm1 := le_max_right
      ((1 / (stateDegree G b : ℝ)) *
        ∑ z ∈ adjacentStates G b, strategyMeetingTimeReal G (detToStrategy optimalDet) z a)
      ((1 / (stateDegree G a : ℝ)) *
        ∑ w ∈ adjacentStates G a, strategyMeetingTimeReal G (detToStrategy optimalDet) b w)
    have hm2 := le_max_left
      ((1 / (stateDegree G b : ℝ)) *
        ∑ z ∈ adjacentStates G b, strategyMeetingTimeReal G (detToStrategy optimalDet) z a)
      ((1 / (stateDegree G a : ℝ)) *
        ∑ w ∈ adjacentStates G a, strategyMeetingTimeReal G (detToStrategy optimalDet) b w)
    nlinarith
  exact le_antisymm (hle x y) (hle y x)

@[simp]
theorem worstMeetingTime_of_isMeeting [Nontrivial V] (hG : G.Connected)
    {x y : WalkState G} (hm : IsMeeting G (x, y)) :
    worstMeetingTime G x y = 0 := by
  rw [worstMeetingTime_eq_optimalStrategy hG, strategyMeetingTimeReal_of_isMeeting _ hm]

/-- **Lemma (`lma:meeteq`).** For any non-meeting configuration `(x, y)` (in particular any
distinct vertices `x, y ∈ V`), if a strategy `S` attaining `M̃_S(x, y) = M̃_G(x, y)` moves the
agent at `x` with positive probability `S(x, y) > 0`, then
`M̃_S(x, y) = 1 + (1 / d_x) ∑_{z ∈ N_as(x)} M̃_G(z, y)`. -/
theorem lemma_meeteq [Nontrivial V] (hG : G.Connected) {x y : WalkState G}
    (hmeet : ¬ IsMeeting G (x, y))
    {S : Strategy G} (hopt : strategyMeetingTimeReal G S x y = worstMeetingTime G x y)
    (hp : 0 < S.1 (x, y)) :
    strategyMeetingTimeReal G S x y =
      1 + (1 / (stateDegree G x : ℝ)) *
        ∑ z ∈ adjacentStates G x, worstMeetingTime G z y := by
  have hle_opt : ∀ u v : WalkState G,
      strategyMeetingTimeReal G S u v ≤ worstMeetingTime G u v := by
    intro u v
    rw [worstMeetingTime_eq_optimalStrategy hG]
    exact (lemma_optimal hG).2 S u v
  have hdx_pos : (0 : ℝ) < stateDegree G x :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG x))
  have hdy_pos : (0 : ℝ) < stateDegree G y :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG y))
  set A₁ : ℝ := (1 / (stateDegree G x : ℝ)) * ∑ z ∈ adjacentStates G x, worstMeetingTime G z y
  set A₂ : ℝ := (1 / (stateDegree G y : ℝ)) * ∑ w ∈ adjacentStates G y, worstMeetingTime G x w
  have hS_eq := strategyMeetingTimeReal_eq_one_add hG S hmeet
  have hS1_le :
      (1 / (stateDegree G x : ℝ)) *
        ∑ z ∈ adjacentStates G x, strategyMeetingTimeReal G S z y ≤ A₁ :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hle_opt z y) (by positivity)
  have hS2_le :
      (1 / (stateDegree G y : ℝ)) *
        ∑ w ∈ adjacentStates G y, strategyMeetingTimeReal G S x w ≤ A₂ :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ hle_opt x w) (by positivity)
  have hbell_opt : worstMeetingTime G x y = 1 + max A₁ A₂ := by
    rw [worstMeetingTime_eq_optimalStrategy hG]
    change strategyMeetingTimeReal G (detToStrategy optimalDet) x y = _
    rw [optimalDet_bellman hG hmeet]
    simp only [A₁, A₂, worstMeetingTime_eq_optimalStrategy hG]
    rfl
  have hq : 0 ≤ 1 - S.1 (x, y) := sub_nonneg.mpr (S.2 (x, y)).2
  have hge : 1 + A₁ ≤ strategyMeetingTimeReal G S x y := by
    rw [hopt, hbell_opt]
    linarith [le_max_left A₁ A₂]
  have hle : strategyMeetingTimeReal G S x y ≤ 1 + A₁ := by
    by_contra hgt
    push Not at hgt
    have hA2_gt : A₁ < A₂ := by
      nlinarith
    have hmax_eq : max A₁ A₂ = A₂ := max_eq_right hA2_gt.le
    have hlt_w : strategyMeetingTimeReal G S x y < 1 + A₂ := by
      nlinarith
    linarith [hopt, hbell_opt, hmax_eq]
  exact le_antisymm hle hge

/-- **Proposition (`prop:averagemeet`).** For any non-meeting pair of states `(s₁, s₂)` and any
optimal strategy `S*`, if `S*` moves `s₁` at `(s₁, s₂)`, then
`M̃_G(s₁, s₂) = 1 + (1 / d_{s₁}) ∑_{z ∈ N_as(s₁)} M̃_G(z, s₂)`, and if `S*` moves `s₂` at
`(s₁, s₂)`, then `M̃_G(s₁, s₂) = 1 + (1 / d_{s₂}) ∑_{z ∈ N_as(s₂)} M̃_G(z, s₁)`. -/
theorem proposition_averagemeet [Nontrivial V] (hG : G.Connected) {s₁ s₂ : WalkState G}
    (hmeet : ¬ IsMeeting G (s₁, s₂)) {S : Strategy G}
    (hopt : ∀ a b : WalkState G, strategyMeetingTimeReal G S a b = worstMeetingTime G a b) :
    (S.1 (s₁, s₂) = 1 →
      worstMeetingTime G s₁ s₂ =
        1 + (1 / (stateDegree G s₁ : ℝ)) * ∑ z ∈ adjacentStates G s₁, worstMeetingTime G z s₂) ∧
    (S.1 (s₁, s₂) = 0 →
      worstMeetingTime G s₁ s₂ =
        1 + (1 / (stateDegree G s₂ : ℝ)) * ∑ z ∈ adjacentStates G s₂, worstMeetingTime G z s₁) := by
  constructor
  · intro h1
    rw [← hopt s₁ s₂, strategyMeetingTimeReal_eq_one_add hG S hmeet, h1]
    simp only [one_mul, sub_self, zero_mul, add_zero, hopt]
  · intro h0
    rw [← hopt s₁ s₂, strategyMeetingTimeReal_eq_one_add hG S hmeet, h0]
    simp only [zero_mul, add_zero, sub_zero, one_mul, hopt]
    simp_rw [worstMeetingTime_comm hG s₁]

/-- **Counterexample to the unguarded statement of Lemma 5 (`lma:meeteq`).** Without the
non-meeting side condition `x ≠ y`, Lemma 5 fails at diagonal configurations `(x, x)`: the
constant strategy `S ≡ 1` attains `M̃_S(x, x) = M̃_G(x, x) = 0` with `S(x, x) = 1 > 0`, whereas
the right-hand side is `1 + (1 / d_x) ∑_{z ∈ N_as(x)} M̃_G(z, x) ≥ 1`. -/
theorem errata_counterexample_lemma_meeteq [Nontrivial V] (hG : G.Connected) (x : V) :
    ∃ S : Strategy G,
      strategyMeetingTimeReal G S (Sum.inl x) (Sum.inl x) =
        worstMeetingTime G (Sum.inl x) (Sum.inl x) ∧
      0 < S.1 (Sum.inl x, Sum.inl x) ∧
      strategyMeetingTimeReal G S (Sum.inl x) (Sum.inl x) ≠
        1 + (1 / (stateDegree G (Sum.inl x) : ℝ)) *
          ∑ z ∈ adjacentStates G (Sum.inl x), worstMeetingTime G z (Sum.inl x) := by
  let S : Strategy G := ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  refine ⟨S, ?_, zero_lt_one, ?_⟩
  · rw [strategyMeetingTimeReal_of_isMeeting S (isMeeting_self G (Sum.inl x)),
      worstMeetingTime_of_isMeeting hG (isMeeting_self G (Sum.inl x))]
  · rw [strategyMeetingTimeReal_of_isMeeting S (isMeeting_self G (Sum.inl x))]
    have hdeg_pos : (0 : ℝ) < stateDegree G (Sum.inl x) :=
      Nat.cast_pos.mpr
        (lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG (Sum.inl x)))
    have hsum_nonneg :
        0 ≤ ∑ z ∈ adjacentStates G (Sum.inl x), worstMeetingTime G z (Sum.inl x) := by
      refine Finset.sum_nonneg fun z _ ↦ ?_
      rw [worstMeetingTime_eq_optimalStrategy hG]
      exact strategyMeetingTimeReal_nonneg _ _ _
    have hrhs_ge :
        1 ≤ 1 + (1 / (stateDegree G (Sum.inl x) : ℝ)) *
          ∑ z ∈ adjacentStates G (Sum.inl x), worstMeetingTime G z (Sum.inl x) := by
      have hterm :
          0 ≤ (1 / (stateDegree G (Sum.inl x) : ℝ)) *
            ∑ z ∈ adjacentStates G (Sum.inl x), worstMeetingTime G z (Sum.inl x) :=
        mul_nonneg (by positivity) hsum_nonneg
      linarith
    linarith

/-- **Counterexample to the unguarded statement of Proposition 4 (`prop:averagemeet`).** Without
the non-meeting side condition `¬ IsMeeting G (s₁, s₂)`, Proposition 4 fails at head-on
edge-midpoint configurations `(s_{uv}, s_{vu})`: modifying `optimalStrategy` at the absorbing
meeting state `(s_{uv}, s_{vu})` to move `s_{uv}` preserves optimality and determinism while
yielding `M̃_G(s_{uv}, s_{vu}) = 0 ≠ 1 + (1 / d_{s_{uv}}) ∑_{z ∈ N_as(s_{uv})} M̃_G(z, s_{vu}) ≥
1`. -/
theorem errata_counterexample_proposition_averagemeet [Nontrivial V] (hG : G.Connected)
    (d : G.Dart) :
    ∃ S : Strategy G,
      IsDeterministic G S ∧
      IsOptimal G S ∧
      (Sum.inr d : WalkState G) ≠ Sum.inr d.symm ∧
      S.1 (Sum.inr d, Sum.inr d.symm) = 1 ∧
      worstMeetingTime G (Sum.inr d) (Sum.inr d.symm) ≠
        1 + (1 / (stateDegree G (Sum.inr d) : ℝ)) *
          ∑ z ∈ adjacentStates G (Sum.inr d), worstMeetingTime G z (Sum.inr d.symm) := by
  classical
  let c₀ : Config G := (Sum.inr d, Sum.inr d.symm)
  let D' : DetStrategy G := fun c ↦ if c = c₀ then true else optimalDet c
  let S' : Strategy G := detToStrategy D'
  have hc₀_meet : IsMeeting G c₀ := Or.inr (by simp [c₀])
  have hS'_opt : IsOptimal G S' := by
    have : Finite (Config G) := Finite.of_fintype (Config G)
    let A : Set (Config G) := {c' : Config G | IsMeeting G c'}
    have heq_hit :
        ∀ c : Config G, strategyMeetingTime G optimalStrategy c = strategyMeetingTime G S' c := by
      intro c
      rw [strategyMeetingTime_def, strategyMeetingTime_def]
      refine (twoAgentKernel G S').eq_meanSetHittingTime_of_finite (measurableSet_config A)
        Measurable.of_discrete
        (fun c' ↦ strategyMeetingTime_ne_top hG optimalStrategy c')
        (fun c' hc' ↦
          (twoAgentKernel G optimalStrategy).meanSetHittingTime_eq_zero_of_mem
            (measurableSet_config A) hc')
        (fun c' hc' ↦ ?_)
        (fun c' ↦ exists_pos_pow_meeting_aux hG S' (destValue G c'.1 c'.2) c' le_rfl) c
      have hc'_ne : c' ≠ c₀ := fun h ↦ hc' (h ▸ hc₀_meet)
      have hS'_eq : S'.1 c' = (optimalStrategy (G := G)).1 c' := by
        change (if D' c' then (1 : ℝ) else 0) = (if optimalDet c' then (1 : ℝ) else 0)
        simp [D', hc'_ne]
      have hker_eq : twoAgentKernel G S' c' = twoAgentKernel G optimalStrategy c' := by
        rw [Measure.ext_iff_singleton]
        intro c''
        rw [twoAgentKernel_apply_singleton_eq, twoAgentKernel_apply_singleton_eq, hS'_eq]
      rw [hker_eq]
      exact (twoAgentKernel G optimalStrategy).meanSetHittingTime_eq_one_add_lintegral
        (measurableSet_config A) hc'
    intro s₁ s₂
    rw [worstMeetingTime_eq_optimalStrategy hG s₁ s₂, strategyMeetingTimeReal_def,
      strategyMeetingTimeReal_def, heq_hit (s₁, s₂)]
  refine ⟨S', isDeterministic_detToStrategy D', hS'_opt, inr_ne_bar_inr G d, ?_, ?_⟩
  · change (if D' c₀ then (1 : ℝ) else 0) = 1
    simp [D']
  · rw [worstMeetingTime_of_isMeeting hG hc₀_meet]
    have hsum_nonneg :
        0 ≤ ∑ z ∈ adjacentStates G (Sum.inr d), worstMeetingTime G z (Sum.inr d.symm) := by
      refine Finset.sum_nonneg fun z _ ↦ ?_
      rw [worstMeetingTime_eq_optimalStrategy hG]
      exact strategyMeetingTimeReal_nonneg _ _ _
    have hrhs_ge :
        1 ≤ 1 + (1 / (stateDegree G (Sum.inr d) : ℝ)) *
          ∑ z ∈ adjacentStates G (Sum.inr d), worstMeetingTime G z (Sum.inr d.symm) := by
      simp only [stateDegree_inr, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self,
        one_mul]
      linarith
    linarith

end BellmanAndOptimality

end Papers.arxiv_2305_11590
