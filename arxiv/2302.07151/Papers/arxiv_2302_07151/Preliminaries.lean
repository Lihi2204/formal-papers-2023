module
/- Source paper attribution (adapted work): Authors: K. G. Bakshi, S. Sinha.
Title: "On Zero-Sum Two Person Perfect Information Stochastic Games", arXiv:2302.07151 (v1),
https://arxiv.org/abs/2302.07151v1. Copyright © 2023 K. G. Bakshi, S. Sinha. License: Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode; Section 5 disclaimer of
warranties, provided "as is" without warranties of any kind). Adaptation notice: AI-generated
Lean 4 formalization adapted and modified from the source preprint; no endorsement is implied. -/

public import Papers.arxiv_2302_07151.Defs

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Preliminaries: Trajectory Measures, Proposition 1, and Behavioral Verification Bounds

Propositions, lemmas, and multichain behavioral verification inequalities from Section 2 of K. G.
Bakshi and S. Sinha, *"On Zero-Sum Two Person Perfect Information Stochastic Games"*,
`arXiv:2302.07151v1`.

## Main declarations

* `Papers.arxiv_2302_07151.not_isSGTransitionLaw_and_isStoppingSGTransitionLaw`,
  `Papers.arxiv_2302_07151.isSGBehavioral₁_semiMarkov`,
  `Papers.arxiv_2302_07151.isSGBehavioral₂_semiMarkov`,
  `Papers.arxiv_2302_07151.isSGBehavioral₁_stationary`,
  `Papers.arxiv_2302_07151.isSGBehavioral₂_stationary`,
  `Papers.arxiv_2302_07151.isSGBehavioral₁_semiStationary`,
  `Papers.arxiv_2302_07151.isSGBehavioral₂_semiStationary`,
  `Papers.arxiv_2302_07151.isSGStationary_pure`,
  `Papers.arxiv_2302_07151.isSGStationary₂_pure`,
  `Papers.arxiv_2302_07151.isSGBehavioral₁_pure`,
  `Papers.arxiv_2302_07151.isSGBehavioral₂_pure`,
  `Papers.arxiv_2302_07151.isSGBehavioral₁_pureSemiStationary`,
  `Papers.arxiv_2302_07151.isSGBehavioral₂_pureSemiStationary`,
  `Papers.arxiv_2302_07151.exists_subsingleton_partition_of_isPerfectInfoSG`,
  `Papers.arxiv_2302_07151.isPerfectInfoSG_iff_subsingleton`,
  `Papers.arxiv_2302_07151.isPerfectInfoSGDecomp_iff_isPerfectInfoPartition`.
* `Papers.arxiv_2302_07151.eq_sgTrajMeasure_of_map_frestrictLe`,
  `Papers.arxiv_2302_07151.integral_sgTrajMeasure_zero`,
  `Papers.arxiv_2302_07151.integral_sgTrajMeasure_step`,
  `Papers.arxiv_2302_07151.isBoundedUnder_le_sgCesaroPayoff`,
  `Papers.arxiv_2302_07151.isBoundedUnder_ge_sgCesaroPayoff`,
  `Papers.arxiv_2302_07151.abs_sgLimitingAvgPayoff_le`,
  `Papers.arxiv_2302_07151.abs_sgLimitingAvgPayoff_le_uniformBound`,
  `Papers.arxiv_2302_07151.sgLimitingAvgPayoff_eq_liminf_integral_sum`.
* `Papers.arxiv_2302_07151.isStochasticMatrix_sgPolicyMatrix`,
  `Papers.arxiv_2302_07151.integral_sgEpochReward_stationary`,
  `Papers.arxiv_2302_07151.tendsto_cesaroAvg_sgPolicyMatrix`,
  `Papers.arxiv_2302_07151.sgPolicyMatrix_cesaro_identities`,
  `Papers.arxiv_2302_07151.sgLimitingAvgPayoff_stationary_eq_cesaro`,
  `Papers.arxiv_2302_07151.sgLimitingAvgPayoff_pureStationary_eq_cesaro`,
  `Papers.arxiv_2302_07151.sgLimitingAvgPayoff_stationary_eq_liminf_mulVec`.
* `Papers.arxiv_2302_07151.bddBelow_sgPayoffSlice_right`,
  `Papers.arxiv_2302_07151.bddAbove_sgPayoffSlice_left`,
  `Papers.arxiv_2302_07151.sgLowerValue_le_sgUpperValue`,
  `Papers.arxiv_2302_07151.hasSGValueVector_of_isSGOptimalStrategyPair`,
  `Papers.arxiv_2302_07151.sgLimitingAvgPayoff_ge_of_modified_bias`,
  `Papers.arxiv_2302_07151.sgLimitingAvgPayoff_le_of_modified_bias`,
  `Papers.arxiv_2302_07151.mdpLimitingAvgPayoff_eq_sgLimitingAvgPayoff`,
  `Papers.arxiv_2302_07151.sgLimitingAvgPayoff_unit_eq_mdpLimitingAvgPayoff`.

## Source correspondence

* Section 2.1 of `arXiv:2302.07151v1`: `not_isSGTransitionLaw_and_isStoppingSGTransitionLaw`,
  strategy-embedding validity theorems, and Definition 1 characterizations
  (`exists_subsingleton_partition_of_isPerfectInfoSG`, `isPerfectInfoSG_iff_subsingleton`).
* Section 2.2 of `arXiv:2302.07151v1`: Kolmogorov trajectory law uniqueness and Eq. (2.1) bounds
  (`eq_sgTrajMeasure_of_map_frestrictLe`, `integral_sgTrajMeasure_zero`,
  `integral_sgTrajMeasure_step`, `abs_sgLimitingAvgPayoff_le`); Eq. (2.2), Lemma 1, and
  Proposition 1 (`isStochasticMatrix_sgPolicyMatrix`, `integral_sgEpochReward_stationary`,
  `tendsto_cesaroAvg_sgPolicyMatrix`, `sgPolicyMatrix_cesaro_identities`,
  `sgLimitingAvgPayoff_stationary_eq_cesaro`, `sgLimitingAvgPayoff_pureStationary_eq_cesaro`);
  Definition 3 and multichain verification theorems (`sgLowerValue_le_sgUpperValue`,
  `hasSGValueVector_of_isSGOptimalStrategyPair`, `sgLimitingAvgPayoff_ge_of_modified_bias`,
  `sgLimitingAvgPayoff_le_of_modified_bias`); and Eq. (2.3) MDP–SG payoff equivalences
  (`mdpLimitingAvgPayoff_eq_sgLimitingAvgPayoff`,
  `sgLimitingAvgPayoff_unit_eq_mdpLimitingAvgPayoff`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_07151

open Filter Finset Function MeasureTheory Preorder Matrix ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-! ### 1. Transition laws, strategy validity, and Definition 1 -/

section StrategyValidityAndPISG

universe u
variable {S : Type u} {A B : S → Type u} {q : ∀ s, A s → B s → S → ℝ}

/-- On a nonempty state space with nonempty action spaces, non-stopping and stopping stochastic
game transition laws are mutually exclusive. -/
theorem not_isSGTransitionLaw_and_isStoppingSGTransitionLaw [Fintype S] [Nonempty S]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)] :
    ¬ (IsSGTransitionLaw q ∧ IsStoppingSGTransitionLaw q) := by
  rintro ⟨hnonstop, hstop⟩; let s := Classical.arbitrary S
  linarith [hnonstop.sum_eq_one s (Classical.arbitrary (A s)) (Classical.arbitrary (B s)),
    hstop.sum_lt_one s (Classical.arbitrary (A s)) (Classical.arbitrary (B s))]

/-- A valid player-I semi-Markov rule induces a valid behavioral strategy. -/
theorem isSGBehavioral₁_semiMarkov [∀ s, Fintype (A s)] {σ₁ : S → ∀ s, ℕ → A s → ℝ}
    (hσ₁ : ∀ s₀ s n, IsProbDist (σ₁ s₀ s n)) :
    IsSGBehavioral₁ (sgSemiMarkovToBehavioral₁ (B := B) σ₁) := fun n h ↦ hσ₁ _ (sgCurrState h) n

/-- A valid player-II semi-Markov rule induces a valid behavioral strategy. -/
theorem isSGBehavioral₂_semiMarkov [∀ s, Fintype (B s)] {σ₂ : S → ∀ s, ℕ → B s → ℝ}
    (hσ₂ : ∀ s₀ s n, IsProbDist (σ₂ s₀ s n)) :
    IsSGBehavioral₂ (sgSemiMarkovToBehavioral₂ (A := A) σ₂) := fun n h ↦ hσ₂ _ (sgCurrState h) n

/-- Every valid stationary strategy of player I embeds as a valid behavioral strategy. -/
theorem isSGBehavioral₁_stationary [∀ s, Fintype (A s)] {f₁ : ∀ s, A s → ℝ}
    (hf₁ : IsSGStationary₁ f₁) : IsSGBehavioral₁ (sgStationaryToBehavioral₁ (B := B) f₁) :=
  fun _ h ↦ hf₁ (sgCurrState h)

/-- Every valid stationary strategy of player II embeds as a valid behavioral strategy. -/
theorem isSGBehavioral₂_stationary [∀ s, Fintype (B s)] {f₂ : ∀ s, B s → ℝ}
    (hf₂ : IsSGStationary₂ f₂) : IsSGBehavioral₂ (sgStationaryToBehavioral₂ (A := A) f₂) :=
  fun _ h ↦ hf₂ (sgCurrState h)

/-- Every initial-state-indexed family of stationary player-I strategies induces a valid
behavioral strategy. -/
theorem isSGBehavioral₁_semiStationary [∀ s, Fintype (A s)] {ξ₁ : S → ∀ s, A s → ℝ}
    (hξ₁ : ∀ s₀, IsSGStationary₁ (ξ₁ s₀)) :
    IsSGBehavioral₁ (sgSemiStationaryToBehavioral₁ (B := B) ξ₁) :=
  fun n h ↦ hξ₁ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h)

/-- Every initial-state-indexed family of stationary player-II strategies induces a valid
behavioral strategy. -/
theorem isSGBehavioral₂_semiStationary [∀ s, Fintype (B s)] {ξ₂ : S → ∀ s, B s → ℝ}
    (hξ₂ : ∀ s₀, IsSGStationary₂ (ξ₂ s₀)) :
    IsSGBehavioral₂ (sgSemiStationaryToBehavioral₂ (A := A) ξ₂) :=
  fun n h ↦ hξ₂ (h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).val (sgCurrState h)

/-- Every pure stationary decision rule `d : ∀ s, A s` induces a valid stationary strategy. -/
theorem isSGStationary_pure [∀ s, Fintype (A s)] (d : ∀ s, A s) :
    IsSGStationary₁ (sgPureStationary d) := by
  intro s; rw [isProbDist_iff]
  refine ⟨fun a ↦ ?_, by simpa using sum_sgPureStationary_mul d s (fun _ ↦ (1 : ℝ))⟩
  by_cases h : d s = a
  · subst h; simp
  · simp [sgPureStationary_apply_of_ne d h]

/-- Player-II alias confirming `sgPureStationary g` satisfies `IsSGStationary₂`. -/
theorem isSGStationary₂_pure [∀ s, Fintype (B s)] (g : ∀ s, B s) :
    IsSGStationary₂ (sgPureStationary g) := isSGStationary_pure g

/-- Every pure stationary strategy of player I induces a valid behavioral strategy. -/
theorem isSGBehavioral₁_pure [∀ s, Fintype (A s)] (f : ∀ s, A s) :
    IsSGBehavioral₁ (sgPureToBehavioral₁ (B := B) f) :=
  isSGBehavioral₁_stationary (isSGStationary_pure f)

/-- Every pure stationary strategy of player II induces a valid behavioral strategy. -/
theorem isSGBehavioral₂_pure [∀ s, Fintype (B s)] (g : ∀ s, B s) :
    IsSGBehavioral₂ (sgPureToBehavioral₂ (A := A) g) :=
  isSGBehavioral₂_stationary (isSGStationary₂_pure g)

/-- Every pure semi-stationary strategy of player I induces a valid behavioral strategy. -/
theorem isSGBehavioral₁_pureSemiStationary [∀ s, Fintype (A s)] (ξ₁ : S → ∀ s, A s) :
    IsSGBehavioral₁ (sgPureSemiStationaryToBehavioral₁ (B := B) ξ₁) :=
  isSGBehavioral₁_semiStationary fun s₀ ↦ isSGStationary_pure (ξ₁ s₀)

/-- Every pure semi-stationary strategy of player II induces a valid behavioral strategy. -/
theorem isSGBehavioral₂_pureSemiStationary [∀ s, Fintype (B s)] (ξ₂ : S → ∀ s, B s) :
    IsSGBehavioral₂ (sgPureSemiStationaryToBehavioral₂ (A := A) ξ₂) :=
  isSGBehavioral₂_semiStationary fun s₀ ↦ isSGStationary₂_pure (ξ₂ s₀)

/-- Every perfect-information stochastic game admits a disjoint cover `(S₁, S₂)` of `S` such that
`B s` is a subsingleton on `S₁` and `A s` is a subsingleton on `S₂`. -/
theorem exists_subsingleton_partition_of_isPerfectInfoSG [∀ s, Fintype (A s)]
    [∀ s, Fintype (B s)] (h : IsPerfectInfoSG A B) :
    ∃ S₁ S₂ : Set S, S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
      (∀ s ∈ S₁, Subsingleton (B s)) ∧ (∀ s ∈ S₂, Subsingleton (A s)) := by
  obtain ⟨S₁, S₂, huniv, hdisj, hB, hA⟩ := h
  exact ⟨S₁, S₂, huniv, hdisj,
    fun s hs ↦ Fintype.card_le_one_iff_subsingleton.mp (hB s hs).le,
    fun s hs ↦ Fintype.card_le_one_iff_subsingleton.mp (hA s hs).le⟩

/-- When `A s` and `B s` are finite and nonempty at every state `s`, `IsPerfectInfoSG A B` holds
if and only if at every state `s` either `B s` or `A s` is a subsingleton. -/
theorem isPerfectInfoSG_iff_subsingleton [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)] :
    IsPerfectInfoSG A B ↔ ∀ s : S, Subsingleton (B s) ∨ Subsingleton (A s) := by
  refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨S₁, S₂, huniv, _, hB, hA⟩ := exists_subsingleton_partition_of_isPerfectInfoSG h
    rcases (huniv ▸ Set.mem_univ s : s ∈ S₁ ∪ S₂) with hs₁ | hs₂
    · exact Or.inl (hB s hs₁)
    · exact Or.inr (hA s hs₂)
  · refine ⟨{s : S | Subsingleton (B s)}, {s : S | ¬ Subsingleton (B s)},
      Set.union_compl_self _, Set.disjoint_compl_right_iff_subset.mpr subset_rfl,
      fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have _ : Subsingleton (B s) := hs
      exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hs) Fintype.card_pos
    · rcases h s with hBs | hAs
      · exact (hs hBs).elim
      · have _ : Subsingleton (A s) := hAs
        exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hAs) Fintype.card_pos

/-- Equivalence between `IsPerfectInfoSGDecomp` (Definition 1) and the shared canonical
`ProbabilityTheory.IsPerfectInfoPartition` predicate from `PaperLib`. -/
theorem isPerfectInfoSGDecomp_iff_isPerfectInfoPartition [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)] (S₁ S₂ : Set S) :
    IsPerfectInfoSGDecomp (A := A) (B := B) S₁ S₂ ↔ IsPerfectInfoPartition A B S₁ S₂ := by
  rw [isPerfectInfoSGDecomp_iff, isPerfectInfoPartition_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall₂_congr fun s _ ↦ ⟨fun h ↦ Fintype.card_le_one_iff_subsingleton.mp h.le,
      fun h ↦ le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr h) Fintype.card_pos⟩
  · exact forall₂_congr fun s _ ↦ ⟨fun h ↦ Fintype.card_le_one_iff_subsingleton.mp h.le,
      fun h ↦ le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr h) Fintype.card_pos⟩

end StrategyValidityAndPISG

/-! ### 2. Kolmogorov trajectory measure, Proposition 1, and payoff bounds -/

section TrajectoryAndStationaryProofs

universe u
variable {S : Type u} [Fintype S] {A B : S → Type u} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
  {q : ∀ s, A s → B s → S → ℝ} {π₁ : SGBehavioral₁ S A B} {π₂ : SGBehavioral₂ S A B}
  {f₁ : ∀ s, A s → ℝ} {f₂ : ∀ s, B s → ℝ}

private lemma integral_pmf_bind_fintype {α β : Type u} [Fintype α] [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    ∫ b, g b ∂(p.bind f).toMeasure = ∑ a : α, (p a).toReal * ∫ b, g b ∂(f a).toMeasure := by
  let _ := Fintype.ofFinite β
  simp_rw [PMF.integral_eq_sum, smul_eq_mul, Finset.mul_sum]
  have hbind : ∀ b : β, ((p.bind f) b).toReal * g b =
      ∑ a : α, (p a).toReal * ((f a b).toReal * g b) := fun b ↦ by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, mul_assoc]
  simp_rw [hbind]; exact Finset.sum_comm

private lemma integral_pmf_map_fintype {α β : Type u} [Fintype α] [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (e : α → β) (g : β → ℝ) :
    ∫ b, g b ∂(p.map e).toMeasure = ∑ a : α, (p a).toReal * g (e a) := by
  let _ := Fintype.ofFinite β
  rw [← PMF.bind_pure_comp, integral_pmf_bind_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; classical
  rw [PMF.integral_eq_sum, Fintype.sum_eq_single (e a) (fun b hb ↦ by simp [PMF.pure_apply, hb])]
  simp [PMF.pure_apply]

private lemma integral_sgStepPMF (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (n : ℕ) (h : ∀ i : Finset.Iic n, SGTrajCoord S A B i)
    (G : SGTrajCoord S A B (n + 1) → ℝ) :
    ∫ z, G z ∂(sgStepPMF hq hπ₁ hπ₂ n h).toMeasure =
      let u := sgCurrState h
      ∑ a : A u, ∑ b : B u,
        π₁ n h a * π₂ n h b * ∑ s' : S, q u a b s' * G ⟨(⟨u, (a, b)⟩, s')⟩ := by
  rw [sgStepPMF_def]; dsimp only; rw [integral_pmf_bind_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [(hπ₁ n h).toReal_toPMF_apply a, integral_pmf_bind_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [(hπ₂ n h).toReal_toPMF_apply b, integral_pmf_map_fintype ((hq.isProbDist _ a b).toPMF),
    ← mul_assoc]
  congr 1; exact Finset.sum_congr rfl fun s' _ ↦ by rw [(hq.isProbDist _ a b).toReal_toPMF_apply s']

private noncomputable def sgInitPrefix (s : S) : ∀ i : Finset.Iic 0, SGTrajCoord S A B i :=
  (MeasurableEquiv.piUnique (fun i : Finset.Iic (0 : ℕ) ↦ SGTrajCoord S A B i.1)).symm
    (⟨s⟩ : SGTrajCoord S A B 0)

omit [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] in
private lemma sgInitPrefix_currState (s : S) :
    sgCurrState (sgInitPrefix (A := A) (B := B) s) = s := by
  have hp : sgInitPrefix (A := A) (B := B) s default = (⟨s⟩ : SGTrajCoord S A B 0) :=
    (MeasurableEquiv.piUnique (fun i : Finset.Iic (0 : ℕ) ↦
      SGTrajCoord S A B i.1)).apply_symm_apply (⟨s⟩ : SGTrajCoord S A B 0)
  have hdef : (default : Finset.Iic (0 : ℕ)) = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ :=
    Subsingleton.elim _ _
  have hel : ∀ (i : Finset.Iic (0 : ℕ)) (_ : i = ⟨0, Finset.mem_Iic.mpr le_rfl⟩),
      sgInitPrefix (A := A) (B := B) s i ≍
        sgInitPrefix (A := A) (B := B) s ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := by
    rintro _ rfl; exact HEq.rfl
  exact congrArg DiscreteSample.val (eq_of_heq ((hel default hdef).symm.trans (heq_of_eq hp)))

private lemma sgTrajMeasure_eq_traj (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (s : S) :
    sgTrajMeasure hq hπ₁ hπ₂ s = Kernel.traj (sgStepKernel hq hπ₁ hπ₂) 0 (sgInitPrefix s) := by
  rw [sgTrajMeasure_def, Kernel.trajMeasure,
    Measure.map_dirac' (MeasurableEquiv.measurable _) (⟨s⟩ : SGTrajCoord S A B 0),
    Measure.dirac_bind (Kernel.measurable _)]; rfl

private lemma sgTrajMeasure_map_frestrictLe (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (s : S) (n : ℕ) :
    (sgTrajMeasure hq hπ₁ hπ₂ s).map (Preorder.frestrictLe n) =
      Kernel.partialTraj (sgStepKernel hq hπ₁ hπ₂) 0 n (sgInitPrefix s) := by
  rw [sgTrajMeasure_eq_traj, Kernel.traj_map_frestrictLe_apply]

omit [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] in
private lemma measurable_comp_sgCurrState (k : ℕ) (v : S → ℝ) :
    Measurable (fun h : ∀ i : Finset.Iic k, SGTrajCoord S A B i ↦ v (sgCurrState h)) := by
  cases k with
  | zero =>
    exact (Measurable.of_discrete (f := fun z : SGTrajCoord S A B 0 ↦ v z.val)).comp
      (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0))
  | succ m =>
    exact (Measurable.of_discrete (f := fun z : SGTrajCoord S A B (m + 1) ↦ v z.val.2)).comp
      (measurable_pi_apply (⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (m + 1)))

omit [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] in
private lemma integral_sgCurrState_map {μ : Measure (∀ n, SGTrajCoord S A B n)}
    (k : ℕ) (v : S → ℝ) :
    ∫ h, v (sgCurrState h) ∂(μ.map (Preorder.frestrictLe k)) = ∫ ω, v (sgTrajStateAt k ω) ∂μ :=
  integral_map (μ := μ) (φ := Preorder.frestrictLe k) (measurable_frestrictLe k).aemeasurable
    (f := fun h ↦ v (sgCurrState h)) (measurable_comp_sgCurrState k v).aestronglyMeasurable

/-- Kolmogorov projective uniqueness for `sgTrajMeasure`: any measure `μ` on infinite trajectories
whose finite-prefix pushforwards match those of `sgTrajMeasure hq hπ₁ hπ₂ s` equals
`sgTrajMeasure hq hπ₁ hπ₂ s`. -/
theorem eq_sgTrajMeasure_of_map_frestrictLe (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (s : S) {μ : Measure (∀ n, SGTrajCoord S A B n)}
    (hμ : ∀ n, μ.map (Preorder.frestrictLe n) =
      (sgTrajMeasure hq hπ₁ hπ₂ s).map (Preorder.frestrictLe n)) :
    μ = sgTrajMeasure hq hπ₁ hπ₂ s := by
  let κ := sgStepKernel hq hπ₁ hπ₂
  let x₀ : ∀ i : Finset.Iic 0, SGTrajCoord S A B i := sgInitPrefix s
  have hproj : IsProjectiveLimit μ (inducedFamily fun n ↦ Kernel.partialTraj κ 0 n x₀) := by
    rw [isProjectiveLimit_nat_iff (Kernel.isProjectiveMeasureFamily_partialTraj κ x₀)]
    intro n; rw [hμ n, sgTrajMeasure_map_frestrictLe, inducedFamily_Iic]
  rw [sgTrajMeasure_eq_traj]; exact hproj.unique (Kernel.isProjectiveLimit_trajFun κ 0 x₀)

/-- Initial-state integral under `sgTrajMeasure hq hπ₁ hπ₂ s`: any function `v : S → ℝ` of the
time-`0` state integrates to `v s`. -/
theorem integral_sgTrajMeasure_zero (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (s : S) (v : S → ℝ) :
    ∫ ω, v (sgTrajStateAt 0 ω) ∂(sgTrajMeasure hq hπ₁ hπ₂ s) = v s := by
  rw [← integral_sgCurrState_map, sgTrajMeasure_map_frestrictLe, Kernel.partialTraj_self,
    Kernel.id_apply, integral_dirac, sgInitPrefix_currState]

/-- One-step integral identity for `sgTrajMeasure`: for every epoch `k : ℕ` and observable
`F : SGAdmissibleTriplet A B → S → ℝ` of the `(k + 1)`-st coordinate, its expectation equals the
iterated sum over `a ~ π₁ k h`, `b ~ π₂ k h`, and `s' ~ q (sgCurrState h) a b` integrated against
the finite-prefix law up to epoch `k`. -/
theorem integral_sgTrajMeasure_step (hq : IsSGTransitionLaw q) (hπ₁ : IsSGBehavioral₁ π₁)
    (hπ₂ : IsSGBehavioral₂ π₂) (s : S) (k : ℕ) (F : SGAdmissibleTriplet A B → S → ℝ) :
    ∫ ω, F (ω (k + 1)).val.1 (ω (k + 1)).val.2 ∂(sgTrajMeasure hq hπ₁ hπ₂ s) =
      ∫ h, (let u := sgCurrState h
        ∑ a : A u, ∑ b : B u, π₁ k h a * π₂ k h b * ∑ s' : S, q u a b s' * F ⟨u, (a, b)⟩ s')
        ∂((sgTrajMeasure hq hπ₁ hπ₂ s).map (Preorder.frestrictLe k)) := by
  have hmeas : Measurable (fun ω : ∀ n, SGTrajCoord S A B n ↦
      (Preorder.frestrictLe k ω, ω (k + 1))) :=
    (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
  have hmap := integral_map (μ := sgTrajMeasure hq hπ₁ hπ₂ s)
    (φ := fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) hmeas.aemeasurable
    (f := fun p : (∀ i : Finset.Iic k, SGTrajCoord S A B i) × SGTrajCoord S A B (k + 1) ↦
      F p.2.val.1 p.2.val.2) Measurable.of_discrete.aestronglyMeasurable
  rw [← hmap, sgTrajMeasure_def, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.integral_compProd Integrable.of_finite, ← sgTrajMeasure_def]
  exact integral_congr_ae (ae_of_all _ fun h ↦ by
    dsimp only; rw [sgStepKernel_apply, integral_sgStepPMF])

private lemma integral_sgEpochReward_succ_eq (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) (s : S) (k : ℕ) :
    ∫ ω, sgEpochReward r (k + 1) ω ∂(sgTrajMeasure hq hπ₁ hπ₂ s) =
      ∫ h, (let u := sgCurrState h; ∑ a : A u, ∑ b : B u, π₁ k h a * π₂ k h b * r u a b)
        ∂((sgTrajMeasure hq hπ₁ hπ₂ s).map (Preorder.frestrictLe k)) := by
  change ∫ ω, (let t : SGAdmissibleTriplet A B := (ω (k + 1)).val.1; r t.1 t.2.1 t.2.2)
    ∂(sgTrajMeasure hq hπ₁ hπ₂ s) = _
  rw [integral_sgTrajMeasure_step hq hπ₁ hπ₂ s k (fun t _ ↦ r t.1 t.2.1 t.2.2)]
  exact integral_congr_ae (ae_of_all _ fun h ↦ by
    simp only [← Finset.sum_mul, hq.sum_eq_one, one_mul])

private lemma abs_integral_sgEpochReward_le (hq : IsSGTransitionLaw q)
    {r : ∀ s, A s → B s → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hr : ∀ s a b, |r s a b| ≤ C)
    (s : S) (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) (m : ℕ) :
    |∫ ω, sgEpochReward r m ω ∂(sgTrajMeasure hq hπ₁ hπ₂ s)| ≤ C := by
  cases m with
  | zero => simp [hC0]
  | succ k =>
    have hpt : ∀ ω : ∀ n, SGTrajCoord S A B n, |sgEpochReward r (k + 1) ω| ≤ C := fun ω ↦ by
      rw [sgEpochReward_succ]; exact hr _ _ _
    have hint : Integrable (sgEpochReward r (k + 1)) (sgTrajMeasure hq hπ₁ hπ₂ s) := by
      refine Integrable.mono' (integrable_const C) ?_ (ae_of_all _ hpt)
      have hcomp : sgEpochReward r (k + 1) =
          (fun z : SGTrajCoord S A B (k + 1) ↦ r z.val.1.1 z.val.1.2.1 z.val.1.2.2) ∘
            fun ω : ∀ n, SGTrajCoord S A B n ↦ ω (k + 1) := rfl
      rw [hcomp]
      exact (Measurable.of_discrete.comp (measurable_pi_apply (k + 1))).aestronglyMeasurable
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hint.abs (integrable_const C) hpt).trans (by simp))

private lemma abs_cesaroEpochSum_le (hq : IsSGTransitionLaw q)
    {r : ∀ s, A s → B s → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hr : ∀ s a b, |r s a b| ≤ C)
    (s : S) (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) (n : ℕ) :
    |(n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
        ∫ ω, sgEpochReward r m ω ∂(sgTrajMeasure hq hπ₁ hπ₂ s)| ≤ C := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hC0]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m _ ↦ abs_integral_sgEpochReward_le hq hC0 hr s hπ₁ hπ₂ m))
      (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- The finite-horizon average expected reward sequence in Equation (2.1) is bounded above along
`Filter.atTop`. -/
theorem isBoundedUnder_le_sgCesaroPayoff (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (s : S) (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) :
    IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
        ∫ ω, sgEpochReward r m ω ∂(sgTrajMeasure hq hπ₁ hπ₂ s)) :=
  Filter.isBoundedUnder_of ⟨sgUniformRewardBound r, fun n ↦ (le_abs_self _).trans
    (abs_cesaroEpochSum_le hq (sgUniformRewardBound_nonneg r) (abs_le_sgUniformRewardBound r)
      s hπ₁ hπ₂ n)⟩

/-- The finite-horizon average expected reward sequence in Equation (2.1) is bounded below along
`Filter.atTop`. -/
theorem isBoundedUnder_ge_sgCesaroPayoff (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (s : S) (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) :
    IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
        ∫ ω, sgEpochReward r m ω ∂(sgTrajMeasure hq hπ₁ hπ₂ s)) :=
  Filter.isBoundedUnder_of ⟨-sgUniformRewardBound r, fun n ↦ neg_le_of_abs_le
    (abs_cesaroEpochSum_le hq (sgUniformRewardBound_nonneg r) (abs_le_sgUniformRewardBound r)
      s hπ₁ hπ₂ n)⟩

/-- Uniform absolute bound `|sgLimitingAvgPayoff hq r s hπ₁ hπ₂| ≤ C` whenever `|r s a b| ≤ C`
everywhere. -/
theorem abs_sgLimitingAvgPayoff_le (hq : IsSGTransitionLaw q) {r : ∀ s, A s → B s → ℝ} {C : ℝ}
    (hr : ∀ s a b, |r s a b| ≤ C) (s : S) (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) :
    |sgLimitingAvgPayoff hq r s hπ₁ hπ₂| ≤ C := by
  obtain ⟨a₀⟩ := (hπ₁ 0 (sgInitPrefix s)).nonempty
  obtain ⟨b₀⟩ := (hπ₂ 0 (sgInitPrefix s)).nonempty
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hr (sgCurrState (sgInitPrefix s)) a₀ b₀)
  have hbdd := abs_cesaroEpochSum_le hq hC0 hr s hπ₁ hπ₂
  have hc_pos : Tendsto (fun _ : ℕ ↦ C) atTop (𝓝 C) := tendsto_const_nhds
  have hc_neg : Tendsto (fun _ : ℕ ↦ -C) atTop (𝓝 (-C)) := tendsto_const_nhds
  rw [sgLimitingAvgPayoff_def, abs_le]
  exact ⟨hc_neg.liminf_eq ▸ Filter.liminf_le_liminf
      (Eventually.of_forall fun n ↦ neg_le_of_abs_le (hbdd n)) hc_neg.isBoundedUnder_ge
      (isBoundedUnder_le_sgCesaroPayoff hq r s hπ₁ hπ₂).isCobounded_ge,
    hc_pos.liminf_eq ▸ Filter.liminf_le_liminf
      (Eventually.of_forall fun n ↦ (le_abs_self _).trans (hbdd n))
      (isBoundedUnder_ge_sgCesaroPayoff hq r s hπ₁ hπ₂) hc_pos.isCoboundedUnder_ge⟩

/-- Uniform bound `|sgLimitingAvgPayoff hq r s hπ₁ hπ₂| ≤ sgUniformRewardBound r`. -/
theorem abs_sgLimitingAvgPayoff_le_uniformBound (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ)
    (s : S) (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) :
    |sgLimitingAvgPayoff hq r s hπ₁ hπ₂| ≤ sgUniformRewardBound r :=
  abs_sgLimitingAvgPayoff_le hq (abs_le_sgUniformRewardBound r) s hπ₁ hπ₂

/-- Exact linearity equivalence matching Equation (2.1) (`PISG.tex:166`): exchanging expectation and
finite horizon sum yields the same limiting average payoff. -/
theorem sgLimitingAvgPayoff_eq_liminf_integral_sum (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) (s : S) (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) :
    sgLimitingAvgPayoff hq r s hπ₁ hπ₂ =
      Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∫ ω, (∑ m ∈ Finset.Icc 1 n, sgEpochReward r m ω) ∂(sgTrajMeasure hq hπ₁ hπ₂ s))
        Filter.atTop := by
  rw [sgLimitingAvgPayoff_def]
  congr 1; ext n; congr 1
  have hint : ∀ m : ℕ, Integrable (sgEpochReward r m) (sgTrajMeasure hq hπ₁ hπ₂ s) := fun m ↦ by
    cases m with
    | zero => exact integrable_const 0
    | succ k =>
      refine Integrable.mono' (integrable_const (sgUniformRewardBound r)) ?_
        (ae_of_all _ fun ω ↦ by rw [sgEpochReward_succ]; exact abs_le_sgUniformRewardBound r _ _ _)
      have hcomp : sgEpochReward r (k + 1) =
          (fun z : SGTrajCoord S A B (k + 1) ↦ r z.val.1.1 z.val.1.2.1 z.val.1.2.2) ∘
            fun ω : ∀ n, SGTrajCoord S A B n ↦ ω (k + 1) := rfl
      rw [hcomp]
      exact (Measurable.of_discrete.comp (measurable_pi_apply (k + 1))).aestronglyMeasurable
  have hsum : ∀ t : Finset ℕ,
      Integrable (fun ω ↦ ∑ m ∈ t, sgEpochReward r m ω) (sgTrajMeasure hq hπ₁ hπ₂ s) ∧
        ∫ ω, (∑ m ∈ t, sgEpochReward r m ω) ∂(sgTrajMeasure hq hπ₁ hπ₂ s) =
          ∑ m ∈ t, ∫ ω, sgEpochReward r m ω ∂(sgTrajMeasure hq hπ₁ hπ₂ s) := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  rw [(hsum _).2]

/-- For a valid transition law `q` and stationary strategies `(f₁, f₂)`, `sgPolicyMatrix q f₁ f₂`
is row-stochastic. -/
theorem isStochasticMatrix_sgPolicyMatrix (hq : IsSGTransitionLaw q) (hf₁ : IsSGStationary₁ f₁)
    (hf₂ : IsSGStationary₂ f₂) : IsStochasticMatrix (sgPolicyMatrix q f₁ f₂) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    mul_nonneg (mul_nonneg ((hf₁ s).nonneg a) ((hf₂ s).nonneg b)) (hq.nonneg s a b s'), fun s ↦ ?_⟩
  simp only [sgPolicyMatrix_apply]
  rw [Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)]
  simp_rw [← Finset.mul_sum, hq.sum_eq_one, mul_one, ← Finset.mul_sum, (hf₂ s).sum_eq_one,
    mul_one, (hf₁ s).sum_eq_one]

private lemma integral_sgTrajStateAt_stationary [DecidableEq S] (hq : IsSGTransitionLaw q)
    (hf₁ : IsSGStationary₁ f₁) (hf₂ : IsSGStationary₂ f₂) (s : S) :
    ∀ (k : ℕ) (v : S → ℝ),
      ∫ ω, v (sgTrajStateAt k ω)
        ∂(sgTrajMeasure hq (isSGBehavioral₁_stationary hf₁) (isSGBehavioral₂_stationary hf₂) s) =
      ((sgPolicyMatrix q f₁ f₂ ^ k) *ᵥ v) s
  | 0, v => by rw [integral_sgTrajMeasure_zero, pow_zero, one_mulVec]
  | k + 1, v => by
    let μ := sgTrajMeasure hq (isSGBehavioral₁_stationary hf₁) (isSGBehavioral₂_stationary hf₂) s
    change ∫ ω, v ((ω (k + 1)).val.2) ∂μ = ((sgPolicyMatrix q f₁ f₂ ^ (k + 1)) *ᵥ v) s
    rw [integral_sgTrajMeasure_step hq (isSGBehavioral₁_stationary hf₁)
      (isSGBehavioral₂_stationary hf₂) s k (fun _ s' ↦ v s')]
    have hstep : (fun h : ∀ i : Finset.Iic k, SGTrajCoord S A B i ↦
        let u := sgCurrState h
        ∑ a : A u, ∑ b : B u, sgStationaryToBehavioral₁ (B := B) f₁ k h a *
          sgStationaryToBehavioral₂ (A := A) f₂ k h b * ∑ s' : S, q u a b s' * v s') =
        fun h ↦ (sgPolicyMatrix q f₁ f₂ *ᵥ v) (sgCurrState h) := by
      ext h
      simp only [sgStationaryToBehavioral₁_apply, sgStationaryToBehavioral₂_apply, mulVec,
        dotProduct, sgPolicyMatrix_apply, Finset.sum_mul, Finset.mul_sum]
      rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
      exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm
    rw [hstep, integral_sgCurrState_map,
      integral_sgTrajStateAt_stationary hq hf₁ hf₂ s k (sgPolicyMatrix q f₁ f₂ *ᵥ v),
      mulVec_mulVec, ← pow_succ]

/-- Multi-step expected stage reward identity under stationary strategies `(f₁, f₂)` (Equation
(2.2)): at every epoch `k`, the expected reward at coordinate `k + 1` starting from `s` equals
`((sgPolicyMatrix q f₁ f₂ ^ k) *ᵥ sgPolicyReward r f₁ f₂) s`. -/
theorem integral_sgEpochReward_stationary [DecidableEq S] (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) (hf₁ : IsSGStationary₁ f₁) (hf₂ : IsSGStationary₂ f₂) (s : S)
    (k : ℕ) : ∫ ω, sgEpochReward r (k + 1) ω
      ∂(sgTrajMeasure hq (isSGBehavioral₁_stationary hf₁) (isSGBehavioral₂_stationary hf₂) s) =
      ((sgPolicyMatrix q f₁ f₂ ^ k) *ᵥ sgPolicyReward r f₁ f₂) s := by
  rw [integral_sgEpochReward_succ_eq]
  have hrew : (fun h : ∀ i : Finset.Iic k, SGTrajCoord S A B i ↦
      let u := sgCurrState h
      ∑ a : A u, ∑ b : B u, sgStationaryToBehavioral₁ (B := B) f₁ k h a *
        sgStationaryToBehavioral₂ (A := A) f₂ k h b * r u a b) =
      fun h ↦ sgPolicyReward r f₁ f₂ (sgCurrState h) := by
    ext h; simp [sgPolicyReward_apply]
  rw [hrew, integral_sgCurrState_map]
  exact integral_sgTrajStateAt_stationary hq hf₁ hf₂ s k (sgPolicyReward r f₁ f₂)

/-- Kemeny–Snell Cesàro convergence for the stationary policy matrix `Q(f₁, f₂)` (Lemma 1). -/
theorem tendsto_cesaroAvg_sgPolicyMatrix [DecidableEq S] (hq : IsSGTransitionLaw q)
    (hf₁ : IsSGStationary₁ f₁) (hf₂ : IsSGStationary₂ f₂) :
    Tendsto (fun n : ℕ ↦ cesaroAvgMatrix (sgPolicyMatrix q f₁ f₂) n) atTop
      (𝓝 (cesaroLimitMatrix (sgPolicyMatrix q f₁ f₂))) :=
  tendsto_cesaroAvgMatrix (isStochasticMatrix_sgPolicyMatrix hq hf₁ hf₂)

/-- Kemeny–Snell stochasticity and absorbing projection identities for `Q^*(f₁, f₂)` (Lemma 1). -/
theorem sgPolicyMatrix_cesaro_identities [DecidableEq S] (hq : IsSGTransitionLaw q)
    (hf₁ : IsSGStationary₁ f₁) (hf₂ : IsSGStationary₂ f₂) :
    let Q := sgPolicyMatrix q f₁ f₂
    let Qstar := cesaroLimitMatrix Q
    IsStochasticMatrix Qstar ∧ Q * Qstar = Qstar ∧ Qstar * Q = Qstar ∧ Qstar * Qstar = Qstar := by
  have hQ := isStochasticMatrix_sgPolicyMatrix hq hf₁ hf₂
  exact ⟨isStochasticMatrix_cesaroLimitMatrix hQ, mul_cesaroLimitMatrix hQ,
    cesaroLimitMatrix_mul hQ, cesaroLimitMatrix_mul_self hQ⟩

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, g m = ∑ k ∈ Finset.range n, g (k + 1) := by
  symm; refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk; have hk' := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h; omega
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Stationary Cesàro payoff formula (Proposition 1 for general stationary strategies). -/
theorem sgLimitingAvgPayoff_stationary_eq_cesaro [DecidableEq S] (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) (hf₁ : IsSGStationary₁ f₁) (hf₂ : IsSGStationary₂ f₂) (s : S) :
    sgLimitingAvgPayoff hq r s (isSGBehavioral₁_stationary hf₁)
        (isSGBehavioral₂_stationary hf₂) =
      (cesaroLimitMatrix (sgPolicyMatrix q f₁ f₂) *ᵥ sgPolicyReward r f₁ f₂) s := by
  have hQ := isStochasticMatrix_sgPolicyMatrix hq hf₁ hf₂
  have htend : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        (sgPolicyMatrix q f₁ f₂ ^ k *ᵥ sgPolicyReward r f₁ f₂)) s)
      atTop (𝓝 ((cesaroLimitMatrix (sgPolicyMatrix q f₁ f₂) *ᵥ sgPolicyReward r f₁ f₂) s)) :=
    (tendsto_pi_nhds.mp (tendsto_inv_nsmul_sum_pow_mulVec hQ (sgPolicyReward r f₁ f₂))) s
  have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
      ∫ ω, sgEpochReward r m ω
        ∂(sgTrajMeasure hq (isSGBehavioral₁_stationary hf₁) (isSGBehavioral₂_stationary hf₂) s)) =
      fun n : ℕ ↦ ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        (sgPolicyMatrix q f₁ f₂ ^ k *ᵥ sgPolicyReward r f₁ f₂)) s := by
    ext n; rw [sum_Icc_one_eq_sum_range, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    simp_rw [integral_sgEpochReward_stationary hq r hf₁ hf₂ s]
  rw [sgLimitingAvgPayoff_def, heq]; exact htend.liminf_eq

/-- Pure-stationary Cesàro payoff formula (Proposition 1). -/
theorem sgLimitingAvgPayoff_pureStationary_eq_cesaro [DecidableEq S] (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) (f : ∀ s, A s) (g : ∀ s, B s) (s : S) :
    sgLimitingAvgPayoff hq r s (isSGBehavioral₁_pure f) (isSGBehavioral₂_pure g) =
      (cesaroLimitMatrix (sgPolicyMatrix q (sgPureStationary f) (sgPureStationary g)) *ᵥ
        sgPolicyReward r (sgPureStationary f) (sgPureStationary g)) s :=
  sgLimitingAvgPayoff_stationary_eq_cesaro hq r (isSGStationary_pure f) (isSGStationary₂_pure g) s

/-- Direct time-average limit-inferior representation matching Equation (2.2) (`PISG.tex:173`). -/
theorem sgLimitingAvgPayoff_stationary_eq_liminf_mulVec [DecidableEq S] (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) (hf₁ : IsSGStationary₁ f₁) (hf₂ : IsSGStationary₂ f₂) (s : S) :
    sgLimitingAvgPayoff hq r s (isSGBehavioral₁_stationary hf₁)
        (isSGBehavioral₂_stationary hf₂) =
      Filter.liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n,
        ((sgPolicyMatrix q f₁ f₂ ^ m) *ᵥ sgPolicyReward r f₁ f₂) s) Filter.atTop := by
  rw [sgLimitingAvgPayoff_def]
  congr 1; ext n; congr 1
  rw [sum_Icc_one_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ integral_sgEpochReward_stationary hq r hf₁ hf₂ s m

end TrajectoryAndStationaryProofs

/-! ### 3. Game values, optimal strategy pairs, and multichain behavioral verification bounds -/

section ValuesAndVerification

universe u
variable {S : Type u} [Fintype S] {A B : S → Type u} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
  {q : ∀ s, A s → B s → S → ℝ}

/-- Every player-II payoff slice `{φ(s, π₁, π₂) : π₂ ∈ Π₂}` is bounded below. -/
theorem bddBelow_sgPayoffSlice_right (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (s : S)
    {π₁ : SGBehavioral₁ S A B} (hπ₁ : IsSGBehavioral₁ π₁) :
    BddBelow {w : ℝ | ∃ (π₂ : SGBehavioral₂ S A B) (hπ₂ : IsSGBehavioral₂ π₂),
      w = sgLimitingAvgPayoff hq r s hπ₁ hπ₂} :=
  ⟨-sgUniformRewardBound r, fun _ ⟨_, hπ₂, hw⟩ ↦
    hw ▸ neg_le_of_abs_le (abs_sgLimitingAvgPayoff_le_uniformBound hq r s hπ₁ hπ₂)⟩

/-- Every player-I payoff slice `{φ(s, π₁, π₂) : π₁ ∈ Π₁}` is bounded above. -/
theorem bddAbove_sgPayoffSlice_left (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (s : S)
    {π₂ : SGBehavioral₂ S A B} (hπ₂ : IsSGBehavioral₂ π₂) :
    BddAbove {w : ℝ | ∃ (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁),
      w = sgLimitingAvgPayoff hq r s hπ₁ hπ₂} :=
  ⟨sgUniformRewardBound r, fun _ ⟨_, hπ₁, hw⟩ ↦
    hw ▸ (le_abs_self _).trans (abs_sgLimitingAvgPayoff_le_uniformBound hq r s hπ₁ hπ₂)⟩

/-- Weak minimax inequality `sgLowerValue hq r s ≤ sgUpperValue hq r s` when action spaces are
nonempty at every state. -/
theorem sgLowerValue_le_sgUpperValue [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (hq : IsSGTransitionLaw q) (r : ∀ s, A s → B s → ℝ) (s : S) :
    sgLowerValue hq r s ≤ sgUpperValue hq r s := by
  have hf₀ := isSGBehavioral₁_pure (B := B) (fun u ↦ Classical.arbitrary (A u))
  have hg₀ := isSGBehavioral₂_pure (A := A) (fun u ↦ Classical.arbitrary (B u))
  rw [sgLowerValue_def, sgUpperValue_def]
  refine csSup_le ⟨_, ⟨_, hf₀, rfl⟩⟩ fun _ ⟨π₁, hπ₁, h₁⟩ ↦ h₁ ▸ ?_
  refine le_csInf ⟨_, ⟨_, hg₀, rfl⟩⟩ fun _ ⟨π₂, hπ₂, h₂⟩ ↦ h₂ ▸ ?_
  exact (csInf_le (bddBelow_sgPayoffSlice_right hq r s hπ₁) ⟨π₂, hπ₂, rfl⟩).trans
    (le_csSup (bddAbove_sgPayoffSlice_left hq r s hπ₂) ⟨π₁, hπ₁, rfl⟩)

/-- Any optimal behavioral strategy pair `(π₁*, π₂*)` with respect to `φ` establishes that `φ` is
the value vector of the game (`HasSGValueVector hq r φ`). -/
theorem hasSGValueVector_of_isSGOptimalStrategyPair (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) {π₁star : SGBehavioral₁ S A B} {π₂star : SGBehavioral₂ S A B}
    {hπ₁star : IsSGBehavioral₁ π₁star} {hπ₂star : IsSGBehavioral₂ π₂star} {φ : S → ℝ}
    (hopt : IsSGOptimalStrategyPair hq r hπ₁star hπ₂star φ) : HasSGValueVector hq r φ := by
  intro s; obtain ⟨hle, hge⟩ := hopt s
  have hlow_ub (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁) :=
    (csInf_le (bddBelow_sgPayoffSlice_right hq r s hπ₁) ⟨π₂star, hπ₂star, rfl⟩).trans (hle π₁ hπ₁)
  have hupp_lb (π₂ : SGBehavioral₂ S A B) (hπ₂ : IsSGBehavioral₂ π₂) :=
    (hge π₂ hπ₂).trans (le_csSup (bddAbove_sgPayoffSlice_left hq r s hπ₂) ⟨π₁star, hπ₁star, rfl⟩)
  have hinf_star := le_antisymm (hlow_ub π₁star hπ₁star)
    (le_csInf ⟨_, ⟨π₂star, hπ₂star, rfl⟩⟩ fun _ ⟨π₂, hπ₂, hw⟩ ↦ hw ▸ hge π₂ hπ₂)
  have hsup_star : sSup {w : ℝ | ∃ (π₁ : SGBehavioral₁ S A B) (hπ₁ : IsSGBehavioral₁ π₁),
      w = sgLimitingAvgPayoff hq r s hπ₁ hπ₂star} = φ s :=
    le_antisymm (csSup_le ⟨_, ⟨π₁star, hπ₁star, rfl⟩⟩ fun _ ⟨π₁, hπ₁, hw⟩ ↦ hw ▸ hle π₁ hπ₁)
      (hupp_lb π₂star hπ₂star)
  exact ⟨le_antisymm (sgLowerValue_def hq r s ▸ csSup_le ⟨_, ⟨π₁star, hπ₁star, rfl⟩⟩
      fun _ ⟨π₁, hπ₁, hv⟩ ↦ hv ▸ hlow_ub π₁ hπ₁)
    (sgLowerValue_def hq r s ▸ hinf_star ▸
      le_csSup ⟨φ s, fun _ ⟨π₁, hπ₁, hv⟩ ↦ hv ▸ hlow_ub π₁ hπ₁⟩ ⟨π₁star, hπ₁star, rfl⟩),
    le_antisymm (sgUpperValue_def hq r s ▸ hsup_star ▸
      csInf_le ⟨φ s, fun _ ⟨π₂, hπ₂, hv⟩ ↦ hv ▸ hupp_lb π₂ hπ₂⟩ ⟨π₂star, hπ₂star, rfl⟩)
    (sgUpperValue_def hq r s ▸ le_csInf ⟨_, ⟨π₂star, hπ₂star, rfl⟩⟩
      fun _ ⟨π₂, hπ₂, hv⟩ ↦ hv ▸ hupp_lb π₂ hπ₂)⟩

omit [∀ s, Fintype (A s)] [∀ s, Fintype (B s)] in
private lemma abs_integral_state_sub_le {μ : Measure (∀ n, SGTrajCoord S A B n)}
    [IsProbabilityMeasure μ] (w : S → ℝ) (n : ℕ) (s : S) :
    |∫ ω, w (sgTrajStateAt n ω) ∂μ - w s| ≤ 2 * ‖w‖ := by
  have hw_pt : ∀ x : S, |w x| ≤ ‖w‖ := fun x ↦ Real.norm_eq_abs (w x) ▸ norm_le_pi_norm w x
  have hint : Integrable (fun ω ↦ w (sgTrajStateAt n ω)) μ := by
    refine Integrable.mono' (integrable_const ‖w‖) ?_ (ae_of_all _ fun _ ↦ hw_pt _)
    have hcomp : (fun ω : ∀ m, SGTrajCoord S A B m ↦ w (sgTrajStateAt n ω)) =
        (fun h : ∀ i : Finset.Iic n, SGTrajCoord S A B i ↦ w (sgCurrState h)) ∘
          Preorder.frestrictLe n := rfl
    rw [hcomp]
    exact ((measurable_comp_sgCurrState n w).comp (measurable_frestrictLe n)).aestronglyMeasurable
  have hint_le : |∫ ω, w (sgTrajStateAt n ω) ∂μ| ≤ ‖w‖ :=
    abs_integral_le_integral_abs.trans
      ((integral_mono hint.abs (integrable_const ‖w‖) fun _ ↦ hw_pt _).trans (by simp))
  linarith [abs_sub (∫ ω, w (sgTrajStateAt n ω) ∂μ) (w s), hw_pt s]

private lemma tendsto_inv_nat_mul_const (C : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C) atTop (𝓝 0) := by
  simpa only [Function.comp_def, zero_mul] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C

private lemma integral_sgEpochReward_add_bias_diff (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) (w : S → ℝ) {π₁ : SGBehavioral₁ S A B} {π₂ : SGBehavioral₂ S A B}
    (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) (s : S) (k : ℕ) :
    let μ := sgTrajMeasure hq hπ₁ hπ₂ s
    ∫ ω, sgEpochReward r (k + 1) ω ∂μ +
      (∫ ω, w (sgTrajStateAt (k + 1) ω) ∂μ - ∫ ω, w (sgTrajStateAt k ω) ∂μ) =
      ∫ h, (let u := sgCurrState h
        ∑ a : A u, ∑ b : B u, π₁ k h a * π₂ k h b * (r u a b + ∑ s' : S, q u a b s' * w s' - w u))
        ∂((sgTrajMeasure hq hπ₁ hπ₂ s).map (Preorder.frestrictLe k)) := by
  intro μ
  have hE_w1 : ∫ ω, w (sgTrajStateAt (k + 1) ω) ∂μ =
      ∫ h, (let u := sgCurrState h
        ∑ a : A u, ∑ b : B u, π₁ k h a * π₂ k h b * ∑ s' : S, q u a b s' * w s')
        ∂(μ.map (Preorder.frestrictLe k)) :=
    integral_sgTrajMeasure_step hq hπ₁ hπ₂ s k (fun _ s' ↦ w s')
  rw [integral_sgEpochReward_succ_eq, hE_w1, ← integral_sgCurrState_map (μ := μ) k w,
    ← add_sub_assoc, ← integral_add Integrable.of_finite Integrable.of_finite,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only
  have hw_u : ∑ a : A (sgCurrState h), ∑ b : B (sgCurrState h),
      π₁ k h a * π₂ k h b * w (sgCurrState h) = w (sgCurrState h) := by
    simp_rw [← Finset.sum_mul]; simp_rw [← Finset.mul_sum, (hπ₂ k h).sum_eq_one, mul_one]
    rw [(hπ₁ k h).sum_eq_one, one_mul]
  nth_rw 1 [← hw_u]; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [mul_sub, mul_add]

/-- **Lower behavioral-strategy verification theorem (modified multichain bias)**: if a stationary
player-I strategy `f₁` and vectors `φ, w : S → ℝ` satisfy
`φ s ≤ ∑ a, f₁ s a * ∑ s', q s a b s' * φ s'` and
`φ s ≤ ∑ a, f₁ s a * (r s a b + ∑ s', q s a b s' * w s' - w s)` for every `s : S` and `b : B s`,
then `φ s ≤ sgLimitingAvgPayoff hq r s (isSGBehavioral₁_stationary hf₁) hπ₂` against **every**
player-II behavioral strategy `π₂`. -/
theorem sgLimitingAvgPayoff_ge_of_modified_bias (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) {f₁ : ∀ s, A s → ℝ} (hf₁ : IsSGStationary₁ f₁) {φ w : S → ℝ}
    (hφ : ∀ s (b : B s), φ s ≤ ∑ a : A s, f₁ s a * ∑ s', q s a b s' * φ s')
    (hw : ∀ s (b : B s), φ s ≤ ∑ a : A s, f₁ s a * (r s a b + ∑ s', q s a b s' * w s' - w s))
    {π₂ : SGBehavioral₂ S A B} (hπ₂ : IsSGBehavioral₂ π₂) (s : S) :
    φ s ≤ sgLimitingAvgPayoff hq r s (isSGBehavioral₁_stationary hf₁) hπ₂ := by
  let hπ₁ := isSGBehavioral₁_stationary (B := B) hf₁
  let μ := sgTrajMeasure hq hπ₁ hπ₂ s
  have hsubm : ∀ k : ℕ, φ s ≤ ∫ ω, φ (sgTrajStateAt k ω) ∂μ := fun k ↦ by
    induction k with
    | zero => rw [integral_sgTrajMeasure_zero]
    | succ k ih =>
      refine ih.trans ?_; rw [← integral_sgCurrState_map (μ := μ) k φ]
      change _ ≤ ∫ ω, φ ((ω (k + 1)).val.2) ∂μ
      rw [integral_sgTrajMeasure_step hq hπ₁ hπ₂ s k (fun _ s' ↦ φ s')]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun h ↦ ?_
      let u := sgCurrState h
      calc
        φ u = ∑ b : B u, π₂ k h b * φ u := by rw [← Finset.sum_mul, (hπ₂ k h).sum_eq_one, one_mul]
        _ ≤ ∑ b : B u, π₂ k h b * (∑ a : A u, f₁ u a * ∑ s' : S, q u a b s' * φ s') :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hφ u b) ((hπ₂ k h).nonneg b)
        _ = ∑ a : A u, ∑ b : B u, f₁ u a * π₂ k h b * ∑ s' : S, q u a b s' * φ s' := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun s' _ ↦ by rw [← mul_assoc, mul_comm (π₂ k h b)]
  have hstep : ∀ k : ℕ, φ s ≤ ∫ ω, sgEpochReward r (k + 1) ω ∂μ +
      (∫ ω, w (sgTrajStateAt (k + 1) ω) ∂μ - ∫ ω, w (sgTrajStateAt k ω) ∂μ) := fun k ↦ by
    refine (hsubm k).trans ?_
    rw [← integral_sgCurrState_map (μ := μ) k φ,
      integral_sgEpochReward_add_bias_diff hq r w hπ₁ hπ₂ s k]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun h ↦ ?_
    let u := sgCurrState h
    calc
      φ u = ∑ b : B u, π₂ k h b * φ u := by rw [← Finset.sum_mul, (hπ₂ k h).sum_eq_one, one_mul]
      _ ≤ ∑ b : B u, π₂ k h b *
          (∑ a : A u, f₁ u a * (r u a b + ∑ s' : S, q u a b s' * w s' - w u)) :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hw u b) ((hπ₂ k h).nonneg b)
      _ = ∑ a : A u, ∑ b : B u, f₁ u a * π₂ k h b *
          (r u a b + ∑ s' : S, q u a b s' * w s' - w u) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [← mul_assoc, mul_comm (π₂ k h b)]
  have htel : ∀ n : ℕ, (n : ℝ) * φ s ≤ (∑ m ∈ Finset.Icc 1 n, ∫ ω, sgEpochReward r m ω ∂μ) +
      (∫ ω, w (sgTrajStateAt n ω) ∂μ - w s) := fun n ↦ by
    rw [sum_Icc_one_eq_sum_range]; induction n with
    | zero => rw [Finset.sum_range_zero, integral_sgTrajMeasure_zero]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith [hstep n]
  have hev : ∀ᶠ n : ℕ in atTop, φ s - (n : ℝ)⁻¹ * (2 * ‖w‖) ≤
      (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n, ∫ ω, sgEpochReward r m ω ∂μ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hw_bd := (le_abs_self _).trans (abs_integral_state_sub_le (μ := μ) w n s)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [htel n] : (n : ℝ) * φ s - 2 * ‖w‖ ≤
        ∑ m ∈ Finset.Icc 1 n, ∫ ω, sgEpochReward r m ω ∂μ) (inv_nonneg.mpr hn_pos.le)
    rwa [mul_sub, inv_mul_cancel_left₀ hn_pos.ne'] at hmul
  have htend_lhs : Tendsto (fun n : ℕ ↦ φ s - (n : ℝ)⁻¹ * (2 * ‖w‖)) atTop (𝓝 (φ s)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_inv_nat_mul_const (2 * ‖w‖))
  rw [sgLimitingAvgPayoff_def, ← htend_lhs.liminf_eq]
  exact Filter.liminf_le_liminf hev htend_lhs.isBoundedUnder_ge
    (isBoundedUnder_le_sgCesaroPayoff hq r s hπ₁ hπ₂).isCobounded_ge

/-- **Upper behavioral-strategy verification theorem (modified multichain bias)**: if a stationary
player-II strategy `f₂` and vectors `φ, w : S → ℝ` satisfy
`∑ b, f₂ s b * ∑ s', q s a b s' * φ s' ≤ φ s` and
`∑ b, f₂ s b * (r s a b + ∑ s', q s a b s' * w s' - w s) ≤ φ s` for every `s : S` and `a : A s`,
then `sgLimitingAvgPayoff hq r s hπ₁ (isSGBehavioral₂_stationary hf₂) ≤ φ s` against **every**
player-I behavioral strategy `π₁`. -/
theorem sgLimitingAvgPayoff_le_of_modified_bias (hq : IsSGTransitionLaw q)
    (r : ∀ s, A s → B s → ℝ) {f₂ : ∀ s, B s → ℝ} (hf₂ : IsSGStationary₂ f₂) {φ w : S → ℝ}
    (hφ : ∀ s (a : A s), ∑ b : B s, f₂ s b * ∑ s', q s a b s' * φ s' ≤ φ s)
    (hw : ∀ s (a : A s), ∑ b : B s, f₂ s b * (r s a b + ∑ s', q s a b s' * w s' - w s) ≤ φ s)
    {π₁ : SGBehavioral₁ S A B} (hπ₁ : IsSGBehavioral₁ π₁) (s : S) :
    sgLimitingAvgPayoff hq r s hπ₁ (isSGBehavioral₂_stationary hf₂) ≤ φ s := by
  let hπ₂ := isSGBehavioral₂_stationary (A := A) hf₂
  let μ := sgTrajMeasure hq hπ₁ hπ₂ s
  have hsupm : ∀ k : ℕ, ∫ ω, φ (sgTrajStateAt k ω) ∂μ ≤ φ s := fun k ↦ by
    induction k with
    | zero => rw [integral_sgTrajMeasure_zero]
    | succ k ih =>
      refine le_trans ?_ ih; rw [← integral_sgCurrState_map (μ := μ) k φ]
      change ∫ ω, φ ((ω (k + 1)).val.2) ∂μ ≤ _
      rw [integral_sgTrajMeasure_step hq hπ₁ hπ₂ s k (fun _ s' ↦ φ s')]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun h ↦ ?_
      let u := sgCurrState h
      calc
        (∑ a : A u, ∑ b : B u, π₁ k h a * f₂ u b * ∑ s' : S, q u a b s' * φ s')
            = ∑ a : A u, π₁ k h a * (∑ b : B u, f₂ u b * ∑ s' : S, q u a b s' * φ s') :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
        _ ≤ ∑ a : A u, π₁ k h a * φ u :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hφ u a) ((hπ₁ k h).nonneg a)
        _ = φ u := by rw [← Finset.sum_mul, (hπ₁ k h).sum_eq_one, one_mul]
  have hstep : ∀ k : ℕ, ∫ ω, sgEpochReward r (k + 1) ω ∂μ +
      (∫ ω, w (sgTrajStateAt (k + 1) ω) ∂μ - ∫ ω, w (sgTrajStateAt k ω) ∂μ) ≤ φ s := fun k ↦ by
    refine le_trans ?_ (hsupm k)
    rw [← integral_sgCurrState_map (μ := μ) k φ,
      integral_sgEpochReward_add_bias_diff hq r w hπ₁ hπ₂ s k]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun h ↦ ?_
    let u := sgCurrState h
    calc
      (∑ a : A u, ∑ b : B u, π₁ k h a * f₂ u b *
          (r u a b + ∑ s' : S, q u a b s' * w s' - w u))
          = ∑ a : A u, π₁ k h a *
              (∑ b : B u, f₂ u b * (r u a b + ∑ s' : S, q u a b s' * w s' - w u)) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
      _ ≤ ∑ a : A u, π₁ k h a * φ u :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hw u a) ((hπ₁ k h).nonneg a)
      _ = φ u := by rw [← Finset.sum_mul, (hπ₁ k h).sum_eq_one, one_mul]
  have htel : ∀ n : ℕ, (∑ m ∈ Finset.Icc 1 n, ∫ ω, sgEpochReward r m ω ∂μ) +
      (∫ ω, w (sgTrajStateAt n ω) ∂μ - w s) ≤ (n : ℝ) * φ s := fun n ↦ by
    rw [sum_Icc_one_eq_sum_range]; induction n with
    | zero => rw [Finset.sum_range_zero, integral_sgTrajMeasure_zero]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith [hstep n]
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n, ∫ ω, sgEpochReward r m ω ∂μ ≤
      φ s + (n : ℝ)⁻¹ * (2 * ‖w‖) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hw_bd := neg_le_of_abs_le (abs_integral_state_sub_le (μ := μ) w n s)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [htel n] : ∑ m ∈ Finset.Icc 1 n, ∫ ω, sgEpochReward r m ω ∂μ ≤
        (n : ℝ) * φ s + 2 * ‖w‖) (inv_nonneg.mpr hn_pos.le)
    rwa [mul_add, inv_mul_cancel_left₀ hn_pos.ne'] at hmul
  have htend_rhs : Tendsto (fun n : ℕ ↦ φ s + (n : ℝ)⁻¹ * (2 * ‖w‖)) atTop (𝓝 (φ s)) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_inv_nat_mul_const (2 * ‖w‖))
  rw [sgLimitingAvgPayoff_def, ← htend_rhs.liminf_eq]
  exact Filter.liminf_le_liminf hev (isBoundedUnder_ge_sgCesaroPayoff hq r s hπ₁ hπ₂)
    htend_rhs.isCoboundedUnder_ge

end ValuesAndVerification

/-! ### 4. Single-controller undiscounted MDP payoff equivalence (Equation (2.3)) -/

section MDPEquivalence

universe u
variable {S : Type u} [Fintype S] {A : S → Type u} [∀ s, Fintype (A s)]

omit [Fintype S] [∀ s, Fintype (A s)] in
private lemma mdpEpochReward_comp_symm (r : ∀ s, A s → ℝ) (m : ℕ)
    (ω : ∀ n, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) n) :
    mdpEpochReward r m ((mdpTrajEquivSG (S := S) (A := A)).symm ω) =
      sgEpochReward (B := fun _ ↦ PUnit.{u + 1}) (fun s a _ ↦ r s a) m ω := by cases m <;> rfl

/-- Exact agreement between the MDP limiting average payoff (Equation (2.3)) and the stochastic
game limiting average payoff (Equation (2.1)) when `B = fun _ ↦ PUnit`. -/
theorem mdpLimitingAvgPayoff_eq_sgLimitingAvgPayoff {q : ∀ s, A s → S → ℝ}
    (hq : IsMDPTransitionLaw q) (r : ∀ s, A s → ℝ) (s : S)
    {π : MDPBehavioralStrategy S A} (hπ : IsMDPBehavioral π) :
    mdpLimitingAvgPayoff hq r s hπ = sgLimitingAvgPayoff (isSGTransitionLaw_of_mdp hq)
      (fun s a _ ↦ r s a) s (isSGBehavioral₁_mdp hπ) isSGBehavioral₂_unit := by
  rw [mdpLimitingAvgPayoff_def, sgLimitingAvgPayoff_def]; congr 1; ext n; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : Measurable (mdpEpochReward r m) := match m with
    | 0 => measurable_const
    | k + 1 => (Measurable.of_discrete (f := fun z : MDPTrajCoord S A (k + 1) ↦
        r z.val.1.1 z.val.1.2)).comp (measurable_pi_apply (k + 1))
  rw [mdpTrajMeasure_def, integral_map (MeasurableEquiv.measurable _).aemeasurable
      hm.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (mdpEpochReward_comp_symm r m))

/-- Converse agreement on `B = fun _ ↦ PUnit`: for **any** valid behavioral strategies `π₁` and
`π₂` on dummy `B`, `sgLimitingAvgPayoff` coincides with `mdpLimitingAvgPayoff` of
`sgBehavioral₁ToMDP π₁`. -/
theorem sgLimitingAvgPayoff_unit_eq_mdpLimitingAvgPayoff {q : ∀ s, A s → S → ℝ}
    (hq : IsMDPTransitionLaw q) (r : ∀ s, A s → ℝ) (s : S)
    {π₁ : SGBehavioral₁ S A (fun _ ↦ PUnit.{u + 1})}
    {π₂ : SGBehavioral₂ S A (fun _ ↦ PUnit.{u + 1})}
    (hπ₁ : IsSGBehavioral₁ π₁) (hπ₂ : IsSGBehavioral₂ π₂) :
    sgLimitingAvgPayoff (isSGTransitionLaw_of_mdp hq) (fun s a _ ↦ r s a) s hπ₁ hπ₂ =
      mdpLimitingAvgPayoff hq r s (isMDPBehavioral_of_sg hπ₁) := by
  have hπ₂_eq : π₂ = sgUnitBehavioral₂ := by
    ext n h u; cases u; simpa [sgUnitBehavioral₂_apply] using (hπ₂ n h).sum_eq_one
  have hcast : ∀ (n : ℕ) (h h' : ∀ i : Finset.Iic n, SGTrajCoord S A (fun _ ↦ PUnit.{u + 1}) i)
      (_ : h' = h) {u : S} (hc₁ : u = sgCurrState h') (hc₂ : sgCurrState h = u)
      (a : A (sgCurrState h)),
      π₁ n h' (Equiv.cast (congrArg A hc₁) (Equiv.cast (congrArg A hc₂) a)) = π₁ n h a := by
    rintro n h _ rfl _ rfl hc₂ a; cases hc₂; rfl
  have hπ₁_eq : mdpBehavioralToSG₁ (sgBehavioral₁ToMDP π₁) = π₁ := by
    ext n h a; simp only [mdpBehavioralToSG₁_apply, sgBehavioral₁ToMDP_apply]
    exact hcast n h _ ((mdpPrefixEquivSG n).apply_symm_apply h)
      (sgCurrState_mdpPrefixEquivSG ((mdpPrefixEquivSG n).symm h)).symm
      (mdpCurrState_mdpPrefixEquivSG_symm h).symm a
  subst hπ₂_eq; rw [mdpLimitingAvgPayoff_eq_sgLimitingAvgPayoff]
  let G (π' : SGBehavioral₁ S A (fun _ ↦ PUnit.{u + 1})) (h' : IsSGBehavioral₁ π') :=
    sgLimitingAvgPayoff (isSGTransitionLaw_of_mdp hq) (fun s a _ ↦ r s a) s h' isSGBehavioral₂_unit
  have hpay : ∀ π' (h' : IsSGBehavioral₁ π'), π' = π₁ → G π' h' = G π₁ hπ₁ := by rintro _ _ rfl; rfl
  exact (hpay _ _ hπ₁_eq).symm

end MDPEquivalence

end Papers.arxiv_2302_07151
