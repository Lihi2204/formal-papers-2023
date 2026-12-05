module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05282.DTMC
import Mathlib.Topology.Order.OrderClosed

/-!
# Soundness and completeness of the SMT encoding for unbounded Until

This module formalizes the real-arithmetic constraint system used by Algorithm 2
(`alg:semEnc`, `main.tex:1178-1239`) and Algorithm 4 (`alg:semUuntil_full`,
`main.tex:1512-1567`) to characterize the unbounded-until probabilities
`Pr_s(P₁ U P₂)` on a finite DTMC.

## Main definitions

* `Papers.arxiv_2307_05282.IsUntilSMTSolutionLiteral`: the literal Bellman + distance-ranking
  system from Algorithms 2 and 4 (`main.tex:1191-1230, 1525-1563`), without a `0 ≤ pr` guard.
* `Papers.arxiv_2307_05282.IsUntilSMTSolution`: the repaired system adding `∀ s, 0 ≤ pr s`.

## Main results

* `Papers.arxiv_2307_05282.semUnboundedUntil_missing_nonneg_counterexample`: concrete 2-state
  DTMC showing that the literal system without `0 ≤ pr` admits spurious negative solutions
  (`pr s₀ = -1 ≠ 0 = Pr_{s₀}(P₁ U P₂)`).
* `Papers.arxiv_2307_05282.isUntilSMTSolution_eq_pathProb`: every solution of the repaired
  system satisfies `pr s = D.pathProb s (untilEvent P₁ P₂)` (proved via the maximum principle on
  `pr - u` and monotone convergence of bounded-until probabilities).
* `Papers.arxiv_2307_05282.exists_rank_untilSMTSolution`: shortest-path witness distances
  always yield a solution of the repaired system for `pr s = D.pathProb s (untilEvent P₁ P₂)`.
* `Papers.arxiv_2307_05282.until_smt_system_iff_pathProb`: exact soundness and completeness.
-/

public section

namespace Papers.arxiv_2307_05282

open MeasureTheory

section UntilSMT

variable {S AP : Type*}

/-- The literal unbounded-Until SMT constraint system from Algorithm 2 (`main.tex:1191-1230`)
and Algorithm 4 (`main.tex:1525-1563`) on a finite DTMC `D`: boundary values on `P₂` and
`¬P₁ ∧ ¬P₂`, Bellman equations on `P₁ ∧ ¬P₂`, and a strict distance decrease witness `d`
whenever `pr s > 0`, without a `0 ≤ pr s` constraint. -/
structure IsUntilSMTSolutionLiteral [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop)
    (pr d : S → ℝ) : Prop where
  /-- States satisfying `P₂` have probability `1`. -/
  pos : ∀ s, P₂ s → pr s = 1
  /-- States satisfying neither `P₁` nor `P₂` have probability `0`. -/
  neg : ∀ s, ¬ P₁ s → ¬ P₂ s → pr s = 0
  /-- States satisfying `P₁ ∧ ¬P₂` obey the one-step Bellman equation. -/
  bellman : ∀ s, P₁ s → ¬ P₂ s → pr s = ∑ s' : S, D.prob s s' * pr s'
  /-- Positive probabilities on `P₁ ∧ ¬P₂` have a positive-probability successor that either
  satisfies `P₂` or strictly decreases the real ranking variable `d`. -/
  rank : ∀ s, P₁ s → ¬ P₂ s → 0 < pr s →
    ∃ s' : S, 0 < D.prob s s' ∧ (P₂ s' ∨ d s' < d s)

/-- The repaired unbounded-Until SMT constraint system adding `0 ≤ pr s` for every state `s`. -/
structure IsUntilSMTSolution [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop)
    (pr d : S → ℝ) : Prop extends IsUntilSMTSolutionLiteral D P₁ P₂ pr d where
  /-- Every probability variable is nonnegative. -/
  nonneg : ∀ s, 0 ≤ pr s

/-! ### Case-1 Counterexample: Spurious Negative Solution Without `0 ≤ pr` -/

/-- A 2-state absorbing DTMC where state `0` (labeled `0`) self-loops with probability `1` and
state `1` (labeled `1`) self-loops with probability `1`. -/
noncomputable def absorbingTwoStateDTMC : DTMC (Fin 2) (Fin 2) where
  chain := ⟨fun s => PMF.pure s⟩
  label := fun s => {s}

/-- **Counterexample (`main.tex:1191-1230, 1525-1563`)**: omitting `0 ≤ pr` in `SemUnboundedUntil`
permits a spurious negative solution `pr 0 = -1` on a self-looping `P₁ ∧ ¬P₂` state whose true
unbounded-until probability is `0`. -/
theorem semUnboundedUntil_missing_nonneg_counterexample :
    ∃ (pr d : Fin 2 → ℝ),
      IsUntilSMTSolutionLiteral absorbingTwoStateDTMC (fun s => s = 0) (fun s => s = 1) pr d ∧
      pr 0 < 0 ∧
      absorbingTwoStateDTMC.pathProb 0
        (DTMC.untilEvent (fun s : Fin 2 => s = 0) (fun s => s = 1)) = 0 := by
  let pr : Fin 2 → ℝ := fun s => if s = 0 then -1 else 1
  let d : Fin 2 → ℝ := fun _ => 0
  refine ⟨pr, d, ?_, by norm_num [pr], ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs; subst hs; simp [pr]
    · intro s h0 h1; fin_cases s <;> simp_all
    · intro s h0 _
      subst h0
      have hprob : ∀ s' : Fin 2, absorbingTwoStateDTMC.prob 0 s' = if s' = 0 then 1 else 0 := by
        intro s'
        rw [← ENNReal.toReal_ofReal (absorbingTwoStateDTMC.prob_nonneg 0 s'),
          absorbingTwoStateDTMC.ofReal_prob]
        change (PMF.pure (0 : Fin 2) s').toReal = if s' = 0 then 1 else 0
        fin_cases s' <;> simp [PMF.pure_apply]
      simp [Fin.sum_univ_two, hprob, pr]
    · intro s h0 _ hpos
      subst h0
      norm_num [pr] at hpos
  · let _ : MeasurableSpace (Fin 2) := ⊤
    have hdet := absorbingTwoStateDTMC.pathMeasure_deterministic id (fun _ => rfl) 0
    rw [DTMC.pathProb_eq_toReal, hdet, Measure.dirac_apply' _ (DTMC.measurableSet_untilEvent _ _)]
    have hnot : (fun n : ℕ => id^[n] (0 : Fin 2)) ∉
        DTMC.untilEvent (fun s : Fin 2 => s = 0) (fun s => s = 1) := by
      rw [DTMC.mem_untilEvent_iff]
      rintro ⟨j, hj, _⟩
      simp at hj
    rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]

/-! ### Bounded-Until Step Recursion and Monotone Convergence -/

private def untilWithin (P₁ P₂ : S → Prop) (k : ℕ) : Set (ℕ → S) :=
  {π | ∃ j ≤ k, P₂ (π j) ∧ ∀ i < j, P₁ (π i)}

private theorem untilWithin_mono (P₁ P₂ : S → Prop) : Monotone (untilWithin P₁ P₂) := by
  intro a b hab π ⟨j, hja, h2, h1⟩
  exact ⟨j, hja.trans hab, h2, h1⟩

private theorem untilEvent_eq_iUnion_untilWithin (P₁ P₂ : S → Prop) :
    DTMC.untilEvent P₁ P₂ = ⋃ k : ℕ, untilWithin P₁ P₂ k := by
  ext π
  rw [DTMC.mem_untilEvent_iff]
  simp only [untilWithin, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, j, le_rfl, hj⟩, fun ⟨_, j, _, hj⟩ => ⟨j, hj⟩⟩

private theorem measurableSet_untilWithin (P₁ P₂ : S → Prop) (k : ℕ) :
    @MeasurableSet (ℕ → S) (DTMC.pathMS S) (untilWithin P₁ P₂ k) := by
  let _ : MeasurableSpace S := ⊤
  have heq : untilWithin P₁ P₂ k =
      ⋃ j : Fin (k + 1),
        ((fun π : ℕ → S => π j.1) ⁻¹' {s | P₂ s}) ∩
          ⋂ i : Fin j.1, (fun π : ℕ → S => π i.1) ⁻¹' {s | P₁ s} := by
    ext π
    simp only [untilWithin, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter]
    constructor
    · rintro ⟨j, hjk, h2, h1⟩
      exact ⟨⟨j, Nat.lt_succ_of_le hjk⟩, h2, fun i => h1 i.1 i.2⟩
    · rintro ⟨j, h2, h1⟩
      exact ⟨j.1, Nat.le_of_lt_succ j.2, h2, fun i hi => h1 ⟨i, hi⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j =>
    (MeasurableSet.preimage (by trivial) (measurable_pi_apply j.1)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.preimage (by trivial) (measurable_pi_apply i.1))

private theorem untilWithin_zero_eq_of_neg (P₁ P₂ : S → Prop) {s : S} (h₂ : ¬ P₂ s) :
    untilWithin P₁ P₂ 0 ∩ {π : ℕ → S | π 0 = s} = ∅ := by
  ext π
  simp only [untilWithin, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨j, hj0, hj2, _⟩ h0
  have hj : j = 0 := Nat.le_zero.mp hj0
  subst hj
  exact h₂ (h0 ▸ hj2)

private theorem untilWithin_succ_inter_start (P₁ P₂ : S → Prop) (k : ℕ) {s : S}
    (h₁ : P₁ s) (h₂ : ¬ P₂ s) :
    untilWithin P₁ P₂ (k + 1) ∩ {π : ℕ → S | π 0 = s} =
      (DTMC.pathShift ⁻¹' untilWithin P₁ P₂ k) ∩ {π : ℕ → S | π 0 = s} := by
  ext π
  simp only [untilWithin, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨j, hjk, hj2, hj1⟩, h0⟩
    cases j with
    | zero => exact (h₂ (h0 ▸ hj2)).elim
    | succ j =>
      refine ⟨⟨j, Nat.le_of_succ_le_succ hjk, hj2, fun i hi => ?_⟩, h0⟩
      exact hj1 (i + 1) (Nat.succ_lt_succ hi)
  · rintro ⟨⟨j, hjk, hj2, hj1⟩, h0⟩
    refine ⟨⟨j + 1, Nat.succ_le_succ hjk, hj2, fun i hi => ?_⟩, h0⟩
    cases i with
    | zero => exact h0 ▸ h₁
    | succ i => exact hj1 i (Nat.lt_of_succ_lt_succ hi)

private theorem pathProb_untilWithin_succ_fintype [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop)
    (k : ℕ) {s : S} (h₁ : P₁ s) (h₂ : ¬ P₂ s) :
    D.pathProb s (untilWithin P₁ P₂ (k + 1)) =
      ∑ s' : S, D.prob s s' * D.pathProb s' (untilWithin P₁ P₂ k) := by
  have heq : D.pathProb s (untilWithin P₁ P₂ (k + 1)) =
      D.pathProb s (DTMC.pathShift ⁻¹' untilWithin P₁ P₂ k) := by
    rw [DTMC.pathProb_eq_toReal, DTMC.pathProb_eq_toReal,
      ← D.pathMeasure_inter_start s (untilWithin P₁ P₂ (k + 1)),
      untilWithin_succ_inter_start P₁ P₂ k h₁ h₂,
      D.pathMeasure_inter_start s (DTMC.pathShift ⁻¹' untilWithin P₁ P₂ k)]
  rw [heq, D.pathProb_shift_fintype s (measurableSet_untilWithin P₁ P₂ k)]

private theorem pathProb_untilWithin_le_of_sol [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop)
    {pr d : S → ℝ} (hsol : IsUntilSMTSolution D P₁ P₂ pr d) (k : ℕ) :
    ∀ s : S, D.pathProb s (untilWithin P₁ P₂ k) ≤ pr s := by
  induction k with
  | zero =>
    intro s
    by_cases h₂ : P₂ s
    · rw [hsol.pos s h₂]
      exact D.pathProb_le_one s (untilWithin P₁ P₂ 0)
    · let _ : MeasurableSpace S := ⊤
      have hz : D.pathMeasure s (untilWithin P₁ P₂ 0) = 0 := by
        rw [← D.pathMeasure_inter_start s (untilWithin P₁ P₂ 0),
          untilWithin_zero_eq_of_neg P₁ P₂ h₂, measure_empty]
      rw [DTMC.pathProb_eq_toReal, hz, ENNReal.toReal_zero]
      exact hsol.nonneg s
  | succ k ih =>
    intro s
    by_cases h₂ : P₂ s
    · rw [hsol.pos s h₂]
      exact D.pathProb_le_one s (untilWithin P₁ P₂ (k + 1))
    · by_cases h₁ : P₁ s
      · rw [pathProb_untilWithin_succ_fintype D P₁ P₂ k h₁ h₂, hsol.bellman s h₁ h₂]
        refine Finset.sum_le_sum fun s' _ => ?_
        exact mul_le_mul_of_nonneg_left (ih s') (D.prob_nonneg s s')
      · let _ : MeasurableSpace S := ⊤
        have hsub : untilWithin P₁ P₂ (k + 1) ⊆ DTMC.untilEvent P₁ P₂ := by
          intro π ⟨j, _, hj2, hj1⟩
          rw [DTMC.mem_untilEvent_iff]
          exact ⟨j, hj2, hj1⟩
        have hz : D.pathMeasure s (untilWithin P₁ P₂ (k + 1)) = 0 :=
          le_antisymm ((measure_mono hsub).trans_eq (D.pathMeasure_until_of_neg P₁ P₂ h₁ h₂))
            zero_le
        rw [DTMC.pathProb_eq_toReal, hz, ENNReal.toReal_zero]
        exact hsol.nonneg s

private theorem pathProb_until_le_of_sol [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop)
    {pr d : S → ℝ} (hsol : IsUntilSMTSolution D P₁ P₂ pr d) (s : S) :
    D.pathProb s (DTMC.untilEvent P₁ P₂) ≤ pr s := by
  let _ : MeasurableSpace S := ⊤
  have _ : IsProbabilityMeasure (D.pathMeasure s) := DTMC.isProbabilityMeasure_pathMeasure D s
  have htend_enn : Filter.Tendsto
      (fun k => D.pathMeasure s (untilWithin P₁ P₂ k))
      Filter.atTop (nhds (D.pathMeasure s (DTMC.untilEvent P₁ P₂))) := by
    rw [untilEvent_eq_iUnion_untilWithin]
    exact tendsto_measure_iUnion_atTop (untilWithin_mono P₁ P₂)
  have htend : Filter.Tendsto
      (fun k => D.pathProb s (untilWithin P₁ P₂ k))
      Filter.atTop (nhds (D.pathProb s (DTMC.untilEvent P₁ P₂))) := by
    simp_rw [DTMC.pathProb_eq_toReal]
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_enn
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun k =>
    pathProb_untilWithin_le_of_sol D P₁ P₂ hsol k s)

/-! ### Upper Bound via Maximum Principle and Soundness/Completeness -/

private theorem sol_le_pathProb_until [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop)
    {pr d : S → ℝ} (hsol : IsUntilSMTSolutionLiteral D P₁ P₂ pr d) (s : S) :
    pr s ≤ D.pathProb s (DTMC.untilEvent P₁ P₂) := by
  classical
  let u : S → ℝ := fun t => D.pathProb t (DTMC.untilEvent P₁ P₂)
  let δ : S → ℝ := fun t => pr t - u t
  suffices hδ : ∀ t : S, δ t ≤ 0 by linarith [hδ s]
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀⟩ := hnot
  have huniv : (Finset.univ : Finset S).Nonempty := ⟨s₀, Finset.mem_univ s₀⟩
  obtain ⟨sMax, -, hMax⟩ := Finset.exists_max_image Finset.univ δ huniv
  set M : ℝ := δ sMax
  have hMpos : 0 < M := lt_of_lt_of_le hs₀ (hMax s₀ (Finset.mem_univ s₀))
  let A : Finset S := Finset.univ.filter fun t => δ t = M
  have hAne : A.Nonempty := ⟨sMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨t, htA, htMin⟩ := Finset.exists_min_image A d hAne
  have hδt : δ t = M := (Finset.mem_filter.mp htA).2
  have hnotP2 : ¬ P₂ t := by
    intro h2
    have hpr := hsol.pos t h2
    have hu : u t = 1 := D.pathProb_until_of_pos P₁ P₂ h2
    have : δ t = 0 := by simp [δ, hpr, hu]
    linarith
  have hP1 : P₁ t := by
    by_contra h1
    have hpr := hsol.neg t h1 hnotP2
    have hu : u t = 0 := D.pathProb_until_of_neg P₁ P₂ h1 hnotP2
    have : δ t = 0 := by simp [δ, hpr, hu]
    linarith
  have hu_nonneg : 0 ≤ u t := D.pathProb_nonneg t (DTMC.untilEvent P₁ P₂)
  have hpr_pos : 0 < pr t := by
    have : pr t = u t + M := by linarith [hδt]
    linarith
  have hδ_bellman : δ t = ∑ t' : S, D.prob t t' * δ t' := by
    have h1 := hsol.bellman t hP1 hnotP2
    have h2 : u t = ∑ t' : S, D.prob t t' * u t' := D.pathProb_until_step_fintype P₁ P₂ hP1 hnotP2
    simp only [δ, h1, h2, ← Finset.sum_sub_distrib, mul_sub]
  have hsum_prob : ∑ t' : S, D.prob t t' = 1 := D.sum_prob_eq_one t
  have hsum_zero : ∑ t' : S, D.prob t t' * (M - δ t') = 0 := by
    calc ∑ t' : S, D.prob t t' * (M - δ t')
        = ∑ t' : S, (D.prob t t' * M - D.prob t t' * δ t') := by
          refine Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
      _ = (∑ t' : S, D.prob t t') * M - ∑ t' : S, D.prob t t' * δ t' := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 1 * M - M := by rw [hsum_prob, ← hδ_bellman, hδt]
      _ = 0 := by ring
  have hterm_nonneg : ∀ t' ∈ (Finset.univ : Finset S), 0 ≤ D.prob t t' * (M - δ t') := by
    intro t' _
    refine mul_nonneg (D.prob_nonneg t t') ?_
    linarith [hMax t' (Finset.mem_univ t')]
  have hterm_zero : ∀ t' : S, D.prob t t' * (M - δ t') = 0 := fun t' =>
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero t' (Finset.mem_univ t')
  obtain ⟨t', hprob_pos, hstep⟩ := hsol.rank t hP1 hnotP2 hpr_pos
  have hδt' : δ t' = M := by
    have hmul := hterm_zero t'
    rcases mul_eq_zero.mp hmul with hp0 | hsub0
    · linarith
    · linarith
  have ht'A : t' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδt'⟩
  rcases hstep with h2' | hlt'
  · have hpr' := hsol.pos t' h2'
    have hu' : u t' = 1 := D.pathProb_until_of_pos P₁ P₂ h2'
    have : δ t' = 0 := by simp [δ, hpr', hu']
    linarith
  · linarith [htMin t' ht'A]

/-- **Soundness / Uniqueness of repaired `SemUnboundedUntil`**: every solution `(pr, d)` of
`IsUntilSMTSolution D P₁ P₂` satisfies `pr s = D.pathProb s (untilEvent P₁ P₂)` for all `s`. -/
theorem isUntilSMTSolution_eq_pathProb [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop)
    {pr d : S → ℝ} (hsol : IsUntilSMTSolution D P₁ P₂ pr d) (s : S) :
    pr s = D.pathProb s (DTMC.untilEvent P₁ P₂) :=
  le_antisymm (sol_le_pathProb_until D P₁ P₂ hsol.toIsUntilSMTSolutionLiteral s)
    (pathProb_until_le_of_sol D P₁ P₂ hsol s)

/-- **Completeness of repaired `SemUnboundedUntil`**: taking `pr s = D.pathProb s (P₁ U P₂)` and
`d s` to be the shortest finite-path distance to `P₂` within `P₁` yields a solution. -/
theorem exists_rank_untilSMTSolution [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop) :
    ∃ d : S → ℝ,
      IsUntilSMTSolution D P₁ P₂ (fun s => D.pathProb s (DTMC.untilEvent P₁ P₂)) d := by
  classical
  let HasWitnessLen (s : S) (k : ℕ) : Prop :=
    ∃ w : DTMC.FinitePath D s,
      w.len = k ∧ P₂ (w.states (Fin.last w.len)) ∧ ∀ i : Fin w.len, P₁ (w.states i.castSucc)
  let d : S → ℝ := fun s =>
    if h : ∃ k, HasWitnessLen s k then (Nat.find h : ℝ) else 0
  refine ⟨d, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro s h2; exact D.pathProb_until_of_pos P₁ P₂ h2
  · intro s h1 h2; exact D.pathProb_until_of_neg P₁ P₂ h1 h2
  · intro s h1 h2; exact D.pathProb_until_step_fintype P₁ P₂ h1 h2
  · intro s _ h2 hpos
    obtain ⟨w₀, hw2, hw1⟩ := (D.pathProb_until_pos_iff P₁ P₂ s).mp hpos
    have hex : ∃ k, HasWitnessLen s k := ⟨w₀.len, w₀, rfl, hw2, hw1⟩
    set k : ℕ := Nat.find hex
    obtain ⟨w, hlen, hlast, hpre⟩ := Nat.find_spec hex
    cases hk : k with
    | zero =>
      exfalso
      have hlen0 : w.len = 0 := hlen.trans hk
      have h0 : w.states (Fin.last w.len) = s := by
        have hfin : Fin.last w.len = ⟨0, Nat.zero_lt_succ w.len⟩ := Fin.ext (by simp [hlen0])
        rw [hfin]
        exact w.start_eq
      exact h2 (h0 ▸ hlast)
    | succ k' =>
      have hlen_succ : w.len = k' + 1 := hlen.trans hk
      let s' : S := w.states ⟨1, by omega⟩
      have hstep_pos : 0 < D.prob s s' := by
        have h0 := w.step_pos ⟨0, by omega⟩
        have hst0 : w.states (⟨0, by omega⟩ : Fin w.len).castSucc = s := w.start_eq
        rw [hst0] at h0
        exact h0
      let w' : DTMC.FinitePath D s' :=
        { len := k'
          states := fun i => w.states ⟨i.1 + 1, by omega⟩
          start_eq := rfl
          step_pos := fun i => by
            have hs := w.step_pos ⟨i.1 + 1, by omega⟩
            simpa using hs }
      have hw'_last : P₂ (w'.states (Fin.last w'.len)) := by
        have hfin : (⟨k' + 1, by omega⟩ : Fin (w.len + 1)) = Fin.last w.len :=
          Fin.ext (by simp [hlen_succ])
        simpa [w', hfin] using hlast
      have hw'_pre : ∀ i : Fin w'.len, P₁ (w'.states i.castSucc) := fun i => by
        have hi : i.1 + 1 < w.len := by
          have hi' : i.1 < k' := i.2
          omega
        simpa [w'] using hpre ⟨i.1 + 1, hi⟩
      refine ⟨s', hstep_pos, ?_⟩
      cases k' with
      | zero =>
        left
        have hfin : Fin.last w'.len = ⟨0, Nat.zero_lt_succ w'.len⟩ := Fin.ext rfl
        rw [hfin] at hw'_last
        exact hw'_last
      | succ k'' =>
        right
        have hex' : ∃ m, HasWitnessLen s' m := ⟨k'' + 1, w', rfl, hw'_last, hw'_pre⟩
        have hle' : Nat.find hex' ≤ k'' + 1 := Nat.find_min' hex' ⟨w', rfl, hw'_last, hw'_pre⟩
        have hd_s : d s = (k : ℝ) := by simp [d, hex, k]
        have hd_s' : d s' = (Nat.find hex' : ℝ) := by simp [d, hex']
        rw [hd_s, hd_s', hk]
        exact_mod_cast Nat.lt_succ_of_le hle'
  · intro s; exact D.pathProb_nonneg s (DTMC.untilEvent P₁ P₂)

/-- **Soundness and completeness of the repaired unbounded-Until SMT encoding**:
`pr` admits a ranking function `d` solving `IsUntilSMTSolution D P₁ P₂ pr d` if and only if
`pr` equals the true unbounded-until probability function `D.pathProb · (untilEvent P₁ P₂)`. -/
theorem until_smt_system_iff_pathProb [Fintype S] (D : DTMC S AP) (P₁ P₂ : S → Prop)
    (pr : S → ℝ) :
    (∃ d : S → ℝ, IsUntilSMTSolution D P₁ P₂ pr d) ↔
      pr = fun s => D.pathProb s (DTMC.untilEvent P₁ P₂) := by
  constructor
  · rintro ⟨d, hsol⟩
    exact funext (isUntilSMTSolution_eq_pathProb D P₁ P₂ hsol)
  · rintro rfl
    exact exists_rank_untilSMTSolution D P₁ P₂

end UntilSMT

end Papers.arxiv_2307_05282

end
