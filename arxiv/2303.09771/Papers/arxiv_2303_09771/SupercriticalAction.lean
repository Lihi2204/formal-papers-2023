module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "The spread of an epidemic: a game-theoretic approach",
   arXiv:2303.09771 (v1), https://arxiv.org/abs/2303.09771v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09771.SupercriticalDynamics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3.4 (Part 1): Limiting Distributions in the Supercritical Regime (`1/(n-1) ≤ τ < a < 1`)

Formalization of Theorems `\label{theo_3}` and `\label{thm_ac_4}` of `arXiv:2303.09771v1` in the
regime `1 / (n - 1) ≤ τ < a < 1`:
- Escape-branch Stirling/prefix probability calculation using `repairedEta` (`w < n - 2` plus
  the `w = n - 2` single-survivor branch).
- Repaired Theorem `\label{theo_3}` (`prob_limInfected_initialAction_gt_tau_repaired`) and its
  unconditioned specialization (`prob_limInfected_initialAction_gt_tau`) whenever
  `balpha ≤ talpha → talpha < n - 1`.
- Repaired Theorem `\label{thm_ac_4}` (`prob_limAction_initialAction_gt_tau_repaired`) and its
  unconditioned specialization (`prob_limAction_initialAction_gt_tau`), matching the theorem
  statement `m ∈ [tbeta, talpha]` (`diseasepaper.tex:875`; the proof display at
  `diseasepaper.tex:2409` prints `[bbeta, balpha]` in that range).
- Explicit counterexamples `counterexample_theo_3_boundary` and `counterexample_thm_ac_4_boundary`
  at `(n, a, τ) = (5, 1 / 2, 1 / 4)` where `balpha = 2 ≤ talpha = 4 = n - 1`.

## Main declarations

- `Papers.arxiv_2303_09771.prob_limInfected_initialAction_gt_tau_repaired`,
  `prob_limInfected_initialAction_gt_tau`: repaired and conditional `\label{theo_3}`.
- `Papers.arxiv_2303_09771.prob_limAction_initialAction_gt_tau_repaired`,
  `prob_limAction_initialAction_gt_tau`: repaired and conditional `\label{thm_ac_4}`.
- `Papers.arxiv_2303_09771.counterexample_theo_3_boundary`,
  `counterexample_thm_ac_4_boundary`: `(n, a, τ) = (5, 1 / 2, 1 / 4)` boundary counterexamples.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:749-916, 1789-1898, 2344-2490`.

## Formalization Notes

In `\label{theo_3}` (`diseasepaper.tex:858, 1852-1858`) and `\label{thm_ac_4}`
(`diseasepaper.tex:914`), when `balpha ≤ talpha = n - 1`, schedules with `#(priorAgents v) = n - 2`
and `v (k₁ + 1) = i ∉ insert 0 (priorAgents v)` yield `r_i(S_{k₁+1}) = 1` immediately without
requiring `v (k₁ + 2) = i`, contributing `1 / n ^ 2` rather than `1 / n ^ 3`
(`counterexample_theo_3_boundary`, `counterexample_thm_ac_4_boundary`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2303_09771

section SupercriticalAction

private lemma three_le_of_supercritical {n : ℕ} (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) :
    3 ≤ n := by
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  by_contra hlt
  have hn2 : n = 2 := by omega
  rw [hn2] at hτ
  norm_num at hτ
  linarith

private lemma measurableSet_priorAgents_eq_and_next_eq {n : ℕ} [NeZero n]
    (W : Finset (Fin n)) (i : Fin n) :
    MeasurableSet {v : ℕ → Fin n | priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i} := by
  have heq :
      {v : ℕ → Fin n | priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i} =
        {v | priorAgents v = W} ∩
          ⋃ t : ℕ, {v | firstMoveTime v 0 = t} ∩ {v | v (t + 1) = i} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨hW, hv⟩ ↦ ⟨hW, firstMoveTime v 0, rfl, hv⟩,
      fun ⟨hW, t, ht, hv⟩ ↦ ⟨hW, ht.symm ▸ hv⟩⟩
  rw [heq]
  refine (measurableSet_priorAgents_eq W).inter (MeasurableSet.iUnion fun t ↦ ?_)
  exact (measurable_firstMoveTime 0 (measurableSet_singleton t)).inter
    (measurableSet_eq_fun (measurable_pi_apply (t + 1)) measurable_const)

private lemma measurableSet_priorAgents_eq_and_next_two_eq {n : ℕ} [NeZero n]
    (W : Finset (Fin n)) (i₁ i₂ : Fin n) :
    MeasurableSet {v : ℕ → Fin n |
      priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i₁ ∧ v (firstMoveTime v 0 + 2) = i₂} := by
  have heq :
      {v : ℕ → Fin n |
          priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i₁ ∧ v (firstMoveTime v 0 + 2) = i₂} =
        {v | priorAgents v = W} ∩
          ⋃ t : ℕ, {v | firstMoveTime v 0 = t} ∩
            {v | v (t + 1) = i₁} ∩ {v | v (t + 2) = i₂} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ⟨hW, h1, h2⟩ ↦ ⟨hW, firstMoveTime v 0, ⟨⟨rfl, h1⟩, h2⟩⟩, ?_⟩
    rintro ⟨hW, t, ⟨⟨ht, h1⟩, h2⟩⟩
    exact ⟨hW, ht.symm ▸ h1, ht.symm ▸ h2⟩
  rw [heq]
  refine (measurableSet_priorAgents_eq W).inter (MeasurableSet.iUnion fun t ↦ ?_)
  exact ((measurable_firstMoveTime 0 (measurableSet_singleton t)).inter
    (measurableSet_eq_fun (measurable_pi_apply (t + 1)) measurable_const)).inter
    (measurableSet_eq_fun (measurable_pi_apply (t + 2)) measurable_const)

private lemma card_univ_sdiff_insert_zero {n : ℕ} [NeZero n] {W : Finset (Fin n)}
    (h0W : (0 : Fin n) ∉ W) (hw : #W < n) :
    #(Finset.univ \ insert (0 : Fin n) W) = n - 1 - #W := by
  have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) (insert 0 W)
  have hint : (Finset.univ : Finset (Fin n)) ∩ insert 0 W = insert 0 W := Finset.univ_inter _
  rw [hint, Finset.card_insert_of_notMem h0W, Finset.card_univ, Fintype.card_fin] at hc
  omega

private lemma prob_escape_branch_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) {w : ℕ}
    (hw : w < n - 2) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          #(priorAgents v.1) = w ∧
            v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) (priorAgents v.1) ∧
            v.1 (firstMoveTime v.1 0 + 2) = v.1 (firstMoveTime v.1 0 + 1)} =
      ((n - 1 - w : ℕ) : ℝ) / (n : ℝ) ^ 3 := by
  let P : Finset (Finset (Fin n)) := (Finset.univ.erase (0 : Fin n)).powersetCard w
  let E : Finset (Fin n) → Set (infiniteSchedules n) := fun W ↦
    {v | priorAgents v.1 = W ∧ v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) W ∧
      v.1 (firstMoveTime v.1 0 + 2) = v.1 (firstMoveTime v.1 0 + 1)}
  have hunion :
      {v : infiniteSchedules n |
          #(priorAgents v.1) = w ∧
            v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) (priorAgents v.1) ∧
            v.1 (firstMoveTime v.1 0 + 2) = v.1 (firstMoveTime v.1 0 + 1)} =
        ⋃ W ∈ P, E W := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P, Finset.mem_powersetCard, E]
    refine ⟨fun ⟨hc, hnot, heq⟩ ↦ ?_, fun ⟨W, ⟨_, hc⟩, hW, hnot, heq⟩ ↦ ?_⟩
    · refine ⟨priorAgents v.1, ⟨fun j hj ↦ Finset.mem_erase.mpr
        ⟨fun h0 ↦ zero_notMem_priorAgents v.1 (h0 ▸ hj), Finset.mem_univ j⟩, hc⟩,
        rfl, hnot, heq⟩
    · exact ⟨hW ▸ hc, hW ▸ hnot, heq⟩
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin n))) E := by
    intro W₁ _ W₂ _ hne
    exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.1.symm.trans hv₂.1)
  have hmeas_E : ∀ W ∈ P, MeasurableSet (E W) := by
    intro W _
    have hE_eq :
        E W = ⋃ i ∈ Finset.univ \ insert (0 : Fin n) W,
          Subtype.val ⁻¹' {v : ℕ → Fin n |
            priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i ∧ v (firstMoveTime v 0 + 2) = i} := by
      ext v
      simp only [E, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hW, hnot, heq⟩ ↦ ⟨v.1 (firstMoveTime v.1 0 + 1), hnot, hW, rfl, heq⟩,
        fun ⟨i, hi, hW, h1, h2⟩ ↦ ⟨hW, h1 ▸ hi, h2.trans h1.symm⟩⟩
    rw [hE_eq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ ↦
      (measurableSet_priorAgents_eq_and_next_two_eq W i i).preimage measurable_subtype_coe
  have hterm : ∀ W ∈ P,
      (infiniteSchedulesMeasure n).real (E W) =
        ((n - 1 - w : ℕ) : ℝ) / ((n : ℝ) ^ 3 * ((n - 1).choose w : ℝ)) := by
    intro W hW
    obtain ⟨hsub, hWc⟩ := Finset.mem_powersetCard.mp hW
    have h0W : (0 : Fin n) ∉ W := fun h0 ↦ (Finset.mem_erase.mp (hsub h0)).1 rfl
    let F : Fin n → Set (infiniteSchedules n) := fun i ↦
      Subtype.val ⁻¹' {v : ℕ → Fin n |
        priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i ∧ v (firstMoveTime v 0 + 2) = i}
    have hE_eq : E W = ⋃ i ∈ Finset.univ \ insert (0 : Fin n) W, F i := by
      ext v
      simp only [E, F, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hW', hnot, heq⟩ ↦ ⟨v.1 (firstMoveTime v.1 0 + 1), hnot, hW', rfl, heq⟩,
        fun ⟨i, hi, hW', h1, h2⟩ ↦ ⟨hW', h1 ▸ hi, h2.trans h1.symm⟩⟩
    have hdisjF : Set.PairwiseDisjoint
        ((Finset.univ \ insert (0 : Fin n) W : Finset (Fin n)) : Set (Fin n)) F := by
      intro i₁ _ i₂ _ hne
      exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.2.1.symm.trans hv₂.2.1)
    have hmeasF : ∀ i ∈ Finset.univ \ insert (0 : Fin n) W, MeasurableSet (F i) := fun i _ ↦
      (measurableSet_priorAgents_eq_and_next_two_eq W i i).preimage measurable_subtype_coe
    have hF_val : ∀ i ∈ Finset.univ \ insert (0 : Fin n) W,
        (infiniteSchedulesMeasure n).real (F i) =
          1 / ((n : ℝ) ^ 3 * ((n - 1).choose w : ℝ)) := by
      intro i _
      dsimp only [F]
      rw [infiniteSchedulesMeasure_real_preimage
        (measurableSet_priorAgents_eq_and_next_two_eq W i i),
        agentSeqMeasure_real_priorAgents_eq_and_next_two_eq h0W i i, hWc]
    rw [hE_eq, measureReal_biUnion_finset hdisjF hmeasF, Finset.sum_congr rfl hF_val,
      Finset.sum_const, nsmul_eq_mul, card_univ_sdiff_insert_zero h0W (by omega), hWc, mul_one_div]
  have hcardP : #P = (n - 1).choose w := by
    simp [P, Finset.card_powersetCard, Finset.card_erase_of_mem]
  have hch_ne : ((n - 1).choose w : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hunion, measureReal_biUnion_finset hdisj hmeas_E, Finset.sum_congr rfl hterm,
    Finset.sum_const, hcardP, nsmul_eq_mul]
  field_simp [hch_ne, hn_ne]

private lemma prob_escape_branch_top {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          #(priorAgents v.1) = n - 2 ∧
            v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) (priorAgents v.1)} =
      1 / (n : ℝ) ^ 2 := by
  let P : Finset (Finset (Fin n)) := (Finset.univ.erase (0 : Fin n)).powersetCard (n - 2)
  let E : Finset (Fin n) → Set (infiniteSchedules n) := fun W ↦
    {v | priorAgents v.1 = W ∧ v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) W}
  have hunion :
      {v : infiniteSchedules n |
          #(priorAgents v.1) = n - 2 ∧
            v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) (priorAgents v.1)} =
        ⋃ W ∈ P, E W := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P, Finset.mem_powersetCard, E]
    refine ⟨fun ⟨hc, hnot⟩ ↦ ?_, fun ⟨W, ⟨_, hc⟩, hW, hnot⟩ ↦ ?_⟩
    · refine ⟨priorAgents v.1, ⟨fun j hj ↦ Finset.mem_erase.mpr
        ⟨fun h0 ↦ zero_notMem_priorAgents v.1 (h0 ▸ hj), Finset.mem_univ j⟩, hc⟩, rfl, hnot⟩
    · exact ⟨hW ▸ hc, hW ▸ hnot⟩
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin n))) E := by
    intro W₁ _ W₂ _ hne
    exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.1.symm.trans hv₂.1)
  have hmeas_E : ∀ W ∈ P, MeasurableSet (E W) := by
    intro W _
    have hE_eq :
        E W = ⋃ i ∈ Finset.univ \ insert (0 : Fin n) W,
          Subtype.val ⁻¹' {v : ℕ → Fin n |
            priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i} := by
      ext v
      simp only [E, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hW, hnot⟩ ↦ ⟨v.1 (firstMoveTime v.1 0 + 1), hnot, hW, rfl⟩,
        fun ⟨i, hi, hW, h1⟩ ↦ ⟨hW, h1 ▸ hi⟩⟩
    rw [hE_eq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ ↦
      (measurableSet_priorAgents_eq_and_next_eq W i).preimage measurable_subtype_coe
  have hterm : ∀ W ∈ P,
      (infiniteSchedulesMeasure n).real (E W) =
        1 / ((n : ℝ) ^ 2 * ((n - 1).choose (n - 2) : ℝ)) := by
    intro W hW
    obtain ⟨hsub, hWc⟩ := Finset.mem_powersetCard.mp hW
    have h0W : (0 : Fin n) ∉ W := fun h0 ↦ (Finset.mem_erase.mp (hsub h0)).1 rfl
    let F : Fin n → Set (infiniteSchedules n) := fun i ↦
      Subtype.val ⁻¹' {v : ℕ → Fin n | priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i}
    have hE_eq : E W = ⋃ i ∈ Finset.univ \ insert (0 : Fin n) W, F i := by
      ext v
      simp only [E, F, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hW', hnot⟩ ↦ ⟨v.1 (firstMoveTime v.1 0 + 1), hnot, hW', rfl⟩,
        fun ⟨i, hi, hW', h1⟩ ↦ ⟨hW', h1 ▸ hi⟩⟩
    have hdisjF : Set.PairwiseDisjoint
        ((Finset.univ \ insert (0 : Fin n) W : Finset (Fin n)) : Set (Fin n)) F := by
      intro i₁ _ i₂ _ hne
      exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.2.symm.trans hv₂.2)
    have hmeasF : ∀ i ∈ Finset.univ \ insert (0 : Fin n) W, MeasurableSet (F i) := fun i _ ↦
      (measurableSet_priorAgents_eq_and_next_eq W i).preimage measurable_subtype_coe
    have hF_val : ∀ i ∈ Finset.univ \ insert (0 : Fin n) W,
        (infiniteSchedulesMeasure n).real (F i) =
          1 / ((n : ℝ) ^ 2 * ((n - 1).choose (n - 2) : ℝ)) := by
      intro i _
      dsimp only [F]
      rw [infiniteSchedulesMeasure_real_preimage (measurableSet_priorAgents_eq_and_next_eq W i),
        agentSeqMeasure_real_priorAgents_eq_and_next_eq h0W i, hWc]
    have hcard_diff : #(Finset.univ \ insert (0 : Fin n) W) = 1 := by
      rw [card_univ_sdiff_insert_zero h0W (by omega), hWc]; omega
    rw [hE_eq, measureReal_biUnion_finset hdisjF hmeasF, Finset.sum_congr rfl hF_val,
      Finset.sum_const, hcard_diff, one_nsmul]
  have hcardP : #P = (n - 1).choose (n - 2) := by
    simp [P, Finset.card_powersetCard, Finset.card_erase_of_mem]
  have hch_ne : ((n - 1).choose (n - 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hunion, measureReal_biUnion_finset hdisj hmeas_E, Finset.sum_congr rfl hterm,
    Finset.sum_const, hcardP, nsmul_eq_mul]
  field_simp [hch_ne, hn_ne]

private lemma prob_card_limInfected_eq_sub_one_gt_tau {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    (hbα : balpha n τ a ≤ talpha n τ a) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
            n - 1} =
      repairedEta (talpha n τ a) (balpha n τ a) n := by
  have hn3 := three_le_of_supercritical hn hτ haτ ha1
  have hα_le := talpha_le_sub hn hτ ha1
  have hα1 := one_le_talpha n τ a
  have hβ2 := two_le_balpha hn hτ haτ ha1
  let W_set : ℕ → Set (infiniteSchedules n) := fun w ↦
    if w = n - 2 then
      {v | #(priorAgents v.1) = w ∧
        v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) (priorAgents v.1)}
    else
      {v | #(priorAgents v.1) = w ∧
        v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) (priorAgents v.1) ∧
        v.1 (firstMoveTime v.1 0 + 2) = v.1 (firstMoveTime v.1 0 + 1)}
  have hunion :
      {v : infiniteSchedules n |
          #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
            n - 1} =
        ⋃ w ∈ Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1), W_set w := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
    split_ifs with htα hlt_β hv1 hsub
    · refine iff_of_false (by simp; omega) fun ⟨w, hw, hvw⟩ ↦ ?_
      dsimp only [W_set] at hvw
      split_ifs at hvw
      · have hc : #(priorAgents v.1) = w := hvw.1
        omega
      · have hc : #(priorAgents v.1) = w := hvw.1
        omega
    · refine iff_of_false ?_ fun ⟨w, hw, hvw⟩ ↦ ?_
      · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
      · dsimp only [W_set] at hvw
        split_ifs at hvw
        · have hc : #(priorAgents v.1) = w := hvw.1
          omega
        · have hc : #(priorAgents v.1) = w := hvw.1
          omega
    · refine iff_of_false (by simp; omega) fun ⟨w, _, hvw⟩ ↦ ?_
      dsimp only [W_set] at hvw
      split_ifs at hvw
      · exact hvw.2 hv1
      · exact hvw.2.1 hv1
    · have hcard : #(Finset.univ.erase (v.1 (firstMoveTime v.1 0 + 1))) = n - 1 := by
        simp [Finset.card_erase_of_mem]
      refine iff_of_true hcard ⟨#(priorAgents v.1), ⟨by omega, by omega⟩, ?_⟩
      dsimp only [W_set]
      split_ifs with hw
      · exact ⟨rfl, hv1⟩
      · exact ⟨rfl, hv1, hsub.resolve_left hw⟩
    · refine iff_of_false (by simp; omega) fun ⟨w, _, hvw⟩ ↦ ?_
      dsimp only [W_set] at hvw
      split_ifs at hvw with hw
      · exact hsub (Or.inl (hvw.1.trans hw))
      · exact hsub (Or.inr hvw.2.2)
  have hdisj : Set.PairwiseDisjoint
      ((Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1) : Finset ℕ) : Set ℕ) W_set := by
    intro w₁ _ w₂ _ hne
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
    have h1 : #(priorAgents v.1) = w₁ := by
      dsimp only [W_set] at hv₁; split_ifs at hv₁ <;> exact hv₁.1
    have h2 : #(priorAgents v.1) = w₂ := by
      dsimp only [W_set] at hv₂; split_ifs at hv₂ <;> exact hv₂.1
    exact h1.symm.trans h2
  have hmeas : ∀ w ∈ Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1), MeasurableSet (W_set w) := by
    intro w _
    let P := (Finset.univ.erase (0 : Fin n)).powersetCard w
    dsimp only [W_set]
    split_ifs
    · have heq :
          {v : infiniteSchedules n | #(priorAgents v.1) = w ∧
              v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) (priorAgents v.1)} =
            ⋃ W ∈ P, ⋃ i ∈ Finset.univ \ insert (0 : Fin n) W,
              Subtype.val ⁻¹' {v : ℕ → Fin n |
                priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, P, Finset.mem_powersetCard,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hc, hnot⟩ ↦ ?_, fun ⟨W, ⟨_, hWc⟩, i, hi, hW, h1⟩ ↦ ?_⟩
        · exact ⟨priorAgents v.1, ⟨fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h0 ↦ zero_notMem_priorAgents v.1 (h0 ▸ hj), Finset.mem_univ j⟩, hc⟩,
            v.1 (firstMoveTime v.1 0 + 1), hnot, rfl, rfl⟩
        · exact ⟨hW ▸ hWc, hW ▸ (h1 ▸ hi)⟩
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet P) fun W _ ↦
        MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ ↦
          (measurableSet_priorAgents_eq_and_next_eq W i).preimage measurable_subtype_coe
    · have heq :
          {v : infiniteSchedules n | #(priorAgents v.1) = w ∧
              v.1 (firstMoveTime v.1 0 + 1) ∉ insert (0 : Fin n) (priorAgents v.1) ∧
              v.1 (firstMoveTime v.1 0 + 2) = v.1 (firstMoveTime v.1 0 + 1)} =
            ⋃ W ∈ P, ⋃ i ∈ Finset.univ \ insert (0 : Fin n) W,
              Subtype.val ⁻¹' {v : ℕ → Fin n | priorAgents v = W ∧
                v (firstMoveTime v 0 + 1) = i ∧ v (firstMoveTime v 0 + 2) = i} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, P, Finset.mem_powersetCard,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hc, hnot, h2⟩ ↦ ?_, fun ⟨W, ⟨_, hWc⟩, i, hi, hW, h1, h2⟩ ↦ ?_⟩
        · exact ⟨priorAgents v.1, ⟨fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h0 ↦ zero_notMem_priorAgents v.1 (h0 ▸ hj), Finset.mem_univ j⟩, hc⟩,
            v.1 (firstMoveTime v.1 0 + 1), hnot, rfl, rfl, h2⟩
        · exact ⟨hW ▸ hWc, hW ▸ (h1 ▸ hi), h2.trans h1.symm⟩
      rw [heq]
      exact MeasurableSet.biUnion (Finset.countable_toSet P) fun W _ ↦
        MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ ↦
          (measurableSet_priorAgents_eq_and_next_two_eq W i i).preimage measurable_subtype_coe
  rw [hunion, measureReal_biUnion_finset hdisj hmeas, repairedEta_def,
    stirlingEta_eq_sum (by omega) hα1 hα_le]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rcases lt_or_eq_of_le hα_le with hlt_n1 | heq_n1
  · rw [ite_eq_right (fun h ↦ hlt_n1.ne h.2), add_zero]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw_lt : w < n - 2 := by
      have := (Finset.mem_Icc.mp hw).2
      omega
    dsimp only [W_set]
    rw [ite_eq_right hw_lt.ne]
    exact prob_escape_branch_lt hn hw_lt
  · have hcond : balpha n τ a ≤ talpha n τ a ∧ talpha n τ a = n - 1 := ⟨hbα, heq_n1⟩
    rw [ite_eq_left hcond]
    have hn2_mem : n - 2 ∈ Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1) := by
      rw [Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ hn2_mem, ← Finset.add_sum_erase _ _ hn2_mem]
    have htop : (infiniteSchedulesMeasure n).real (W_set (n - 2)) =
        ((n - 1 - (n - 2) : ℕ) : ℝ) / (n : ℝ) ^ 3 + ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 3 := by
      dsimp only [W_set]
      rw [ite_eq_left rfl, prob_escape_branch_top hn]
      have h1 : (n - 1 - (n - 2) : ℕ) = 1 := by omega
      rw [h1, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp [hn_ne]
      ring
    have hrest : ∑ w ∈ (Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1)).erase (n - 2),
        (infiniteSchedulesMeasure n).real (W_set w) =
        ∑ w ∈ (Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1)).erase (n - 2),
          ((n - 1 - w : ℕ) : ℝ) / (n : ℝ) ^ 3 := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      obtain ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp hw
      have hw_lt : w < n - 2 := by
        have := (Finset.mem_Icc.mp hw_mem).2
        omega
      dsimp only [W_set]
      rw [ite_eq_right hw_ne]
      exact prob_escape_branch_lt hn hw_lt
    rw [htop, hrest]
    ring

private lemma prob_limInfected_eq_univ_gt_tau {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    (hbα : balpha n τ a ≤ talpha n τ a) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
            Finset.univ} =
      ((talpha n τ a : ℝ) - ((balpha n τ a : ℝ) - 1)) / (n : ℝ) -
        repairedEta (talpha n τ a) (balpha n τ a) n := by
  have hn3 := three_le_of_supercritical hn hτ haτ ha1
  have hα_le := talpha_le_sub hn hτ ha1
  have hβ2 := two_le_balpha hn hτ haτ ha1
  let I : infiniteSchedules n → Finset (Fin n) := fun v ↦
    dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1
  have hpart :
      {v : infiniteSchedules n |
          #(priorAgents v.1) ∈ Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1)} =
        {v | I v = Finset.univ} ∪ {v | #(I v) = n - 1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_Icc, I,
      dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
    split_ifs with htα hlt_β hv1 hsub
    · refine iff_of_false (by omega) ?_
      rintro (hU | hcard)
      · have := congrArg Finset.card hU; simp at this; omega
      · simp at hcard; omega
    · refine iff_of_false (by omega) ?_
      rintro (hU | hcard)
      · have := congrArg Finset.card hU
        rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1),
          Finset.card_univ, Fintype.card_fin] at this
        omega
      · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)] at hcard; omega
    · exact iff_of_true ⟨by omega, by omega⟩ (Or.inl rfl)
    · exact iff_of_true ⟨by omega, by omega⟩ (Or.inr (by simp [Finset.card_erase_of_mem]))
    · exact iff_of_true ⟨by omega, by omega⟩ (Or.inl rfl)
  have hdisj : Disjoint {v : infiniteSchedules n | I v = Finset.univ}
      {v : infiniteSchedules n | #(I v) = n - 1} := by
    rw [Set.disjoint_left]
    intro v hU hcard
    have hc := congrArg Finset.card hU
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hcontra : n = n - 1 := hc.symm.trans hcard
    omega
  have hmeas_U : MeasurableSet {v : infiniteSchedules n | I v = Finset.univ} :=
    (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
  have hmeas_n1 : MeasurableSet {v : infiniteSchedules n | #(I v) = n - 1} := by
    let S := (Finset.univ : Finset (Finset (Fin n))).filter (fun J ↦ #J = n - 1)
    have hu : {v : infiniteSchedules n | #(I v) = n - 1} = ⋃ J ∈ S, {v | I v = J} := by
      ext v; simp [S]
    rw [hu]
    exact MeasurableSet.biUnion (Finset.countable_toSet S) fun J _ ↦
      (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
  have hS_lt : ∀ l ∈ Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1), l < n := by
    intro l hl
    have := (Finset.mem_Icc.mp hl).2
    omega
  have hcardS :
      (#(Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1)) : ℝ) =
        (talpha n τ a : ℝ) - ((balpha n τ a : ℝ) - 1) := by
    rw [Nat.card_Icc]
    have h1 : talpha n τ a - 1 + 1 - (balpha n τ a - 1) =
        talpha n τ a - (balpha n τ a - 1) := by omega
    rw [h1, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hleft := infiniteSchedulesMeasure_real_card_priorAgents_mem
    (Finset.Icc (balpha n τ a - 1) (talpha n τ a - 1)) hS_lt
  rw [hpart, measureReal_union hdisj hmeas_n1, hcardS] at hleft
  have hn1_val := prob_card_limInfected_eq_sub_one_gt_tau hn hτ haτ ha1 hbα
  dsimp only [I] at hleft
  linarith

/-- Repaired Theorem `\label{theo_3}` (`diseasepaper.tex:749-859`) valid for all
`1 / (n - 1) ≤ τ < a < 1` (`2 ≤ n`), using the boundary-corrected escape probability
`repairedEta`. -/
theorem prob_limInfected_initialAction_gt_tau_repaired {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
      if talpha n τ a + 1 ≤ balpha n τ a then
        if J = {0} then 1 - ((talpha n τ a : ℝ) - 1) / (n : ℝ)
        else if (0 : Fin n) ∈ J ∧ #J ∈ Finset.Icc 2 (talpha n τ a) then
          1 / ((n : ℝ) * ((n - 1).choose (#J - 1) : ℝ))
        else 0
      else
        if J = {0} then 1 - ((talpha n τ a : ℝ) - 1) / (n : ℝ)
        else if (0 : Fin n) ∈ J ∧ #J ∈ Finset.Icc 2 (balpha n τ a - 1) then
          1 / ((n : ℝ) * ((n - 1).choose (#J - 1) : ℝ))
        else if (0 : Fin n) ∈ J ∧ #J = n - 1 then
          repairedEta (talpha n τ a) (balpha n τ a) n / ((n : ℝ) - 1)
        else if J = Finset.univ then
          ((talpha n τ a : ℝ) - ((balpha n τ a : ℝ) - 1)) / (n : ℝ) -
            repairedEta (talpha n τ a) (balpha n τ a) n
        else 0 := by
  have hn3 := three_le_of_supercritical hn hτ haτ ha1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hα1 := one_le_talpha n τ a
  have hα_le := talpha_le_sub hn hτ ha1
  have hβ2 := two_le_balpha hn hτ haτ ha1
  have prob_singleton :
      (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
              ({0} : Finset (Fin n))} =
        1 - ((talpha n τ a : ℝ) - 1) / (n : ℝ) := by
    have hev :
        {v : infiniteSchedules n |
            dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
              ({0} : Finset (Fin n))} =
          {v : infiniteSchedules n |
            #(priorAgents v.1) ∈ insert 0 (Finset.Ico (talpha n τ a) n)} := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_Ico]
      rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
      split_ifs with htα hlt_β hv1 hsub
      · exact iff_of_true rfl (Or.inr ⟨htα, card_priorAgents_lt v.1⟩)
      · refine ⟨fun h ↦ Or.inl ?_, fun h ↦ ?_⟩
        · have hc := congrArg Finset.card h
          rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1),
            Finset.card_singleton] at hc
          omega
        · rcases h with h0 | ⟨htα', _⟩
          · rw [Finset.card_eq_zero.mp h0]; simp
          · exact absurd htα' htα
      · refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
        · have hc := congrArg Finset.card h; simp at hc; omega
        · rcases h with h0 | ⟨htα', _⟩ <;> omega
      · refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
        · have hc := congrArg Finset.card h
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_singleton] at hc
          omega
        · rcases h with h0 | ⟨htα', _⟩ <;> omega
      · refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
        · have hc := congrArg Finset.card h; simp at hc; omega
        · rcases h with h0 | ⟨htα', _⟩ <;> omega
    have hS_lt : ∀ l ∈ insert 0 (Finset.Ico (talpha n τ a) n), l < n := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact NeZero.pos n
      · exact (Finset.mem_Ico.mp hl').2
    have h0_not : 0 ∉ Finset.Ico (talpha n τ a) n := fun h ↦ by
      have := (Finset.mem_Ico.mp h).1; omega
    have hcardS : (#(insert 0 (Finset.Ico (talpha n τ a) n)) : ℝ) =
        (n : ℝ) - ((talpha n τ a : ℝ) - 1) := by
      rw [Finset.card_insert_of_notMem h0_not, Nat.card_Ico, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (hα_le.trans (Nat.sub_le n 1))]
      ring
    rw [hev, infiniteSchedulesMeasure_real_card_priorAgents_mem _ hS_lt, hcardS, sub_div,
      div_self hn_pos.ne']
  by_cases hcase : talpha n τ a + 1 ≤ balpha n τ a
  · rw [ite_eq_left hcase]
    split_ifs with hJ0 hJmem
    · subst hJ0; exact prob_singleton
    · obtain ⟨h0J, hJicc⟩ := hJmem
      obtain ⟨h2J, hJα⟩ := Finset.mem_Icc.mp hJicc
      have hev :
          {v : infiniteSchedules n |
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                #J} =
            {v : infiniteSchedules n | #(priorAgents v.1) = #J - 1} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
        split_ifs with htα hlt_β
        · rw [Finset.card_singleton]; omega
        · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      rw [infiniteSchedulesMeasure_real_limInfected_eq_div_choose τ a h0J, hev,
        infiniteSchedulesMeasure_real_card_priorAgents_eq (by omega), div_div]
    · by_cases h0J : (0 : Fin n) ∈ J
      · have hnot : ¬ (2 ≤ #J ∧ #J ≤ talpha n τ a) := by
          simpa [Finset.mem_Icc, h0J] using hJmem
        have h1J : 1 ≤ #J := Finset.card_pos.mpr ⟨0, h0J⟩
        have hα_lt : talpha n τ a < #J := by
          by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le h1J with hJ1 | hJ2
          · exact hJ0 (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0J)
              (by simp [← hJ1])).symm
          · exact hnot ⟨hJ2, hle⟩
        have hemp :
            {v : infiniteSchedules n |
                dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                  J} =
              ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hv
          have hc := congrArg Finset.card hv
          rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2] at hc
          split_ifs at hc with htα hlt_β
          · rw [Finset.card_singleton] at hc; omega
          · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)] at hc; omega
          · omega
          · omega
          · omega
        rw [hemp, measureReal_empty]
      · exact infiniteSchedulesMeasure_real_limInfected_eq_zero_of_notMem τ a h0J
  · rw [ite_eq_right hcase]
    have hbα : balpha n τ a ≤ talpha n τ a := by omega
    split_ifs with hJ0 hJmem hJn1 hJU
    · subst hJ0; exact prob_singleton
    · obtain ⟨h0J, hJicc⟩ := hJmem
      obtain ⟨h2J, hJβ⟩ := Finset.mem_Icc.mp hJicc
      have hev :
          {v : infiniteSchedules n |
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                #J} =
            {v : infiniteSchedules n | #(priorAgents v.1) = #J - 1} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
        split_ifs with htα hlt_β
        · rw [Finset.card_singleton]; omega
        · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
        · simp; omega
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        · simp; omega
      rw [infiniteSchedulesMeasure_real_limInfected_eq_div_choose τ a h0J, hev,
        infiniteSchedulesMeasure_real_card_priorAgents_eq (by omega), div_div]
    · obtain ⟨h0J, hJc⟩ := hJn1
      have hch : ((n - 1).choose (#J - 1) : ℝ) = (n : ℝ) - 1 := by
        have h1 : #J - 1 = n - 2 := by omega
        have h2 : n - 1 = (n - 2) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ n),
          Nat.cast_ofNat]
        ring
      rw [infiniteSchedulesMeasure_real_limInfected_eq_div_choose τ a h0J, hch, hJc,
        prob_card_limInfected_eq_sub_one_gt_tau hn hτ haτ ha1 hbα]
    · subst hJU
      exact prob_limInfected_eq_univ_gt_tau hn hτ haτ ha1 hbα
    · by_cases h0J : (0 : Fin n) ∈ J
      · have hnot_mem : ¬ (2 ≤ #J ∧ #J ≤ balpha n τ a - 1) := by
          simpa [Finset.mem_Icc, h0J] using hJmem
        have hnot_n1 : #J ≠ n - 1 := fun h ↦ hJn1 ⟨h0J, h⟩
        have h1J : 1 ≤ #J := Finset.card_pos.mpr ⟨0, h0J⟩
        have hne1 : #J ≠ 1 := fun h ↦ hJ0 (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr h0J) (by simp [h])).symm
        have hne_n : #J ≠ n := fun h ↦ hJU (Finset.eq_univ_of_card J (by simpa using h))
        have hJ_le_n : #J ≤ n := by simpa using Finset.card_le_univ J
        have hemp :
            {v : infiniteSchedules n |
                dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                  J} =
              ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hv
          have hc := congrArg Finset.card hv
          rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2] at hc
          split_ifs at hc with htα hlt_β
          · rw [Finset.card_singleton] at hc; exact hne1 hc.symm
          · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)] at hc
            exact hnot_mem ⟨by omega, by omega⟩
          · simp at hc; exact hne_n hc.symm
          · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin] at hc
            exact hnot_n1 hc.symm
          · simp at hc; exact hne_n hc.symm
        rw [hemp, measureReal_empty]
      · exact infiniteSchedulesMeasure_real_limInfected_eq_zero_of_notMem τ a h0J

/-- Theorem `\label{theo_3}` (`diseasepaper.tex:749-859`) under the exact boundary condition
`balpha n τ a ≤ talpha n τ a → talpha n τ a < n - 1` ensuring `stirlingEta` matches the
true escape probability. -/
theorem prob_limInfected_initialAction_gt_tau {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    (hbound : balpha n τ a ≤ talpha n τ a → talpha n τ a < n - 1) (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
      if talpha n τ a + 1 ≤ balpha n τ a then
        if J = {0} then 1 - ((talpha n τ a : ℝ) - 1) / (n : ℝ)
        else if (0 : Fin n) ∈ J ∧ #J ∈ Finset.Icc 2 (talpha n τ a) then
          1 / ((n : ℝ) * ((n - 1).choose (#J - 1) : ℝ))
        else 0
      else
        if J = {0} then 1 - ((talpha n τ a : ℝ) - 1) / (n : ℝ)
        else if (0 : Fin n) ∈ J ∧ #J ∈ Finset.Icc 2 (balpha n τ a - 1) then
          1 / ((n : ℝ) * ((n - 1).choose (#J - 1) : ℝ))
        else if (0 : Fin n) ∈ J ∧ #J = n - 1 then
          stirlingEta (talpha n τ a) (balpha n τ a) n / ((n : ℝ) - 1)
        else if J = Finset.univ then
          ((talpha n τ a : ℝ) - ((balpha n τ a : ℝ) - 1)) / (n : ℝ) -
            stirlingEta (talpha n τ a) (balpha n τ a) n
        else 0 := by
  rw [prob_limInfected_initialAction_gt_tau_repaired hn hτ haτ ha1 J]
  by_cases hcase : talpha n τ a + 1 ≤ balpha n τ a
  · simp only [hcase, ↓reduceIte]
  · simp only [hcase, ↓reduceIte]
    rw [repairedEta_eq_stirlingEta_of_lt (hbound (by omega))]

/-- Explicit counterexample at `(n, a, τ) = (5, 1 / 2, 1 / 4)` showing that unconditioned
`\label{theo_3}` with `stirlingEta` fails when `balpha ≤ talpha = n - 1`. -/
theorem counterexample_theo_3_boundary :
    let τ : ℝ := 1 / 4
    let a : unitInterval := ⟨1 / 2, by norm_num⟩
    let J : Finset (Fin 5) := {0, 1, 2, 3}
    1 / ((5 : ℝ) - 1) ≤ τ ∧ τ < (a : ℝ) ∧ a ≠ 1 ∧
      talpha 5 τ a = 4 ∧ balpha 5 τ a = 2 ∧
      (0 : Fin 5) ∈ J ∧ #J = 4 ∧
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimInfected (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 = J} =
        1 / 50 ∧
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimInfected (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 = J} ≠
        stirlingEta (talpha 5 τ a) (balpha 5 τ a) 5 / ((5 : ℝ) - 1) ∧
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimInfected (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 =
              Finset.univ} =
        13 / 25 ∧
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimInfected (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 =
              Finset.univ} ≠
        ((talpha 5 τ a : ℝ) - ((balpha 5 τ a : ℝ) - 1)) / (5 : ℝ) -
          stirlingEta (talpha 5 τ a) (balpha 5 τ a) 5 := by
  intro τ a J
  have h14 : (1 : ℝ) / ((5 : ℝ) - 1) ≤ τ := by norm_num [τ]
  have hτa : τ < (a : ℝ) := by norm_num [τ, a]
  have ha1 : a ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [a] at this
  have htα : talpha 5 τ a = 4 := by
    rw [talpha_def]
    have hv_calc : (1 - (((5 : ℕ) : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ))) = 4 := by
      norm_num [τ, a]
    rw [hv_calc]; norm_num
  have hbα : balpha 5 τ a = 2 := by
    rw [balpha_def]
    have hv_calc : (((5 : ℕ) : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ))) = 4 / 3 := by
      norm_num [τ, a]
    rw [hv_calc]
    have hfl : Nat.floor (4 / 3 : ℝ) = 1 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
    rw [hfl]
  have hJ0 : (0 : Fin 5) ∈ J := by decide
  have hJc : #J = 4 := by decide
  have hJ_rep := prob_limInfected_initialAction_gt_tau_repaired (n := 5) (by decide) h14 hτa ha1 J
  have hU_rep :=
    prob_limInfected_initialAction_gt_tau_repaired (n := 5) (by decide) h14 hτa ha1 Finset.univ
  have hnot_case : ¬ (talpha 5 τ a + 1 ≤ balpha 5 τ a) := by omega
  have hJ_ne0 : J ≠ ({0} : Finset (Fin 5)) := by decide
  have hJ_not_icc : ¬ ((0 : Fin 5) ∈ J ∧ #J ∈ Finset.Icc 2 (balpha 5 τ a - 1)) := by
    rw [hbα, hJc]; decide
  have hJ_val :
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimInfected (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 = J} =
        1 / 50 := by
    rw [hJ_rep, ite_eq_right hnot_case, ite_eq_right hJ_ne0, ite_eq_right hJ_not_icc,
      ite_eq_left (⟨hJ0, by rw [hJc]⟩ : (0 : Fin 5) ∈ J ∧ #J = 5 - 1), htα, hbα,
      repairedEta_five_four_two]
    norm_num
  have hU_ne0 : (Finset.univ : Finset (Fin 5)) ≠ {0} := by decide
  have hU_not_icc : ¬ ((0 : Fin 5) ∈ (Finset.univ : Finset (Fin 5)) ∧
      #(Finset.univ : Finset (Fin 5)) ∈ Finset.Icc 2 (balpha 5 τ a - 1)) := by
    rw [hbα]; decide
  have hU_not_n1 : ¬ ((0 : Fin 5) ∈ (Finset.univ : Finset (Fin 5)) ∧
      #(Finset.univ : Finset (Fin 5)) = 5 - 1) := by decide
  have hU_val :
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimInfected (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 =
              Finset.univ} =
        13 / 25 := by
    rw [hU_rep, ite_eq_right hnot_case, ite_eq_right hU_ne0, ite_eq_right hU_not_icc,
      ite_eq_right hU_not_n1, ite_eq_left rfl, htα, hbα, repairedEta_five_four_two]
    norm_num
  refine ⟨h14, hτa, ha1, htα, hbα, hJ0, hJc, hJ_val, ?_, hU_val, ?_⟩ <;>
    rw [htα, hbα, stirlingEta_five_four_two] <;>
    [rw [hJ_val]; rw [hU_val]] <;>
    norm_num

/-- Repaired Theorem `\label{thm_ac_4}` (`diseasepaper.tex:866-916`) valid for all
`1 / (n - 1) ≤ τ < a < 1` (`2 ≤ n`), using `repairedEta` and matching the stated interval
`m ∈ [tbeta, talpha]` (`diseasepaper.tex:875`). -/
theorem prob_limAction_initialAction_gt_tau_repaired {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1) :
    if talpha n τ a + 1 ≤ balpha n τ a then
      ((infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1} =
          1 - ((talpha n τ a : ℝ) - (tbeta n τ a : ℝ) + 1) / (n : ℝ)) ∧
        (∀ m ∈ Finset.Icc (tbeta n τ a) (talpha n τ a), ∀ x ∈ actionProfileClass n τ m,
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            1 / ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ))) ∧
        (∀ x : Fin n → unitInterval, x ≠ 1 →
          (∀ m ∈ Finset.Icc (tbeta n τ a) (talpha n τ a), x ∉ actionProfileClass n τ m) →
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            0)
    else
      ((infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1} =
          1 + ((bbeta n τ a : ℝ) - (balpha n τ a : ℝ)) / (n : ℝ) -
            repairedEta (talpha n τ a) (balpha n τ a) n) ∧
        (∀ m ∈ Finset.Icc (bbeta n τ a) (balpha n τ a - 1), ∀ x ∈ actionProfileClass n τ m,
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            1 / ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ))) ∧
        (∀ x ∈ actionProfileClass n τ (n - 1),
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            repairedEta (talpha n τ a) (balpha n τ a) n / ((n : ℝ) - 1)) ∧
        (∀ x : Fin n → unitInterval, x ≠ 1 →
          (∀ m ∈ Finset.Icc (bbeta n τ a) (balpha n τ a - 1), x ∉ actionProfileClass n τ m) →
          x ∉ actionProfileClass n τ (n - 1) →
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            0) := by
  have hn3 := three_le_of_supercritical hn hτ haτ ha1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hτ
  have ha_lt1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (unitInterval.coe_ne_one.mpr ha1)
  have hτ_lt1 : τ < 1 := haτ.trans ha_lt1
  have hprod_ge : 1 ≤ ((n : ℝ) - 1) * τ := by
    linarith [(div_le_iff₀ hn1_pos).mp hτ]
  have hfloor1 : 1 ≤ Nat.floor (((n : ℝ) - 1) * τ) := Nat.le_floor (by simpa using hprod_ge)
  have hnm1_gt : ((n : ℝ) - 1) * τ < ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    nlinarith
  have hlt_iff : ∀ m : ℕ, ((n : ℝ) - 1) * τ < (m : ℝ) ↔
      Nat.floor (((n : ℝ) - 1) * τ) + 1 ≤ m := by
    intro m
    rw [← Nat.lt_iff_add_one_le]
    exact (Nat.floor_lt (by positivity)).symm
  have hα1 := one_le_talpha n τ a
  have hα_le := talpha_le_sub hn hτ ha1
  have hβ2 := two_le_balpha hn hτ haτ ha1
  have htβ2 : 2 ≤ tbeta n τ a := by rw [tbeta_def]; exact le_min (by omega) (by omega)
  have hbβ2 : 2 ≤ bbeta n τ a := by rw [bbeta_def]; exact le_min (by omega) hβ2
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hcase : talpha n τ a + 1 ≤ balpha n τ a
  · rw [ite_eq_left hcase]
    have hm_prop : ∀ {m : ℕ}, m ∈ Finset.Icc (tbeta n τ a) (talpha n τ a) →
        2 ≤ m ∧ m < n ∧ ((n : ℝ) - 1) * τ < (m : ℝ) := by
      intro m hm
      obtain ⟨htβm, hmα⟩ := Finset.mem_Icc.mp hm
      have hfl_m : Nat.floor (((n : ℝ) - 1) * τ) + 1 ≤ m := by
        rw [tbeta_def] at htβm; omega
      exact ⟨htβ2.trans htβm, by omega, (hlt_iff m).mpr hfl_m⟩
    refine ⟨?_, ?_, ?_⟩
    · have hev :
          {v : infiniteSchedules n |
              (#(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) :
                  ℝ) ≤ ((n : ℝ) - 1) * τ ∨
                #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                  n} =
            {v : infiniteSchedules n |
              #(priorAgents v.1) ∈ insert 0 (Finset.Ico 1 (tbeta n τ a - 1)) ∪
                Finset.Ico (talpha n τ a) n} := by
        ext v
        simp only [Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
        rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
        split_ifs with hα_le hlt_β
        · rw [Finset.card_singleton]
          refine iff_of_true (Or.inl (by simpa using hprod_ge))
            (Or.inr ⟨hα_le, card_priorAgents_lt v.1⟩)
        · push Not at hα_le
          rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]
          have hlt_n : #(priorAgents v.1) + 1 ≠ n := by omega
          simp only [hlt_n, or_false]
          by_cases hN0 : #(priorAgents v.1) = 0
          · refine iff_of_true ?_ (Or.inl (Or.inl hN0))
            simpa [hN0] using hprod_ge
          · have h1N : 1 ≤ #(priorAgents v.1) := Nat.pos_of_ne_zero hN0
            have hnot : ¬ (talpha n τ a ≤ #(priorAgents v.1) ∧ #(priorAgents v.1) < n) := by omega
            simp only [hnot, or_false, hN0, false_or]
            rw [← not_lt, hlt_iff]
            constructor
            · intro hnot'
              refine ⟨h1N, ?_⟩
              have hlt_fl : #(priorAgents v.1) + 1 < Nat.floor (((n : ℝ) - 1) * τ) + 1 := by omega
              have hlt_α : #(priorAgents v.1) + 1 < talpha n τ a + 1 := by omega
              have hlt_β' : #(priorAgents v.1) + 1 < tbeta n τ a := lt_min hlt_fl hlt_α
              omega
            · rintro ⟨_, hlt_β'⟩
              have hβ_le_fl : tbeta n τ a ≤ Nat.floor (((n : ℝ) - 1) * τ) + 1 := min_le_left _ _
              omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      let S : Finset ℕ :=
        insert 0 (Finset.Ico 1 (tbeta n τ a - 1)) ∪ Finset.Ico (talpha n τ a) n
      have hS_lt : ∀ l ∈ S, l < n := by
        intro l hl
        rcases Finset.mem_union.mp hl with hl1 | hl2
        · rcases Finset.mem_insert.mp hl1 with rfl | hl1'
          · exact NeZero.pos n
          · have h1 := (Finset.mem_Ico.mp hl1').2
            have h2 : tbeta n τ a ≤ talpha n τ a + 1 := min_le_right _ _
            omega
        · exact (Finset.mem_Ico.mp hl2).2
      have hdisj : Disjoint (insert 0 (Finset.Ico 1 (tbeta n τ a - 1)))
          (Finset.Ico (talpha n τ a) n) := by
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        have hα_ge : talpha n τ a ≤ l := (Finset.mem_Ico.mp hl2).1
        have hβ_le : tbeta n τ a ≤ talpha n τ a + 1 := min_le_right _ _
        rcases Finset.mem_insert.mp hl1 with rfl | hl1'
        · omega
        · have := (Finset.mem_Ico.mp hl1').2; omega
      have h0_not : 0 ∉ Finset.Ico 1 (tbeta n τ a - 1) := fun h ↦ by
        have := (Finset.mem_Ico.mp h).1; omega
      have hcardS : (#S : ℝ) = (n : ℝ) - ((talpha n τ a : ℝ) - (tbeta n τ a : ℝ) + 1) := by
        have hS1 : #(insert 0 (Finset.Ico 1 (tbeta n τ a - 1))) = 1 + (tbeta n τ a - 2) := by
          rw [Finset.card_insert_of_notMem h0_not, Nat.card_Ico]; omega
        have hS2 : #(Finset.Ico (talpha n τ a) n) = n - talpha n τ a := Nat.card_Ico _ _
        have hc : #S = 1 + (tbeta n τ a - 2) + (n - talpha n τ a) := by
          dsimp only [S]; rw [Finset.card_union_of_disjoint hdisj, hS1, hS2]
        rw [hc]
        have h1 : ((tbeta n τ a - 2 : ℕ) : ℝ) = (tbeta n τ a : ℝ) - 2 := by
          rw [Nat.cast_sub htβ2]; norm_num
        have h2 : ((n - talpha n τ a : ℕ) : ℝ) = (n : ℝ) - (talpha n τ a : ℝ) :=
          Nat.cast_sub (hα_le.trans (Nat.sub_le n 1))
        push_cast; rw [h1, h2]; ring
      rw [infiniteSchedulesMeasure_real_limAction_eq_one hτ_pos a, hev,
        infiniteSchedulesMeasure_real_card_priorAgents_mem S hS_lt, hcardS, sub_div, div_self hn_ne]
    · intro m hm x hx
      obtain ⟨hm2, hmn, hm_gt⟩ := hm_prop hm
      have hmα := (Finset.mem_Icc.mp hm).2
      have hev :
          {v : infiniteSchedules n |
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                m} =
            {v : infiniteSchedules n | #(priorAgents v.1) = m - 1} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
        split_ifs with hle hlt_β
        · rw [Finset.card_singleton]; omega
        · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      rw [infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass hτ_pos a
        (by omega) hmn hm_gt hx, hev, infiniteSchedulesMeasure_real_card_priorAgents_eq (by omega),
        div_div]
    · intro x hx1 hxA
      have hemp :
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hact
        let I := dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1
        have hI_le : #I ≤ talpha n τ a := by
          dsimp only [I]
          rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
          split_ifs with hle hlt_β
          · simp [hα1]
          · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
          · omega
          · omega
          · omega
        by_cases hI_sub : (#I : ℝ) ≤ ((n : ℝ) - 1) * τ
        · exact hx1
            (hact.symm.trans (dvspLimAction_eq_one_of_card_limInfected_le hτ_pos v.2 hI_sub))
        · push Not at hI_sub
          have h0I : (0 : Fin n) ∈ I := zero_mem_dvspLimInfected_initial (completeGraph n) τ a v.1
          have hβ_le : tbeta n τ a ≤ #I := (min_le_left _ _).trans ((hlt_iff #I).mp hI_sub)
          have hmem := dvspLimAction_mem_actionProfileClass_of_lt hτ_pos v.2 h0I hI_sub
          rw [hact] at hmem
          exact hxA #I (Finset.mem_Icc.mpr ⟨hβ_le, hI_le⟩) hmem
      rw [hemp, measureReal_empty]
  · rw [ite_eq_right hcase]
    have hbα : balpha n τ a ≤ talpha n τ a := by omega
    have hm_prop : ∀ {m : ℕ}, m ∈ Finset.Icc (bbeta n τ a) (balpha n τ a - 1) →
        2 ≤ m ∧ m < n ∧ ((n : ℝ) - 1) * τ < (m : ℝ) := by
      intro m hm
      obtain ⟨hbβm, hmβ⟩ := Finset.mem_Icc.mp hm
      have hfl_m : Nat.floor (((n : ℝ) - 1) * τ) + 1 ≤ m := by
        rw [bbeta_def] at hbβm; omega
      exact ⟨hbβ2.trans hbβm, by omega, (hlt_iff m).mpr hfl_m⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hpart :
          {v : infiniteSchedules n |
              (#(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) :
                  ℝ) ≤ ((n : ℝ) - 1) * τ ∨
                #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                  n} =
            {v : infiniteSchedules n |
              #(priorAgents v.1) ∈ insert 0 (Finset.Ico 1 (bbeta n τ a - 1)) ∪
                Finset.Ico (talpha n τ a) n} ∪
              {v : infiniteSchedules n |
                dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                  Finset.univ} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_union, Finset.mem_insert,
          Finset.mem_Ico]
        rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
        have hnotU_sing : ({0} : Finset (Fin n)) ≠ Finset.univ := fun h ↦ by
          have := congrArg Finset.card h; simp at this; omega
        split_ifs with htα hlt_β hv1 hsub
        · rw [Finset.card_singleton]
          refine iff_of_true (Or.inl (by simpa using hprod_ge))
            (Or.inl (Or.inr ⟨htα, card_priorAgents_lt v.1⟩))
        · push Not at htα
          rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]
          have hlt_n : #(priorAgents v.1) + 1 ≠ n := by omega
          have hneU : insert 0 (priorAgents v.1) ≠ Finset.univ := fun h ↦ by
            have := congrArg Finset.card h
            rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1),
              Finset.card_univ, Fintype.card_fin] at this
            omega
          simp only [hlt_n, hneU, or_false]
          by_cases hN0 : #(priorAgents v.1) = 0
          · refine iff_of_true ?_ (Or.inl (Or.inl hN0))
            simpa [hN0] using hprod_ge
          · have h1N : 1 ≤ #(priorAgents v.1) := Nat.pos_of_ne_zero hN0
            have hnot : ¬ (talpha n τ a ≤ #(priorAgents v.1) ∧ #(priorAgents v.1) < n) := by omega
            simp only [hnot, or_false, hN0, false_or]
            rw [← not_lt, hlt_iff]
            constructor
            · intro hnot'
              refine ⟨h1N, ?_⟩
              have hlt_fl : #(priorAgents v.1) + 1 < Nat.floor (((n : ℝ) - 1) * τ) + 1 := by omega
              have hlt_β' : #(priorAgents v.1) + 1 < bbeta n τ a := lt_min hlt_fl hlt_β
              omega
            · rintro ⟨_, hlt_β'⟩
              have hβ_le_fl : bbeta n τ a ≤ Nat.floor (((n : ℝ) - 1) * τ) + 1 := min_le_left _ _
              omega
        · refine iff_of_true (Or.inr (by simp)) (Or.inr rfl)
        · have hnot_le : ¬ ((#(Finset.univ.erase (v.1 (firstMoveTime v.1 0 + 1))) : ℝ) ≤
              ((n : ℝ) - 1) * τ) := by
            push Not
            rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have hcard_ne : #(Finset.univ.erase (v.1 (firstMoveTime v.1 0 + 1))) ≠ n := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          have hneU : Finset.univ.erase (v.1 (firstMoveTime v.1 0 + 1)) ≠ Finset.univ := fun h ↦ by
            have := congrArg Finset.card h
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              at this
            omega
          refine iff_of_false (fun h ↦ h.elim hnot_le hcard_ne) ?_
          rintro (((h0 | ⟨h1, hlt_β'⟩) | ⟨hα', _⟩) | hU)
          · omega
          · have hlt_b : #(priorAgents v.1) + 1 < bbeta n τ a := by omega
            have hle_b : bbeta n τ a ≤ balpha n τ a := min_le_right _ _
            omega
          · exact absurd hα' htα
          · exact hneU hU
        · refine iff_of_true (Or.inr (by simp)) (Or.inr rfl)
      let S : Finset ℕ :=
        insert 0 (Finset.Ico 1 (bbeta n τ a - 1)) ∪ Finset.Ico (talpha n τ a) n
      let A1 : Set (infiniteSchedules n) := {v | #(priorAgents v.1) ∈ S}
      let A2 : Set (infiniteSchedules n) :=
        {v | dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
          Finset.univ}
      have hdisjA : Disjoint A1 A2 := by
        rw [Set.disjoint_left]
        intro v hv1 hv2
        have hmemS : #(priorAgents v.1) ∈ S := hv1
        have hI := congrArg Finset.card hv2
        rw [Finset.card_univ, Fintype.card_fin] at hI
        rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2] at hI
        split_ifs at hI with htα hlt_β
        · simp at hI; omega
        · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)] at hI; omega
        · simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hmemS
          rcases hmemS with (h0 | ⟨_, hlt_β'⟩) | ⟨hα', _⟩
          · omega
          · have hlt_b : #(priorAgents v.1) + 1 < bbeta n τ a := by omega
            have hle_b : bbeta n τ a ≤ balpha n τ a := min_le_right _ _
            omega
          · exact absurd hα' htα
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            at hI
          omega
        · simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hmemS
          rcases hmemS with (h0 | ⟨_, hlt_β'⟩) | ⟨hα', _⟩
          · omega
          · have hlt_b : #(priorAgents v.1) + 1 < bbeta n τ a := by omega
            have hle_b : bbeta n τ a ≤ balpha n τ a := min_le_right _ _
            omega
          · exact absurd hα' htα
      have hmeas_1 : MeasurableSet A1 := by
        have hu : A1 = ⋃ l ∈ S, {v : infiniteSchedules n | #(priorAgents v.1) = l} := by
          ext v; simp [A1]
        rw [hu]
        exact MeasurableSet.biUnion (Finset.countable_toSet S) fun l _ ↦ by
          have hm : MeasurableSet {v : ℕ → Fin n | #(priorAgents v) = l} := by
            let Q := (Finset.univ.erase (0 : Fin n)).powersetCard l
            have heq : {v : ℕ → Fin n | #(priorAgents v) = l} =
                ⋃ W ∈ Q, {v : ℕ → Fin n | priorAgents v = W} := by
              ext v
              simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Q, Finset.mem_powersetCard]
              refine ⟨fun hc ↦ ⟨priorAgents v, ⟨fun j hj ↦ Finset.mem_erase.mpr
                ⟨fun h0 ↦ zero_notMem_priorAgents v (h0 ▸ hj), Finset.mem_univ j⟩, hc⟩, rfl⟩,
                fun ⟨W, ⟨_, hc⟩, hW⟩ ↦ hW ▸ hc⟩
            rw [heq]
            exact MeasurableSet.biUnion (Finset.countable_toSet Q) fun W _ ↦
              measurableSet_priorAgents_eq W
          exact hm.preimage measurable_subtype_coe
      have hmeas_2 : MeasurableSet A2 :=
        (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
      have hS_lt : ∀ l ∈ S, l < n := by
        intro l hl
        rcases Finset.mem_union.mp hl with hl1 | hl2
        · rcases Finset.mem_insert.mp hl1 with rfl | hl1'
          · exact NeZero.pos n
          · have h1 := (Finset.mem_Ico.mp hl1').2
            have h2 : bbeta n τ a ≤ balpha n τ a := min_le_right _ _
            omega
        · exact (Finset.mem_Ico.mp hl2).2
      have hdisjS : Disjoint (insert 0 (Finset.Ico 1 (bbeta n τ a - 1)))
          (Finset.Ico (talpha n τ a) n) := by
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        have hα_ge : talpha n τ a ≤ l := (Finset.mem_Ico.mp hl2).1
        have h2 : bbeta n τ a ≤ balpha n τ a := min_le_right _ _
        rcases Finset.mem_insert.mp hl1 with rfl | hl1'
        · omega
        · have := (Finset.mem_Ico.mp hl1').2; omega
      have h0_not : 0 ∉ Finset.Ico 1 (bbeta n τ a - 1) := fun h ↦ by
        have := (Finset.mem_Ico.mp h).1; omega
      have hcardS : (#S : ℝ) = (n : ℝ) - ((talpha n τ a : ℝ) - (bbeta n τ a : ℝ) + 1) := by
        have hS1 : #(insert 0 (Finset.Ico 1 (bbeta n τ a - 1))) = 1 + (bbeta n τ a - 2) := by
          rw [Finset.card_insert_of_notMem h0_not, Nat.card_Ico]; omega
        have hS2 : #(Finset.Ico (talpha n τ a) n) = n - talpha n τ a := Nat.card_Ico _ _
        have hc : #S = 1 + (bbeta n τ a - 2) + (n - talpha n τ a) := by
          dsimp only [S]; rw [Finset.card_union_of_disjoint hdisjS, hS1, hS2]
        rw [hc]
        have h1 : ((bbeta n τ a - 2 : ℕ) : ℝ) = (bbeta n τ a : ℝ) - 2 := by
          rw [Nat.cast_sub hbβ2]; norm_num
        have h2 : ((n - talpha n τ a : ℕ) : ℝ) = (n : ℝ) - (talpha n τ a : ℝ) :=
          Nat.cast_sub (hα_le.trans (Nat.sub_le n 1))
        push_cast; rw [h1, h2]; ring
      have hA1 : (infiniteSchedulesMeasure n).real A1 =
          1 - ((talpha n τ a : ℝ) - (bbeta n τ a : ℝ) + 1) / (n : ℝ) := by
        dsimp only [A1]
        rw [infiniteSchedulesMeasure_real_card_priorAgents_mem S hS_lt, hcardS, sub_div,
          div_self hn_ne]
      have hA2 := prob_limInfected_eq_univ_gt_tau hn hτ haτ ha1 hbα
      rw [infiniteSchedulesMeasure_real_limAction_eq_one hτ_pos a, hpart,
        measureReal_union hdisjA hmeas_2, hA1, hA2]
      ring
    · intro m hm x hx
      obtain ⟨_, hmn, hm_gt⟩ := hm_prop hm
      have hmb := (Finset.mem_Icc.mp hm).2
      have hev :
          {v : infiniteSchedules n |
              #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
                m} =
            {v : infiniteSchedules n | #(priorAgents v.1) = m - 1} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
        split_ifs with htα hlt_β
        · rw [Finset.card_singleton]; omega
        · rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
        · simp; omega
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        · simp; omega
      rw [infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass hτ_pos a
        (by omega) hmn hm_gt hx, hev, infiniteSchedulesMeasure_real_card_priorAgents_eq (by omega),
        div_div]
    · intro x hx
      rw [infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass hτ_pos a
        (by omega) (by omega) hnm1_gt hx,
        prob_card_limInfected_eq_sub_one_gt_tau hn hτ haτ ha1 hbα]
      have hch : ((n - 1).choose (n - 1 - 1) : ℝ) = (n : ℝ) - 1 := by
        have h1 : n - 1 - 1 = n - 2 := by omega
        have h2 : n - 1 = (n - 2) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ n),
          Nat.cast_ofNat]
        ring
      rw [hch]
    · intro x hx1 hxA hxAn1
      have hemp :
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hact
        let I := dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1
        by_cases hI_sub : (#I : ℝ) ≤ ((n : ℝ) - 1) * τ
        · exact hx1
            (hact.symm.trans (dvspLimAction_eq_one_of_card_limInfected_le hτ_pos v.2 hI_sub))
        · push Not at hI_sub
          have h0I : (0 : Fin n) ∈ I := zero_mem_dvspLimInfected_initial (completeGraph n) τ a v.1
          have hcard_cases : #I ≤ balpha n τ a - 1 ∨ #I = n - 1 ∨ #I = n := by
            dsimp only [I]
            rw [dvspLimInfected_initialAction_gt_tau hn hτ haτ ha1 v.2]
            split_ifs
            · left; simp; omega
            · left; rw [Finset.card_insert_of_notMem (zero_notMem_priorAgents v.1)]; omega
            · right; right; simp
            · right; left; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin]
            · right; right; simp
          rcases hcard_cases with hI_le | hI_n1 | hI_n
          · have hβ_le : bbeta n τ a ≤ #I := (min_le_left _ _).trans ((hlt_iff #I).mp hI_sub)
            have hmem := dvspLimAction_mem_actionProfileClass_of_lt hτ_pos v.2 h0I hI_sub
            rw [hact] at hmem
            exact hxA #I (Finset.mem_Icc.mpr ⟨hβ_le, hI_le⟩) hmem
          · have hmem := dvspLimAction_mem_actionProfileClass_of_lt hτ_pos v.2 h0I hI_sub
            rw [hI_n1, hact] at hmem
            exact hxAn1 hmem
          · have huniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI_n)
            have h1 : dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                1 := by
              funext i
              exact dvspLimAction_eq_one_of_mem_limInfected v.2
                (by rw [show dvspLimInfected (completeGraph n) (constImmunity n τ)
                  (initialState n a) v.1 = Finset.univ from huniv]; exact Finset.mem_univ i)
            exact hx1 (hact.symm.trans h1)
      rw [hemp, measureReal_empty]

/-- Theorem `\label{thm_ac_4}` (`diseasepaper.tex:866-916`) under the exact boundary condition
`balpha n τ a ≤ talpha n τ a → talpha n τ a < n - 1`. -/
theorem prob_limAction_initialAction_gt_tau {n : ℕ} [NeZero n] (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 1 / ((n : ℝ) - 1) ≤ τ) {a : unitInterval} (haτ : τ < (a : ℝ)) (ha1 : a ≠ 1)
    (hbound : balpha n τ a ≤ talpha n τ a → talpha n τ a < n - 1) :
    if talpha n τ a + 1 ≤ balpha n τ a then
      ((infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1} =
          1 - ((talpha n τ a : ℝ) - (tbeta n τ a : ℝ) + 1) / (n : ℝ)) ∧
        (∀ m ∈ Finset.Icc (tbeta n τ a) (talpha n τ a), ∀ x ∈ actionProfileClass n τ m,
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            1 / ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ))) ∧
        (∀ x : Fin n → unitInterval, x ≠ 1 →
          (∀ m ∈ Finset.Icc (tbeta n τ a) (talpha n τ a), x ∉ actionProfileClass n τ m) →
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            0)
    else
      ((infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1} =
          1 + ((bbeta n τ a : ℝ) - (balpha n τ a : ℝ)) / (n : ℝ) -
            stirlingEta (talpha n τ a) (balpha n τ a) n) ∧
        (∀ m ∈ Finset.Icc (bbeta n τ a) (balpha n τ a - 1), ∀ x ∈ actionProfileClass n τ m,
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            1 / ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ))) ∧
        (∀ x ∈ actionProfileClass n τ (n - 1),
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            stirlingEta (talpha n τ a) (balpha n τ a) n / ((n : ℝ) - 1)) ∧
        (∀ x : Fin n → unitInterval, x ≠ 1 →
          (∀ m ∈ Finset.Icc (bbeta n τ a) (balpha n τ a - 1), x ∉ actionProfileClass n τ m) →
          x ∉ actionProfileClass n τ (n - 1) →
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
            0) := by
  have hrep := prob_limAction_initialAction_gt_tau_repaired hn hτ haτ ha1
  by_cases hcase : talpha n τ a + 1 ≤ balpha n τ a
  · rw [ite_eq_left hcase] at hrep ⊢; exact hrep
  · rw [ite_eq_right hcase] at hrep ⊢
    rwa [repairedEta_eq_stirlingEta_of_lt (hbound (by omega))] at hrep

/-- Explicit counterexample at `(n, a, τ) = (5, 1 / 2, 1 / 4)` showing that unconditioned
`\label{thm_ac_4}` with `stirlingEta` fails when `balpha ≤ talpha = n - 1`. -/
theorem counterexample_thm_ac_4_boundary :
    let τ : ℝ := 1 / 4
    let a : unitInterval := ⟨1 / 2, by norm_num⟩
    let x₀ : Fin 5 → unitInterval := profileOfInfected τ ({0, 1, 2, 3} : Finset (Fin 5))
    1 / ((5 : ℝ) - 1) ≤ τ ∧ τ < (a : ℝ) ∧ a ≠ 1 ∧
      talpha 5 τ a = 4 ∧ balpha 5 τ a = 2 ∧ bbeta 5 τ a = 2 ∧
      x₀ ∈ actionProfileClass 5 τ 4 ∧
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimAction (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 = 1} =
        23 / 25 ∧
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimAction (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 = 1} ≠
        1 + ((bbeta 5 τ a : ℝ) - (balpha 5 τ a : ℝ)) / (5 : ℝ) -
          stirlingEta (talpha 5 τ a) (balpha 5 τ a) 5 ∧
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimAction (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 = x₀} =
        1 / 50 ∧
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimAction (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 = x₀} ≠
        stirlingEta (talpha 5 τ a) (balpha 5 τ a) 5 / ((5 : ℝ) - 1) := by
  intro τ a x₀
  have h14 : (1 : ℝ) / ((5 : ℝ) - 1) ≤ τ := by norm_num [τ]
  have hτa : τ < (a : ℝ) := by norm_num [τ, a]
  have ha1 : a ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [a] at this
  have htα : talpha 5 τ a = 4 := by
    rw [talpha_def]
    have hv_calc : (1 - (((5 : ℕ) : ℝ) - 1) * (a : ℝ) * τ) / (τ * (1 - (a : ℝ))) = 4 := by
      norm_num [τ, a]
    rw [hv_calc]; norm_num
  have hbα : balpha 5 τ a = 2 := by
    rw [balpha_def]
    have hv_calc : (((5 : ℕ) : ℝ) - 1) * (a : ℝ) * τ / ((a : ℝ) - τ * (1 - (a : ℝ))) = 4 / 3 := by
      norm_num [τ, a]
    rw [hv_calc]
    have hfl : Nat.floor (4 / 3 : ℝ) = 1 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
    rw [hfl]
  have hbβ : bbeta 5 τ a = 2 := by
    rw [bbeta_def, hbα]
    have hfl : Nat.floor ((((5 : ℕ) : ℝ) - 1) * τ) = 1 :=
      Nat.floor_eq_iff (by norm_num [τ]) |>.mpr (by norm_num [τ])
    rw [hfl]
    norm_num
  have hx₀ : x₀ ∈ actionProfileClass 5 τ 4 := by
    rw [mem_actionProfileClass_iff_exists_finset (by norm_num [τ]) (by norm_num [τ]) (by decide)]
    exact ⟨{0, 1, 2, 3}, by decide, by decide, rfl⟩
  have hrep := prob_limAction_initialAction_gt_tau_repaired (n := 5) (by decide) h14 hτa ha1
  have hnot_case : ¬ (talpha 5 τ a + 1 ≤ balpha 5 τ a) := by omega
  rw [ite_eq_right hnot_case] at hrep
  have h1_val :
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimAction (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 = 1} =
        23 / 25 := by
    have h := hrep.1
    rw [htα, hbα, hbβ, repairedEta_five_four_two] at h
    linarith
  have hx₀_val :
      (infiniteSchedulesMeasure 5).real
          {v : infiniteSchedules 5 |
            dvspLimAction (completeGraph 5) (constImmunity 5 τ) (initialState 5 a) v.1 = x₀} =
        1 / 50 := by
    have h := hrep.2.2.1 x₀ hx₀
    rw [htα, hbα, repairedEta_five_four_two] at h
    linarith
  refine ⟨h14, hτa, ha1, htα, hbα, hbβ, hx₀, h1_val, ?_, hx₀_val, ?_⟩
  · rw [htα, hbα, hbβ, stirlingEta_five_four_two, h1_val]
    norm_num
  · rw [htα, hbα, stirlingEta_five_four_two, hx₀_val]
    norm_num

end SupercriticalAction

end Papers.arxiv_2303_09771
