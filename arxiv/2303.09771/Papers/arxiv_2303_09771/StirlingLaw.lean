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

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2303_09771.AgentMeasure

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stirling Generating Series, Prior-Mover Distribution, and Escape Probabilities

Exact evaluation of the Stirling second-kind generating series, joint and marginal probability
distributions of `(firstMoveTime v 0, priorAgents v)`, and the escape
probability series `stirlingEta` and its boundary-corrected counterpart `repairedEta`.

## Main declarations

- `Papers.arxiv_2303_09771.summable_stirlingSecond_div_pow`,
  `tsum_stirlingSecond_div_pow`: $\sum_{s=0}^\infty \genfrac{\{}{\}}{0pt}{}{s}{w} / n^s =
  (n - 1 - w)! / (n - 1)!$ for $w < n$.
- `Papers.arxiv_2303_09771.agentSeqMeasure_real_firstMoveTime_zero_and_priorAgents_eq`,
  `agentSeqMeasure_real_priorAgents_eq_and_next_eq`,
  `agentSeqMeasure_real_priorAgents_eq_and_next_two_eq`,
  `agentSeqMeasure_real_priorAgents_eq`: joint and prefix-conditioned laws of `N_1`.
- `Papers.arxiv_2303_09771.agentSeqMeasure_real_card_priorAgents_eq`,
  `infiniteSchedulesMeasure_real_card_priorAgents_eq`: uniform law $\mathbb{P}(|N_1| = l) = 1 / n$.
- `Papers.arxiv_2303_09771.stirlingEta`, `repairedEta`, `repairedEta_eq_stirlingEta_of_lt`,
  `stirlingEta_eq_sum`, `stirlingEta_five_four_two`,
  `repairedEta_five_four_two`: escape probability $\eta(\tilde{\alpha}, \bar{\alpha}, n)$ and its
  $w = n - 2$ boundary correction.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:310-315`: `agentSeqMeasure_real_card_priorAgents_eq`,
  `infiniteSchedulesMeasure_real_card_priorAgents_eq`, `agentSeqMeasure_real_priorAgents_eq`.
- `diseasepaper.tex:858, 914, 1484-1509, 1850-1864`: `stirlingEta`, `repairedEta`,
  `stirlingEta_eq_sum`, `agentSeqMeasure_real_priorAgents_eq_and_next_eq`,
  `agentSeqMeasure_real_priorAgents_eq_and_next_two_eq`.

## Formalization Notes

In `arXiv:2303.09771v1`, `\label{theo_3}` (`diseasepaper.tex:858`) and `\label{thm_ac_4}`
(`diseasepaper.tex:914`), derived via `\label{cl_2}` (`diseasepaper.tex:1758`) and
`diseasepaper.tex:1852-1858`, define $\eta(\tilde{\alpha}, \bar{\alpha}, n)$ (`stirlingEta`) by
requiring both $\undertilde{v}_{k_1 + 1} = i$ and $\undertilde{v}_{k_1 + 2} = i$ for every
$w = |N_1(\undertilde{v})| \in \{\bar{\alpha} - 1, \ldots, \tilde{\alpha} - 1\}$. When
$\bar{\alpha} \le \tilde{\alpha} = n - 1$, the top index $w = n - 2$ leaves a single uninfected
agent $i \notin N_1(\undertilde{v}) \cup \{1\}$ at epoch $k_1 + 1$, so $r_i(S_{k_1 + 1}) = 1$
immediately and agent $i$ updates to action $\tau$ at $k_1 + 1$ without requiring
$\undertilde{v}_{k_1 + 2} = i$. Consequently, the $w = n - 2$ term contributes $1 / n^2$ rather
than $1 / n^3$, an increment of $(n - 1) / n^3$ captured by `repairedEta` (for instance, at
$(\tilde{\alpha}, \bar{\alpha}, n) = (4, 2, 5)$, `stirlingEta 4 2 5 = 6 / 125` whereas
`repairedEta 4 2 5 = 2 / 25`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2303_09771

section StirlingAndPriorAgents

private lemma stirlingSecond_le_pow (s w : ℕ) : s.stirlingSecond w ≤ w ^ s := by
  have hcard :
      w.factorial * s.stirlingSecond w = #{f : Fin s → Fin w | Function.Surjective f} := by
    simpa [Fintype.card_fin] using (Finset.card_filter_surjective (α := Fin s) (β := Fin w)).symm
  have hle : #{f : Fin s → Fin w | Function.Surjective f} ≤ w ^ s := by
    calc
      #{f : Fin s → Fin w | Function.Surjective f} ≤ #(Finset.univ : Finset (Fin s → Fin w)) :=
        Finset.card_filter_le _ _
      _ = w ^ s := by simp
  calc
    s.stirlingSecond w = 1 * s.stirlingSecond w := (one_mul _).symm
    _ ≤ w.factorial * s.stirlingSecond w :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.factorial_pos w))
    _ ≤ w ^ s := hcard.trans_le hle

/-- For `w < n` (`[NeZero n]`), the Stirling power series $\sum_{s=0}^\infty
\genfrac{\{}{\}}{0pt}{}{s}{w} / n^s$ is summable in `ℝ`. -/
theorem summable_stirlingSecond_div_pow {n : ℕ} [NeZero n] {w : ℕ} (hw : w < n) :
    Summable (fun s : ℕ ↦ (s.stirlingSecond w : ℝ) / (n : ℝ) ^ s) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hr_nonneg : 0 ≤ (w : ℝ) / n := by positivity
  have hr_lt : (w : ℝ) / n < 1 := (div_lt_one hn_pos).2 (Nat.cast_lt.2 hw)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_)
    (summable_geometric_of_lt_one hr_nonneg hr_lt)
  rw [div_pow]
  gcongr
  exact_mod_cast stirlingSecond_le_pow s w

/-- Closed-form evaluation $\sum_{s=0}^\infty \genfrac{\{}{\}}{0pt}{}{s}{w} / n^s =
(n - 1 - w)! / (n - 1)!$ for every `w < n` (`[NeZero n]`). -/
theorem tsum_stirlingSecond_div_pow {n : ℕ} [NeZero n] {w : ℕ} (hw : w < n) :
    (∑' s : ℕ, (s.stirlingSecond w : ℝ) / (n : ℝ) ^ s) =
      ((n - 1 - w).factorial : ℝ) / ((n - 1).factorial : ℝ) := by
  induction w with
  | zero =>
    have h0 :
        (∑' s : ℕ, (s.stirlingSecond 0 : ℝ) / (n : ℝ) ^ s) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro s hs
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
        simp
    have hfac : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [h0, Nat.sub_zero, div_self hfac]
  | succ w ih =>
    have hw_lt : w < n := Nat.lt_of_succ_lt hw
    have hsum1 : Summable (fun s : ℕ ↦ (s.stirlingSecond (w + 1) : ℝ) / (n : ℝ) ^ s) :=
      summable_stirlingSecond_div_pow hw
    have hsum0 : Summable (fun s : ℕ ↦ (s.stirlingSecond w : ℝ) / (n : ℝ) ^ s) :=
      summable_stirlingSecond_div_pow hw_lt
    set S₁ : ℝ := ∑' s : ℕ, (s.stirlingSecond (w + 1) : ℝ) / (n : ℝ) ^ s
    set S₀ : ℝ := ∑' s : ℕ, (s.stirlingSecond w : ℝ) / (n : ℝ) ^ s
    have hstep :
        S₁ = ((w + 1 : ℝ) / n) * S₁ + (1 / (n : ℝ)) * S₀ := by
      have hterm :
          (fun s : ℕ ↦ ((s + 1).stirlingSecond (w + 1) : ℝ) / (n : ℝ) ^ (s + 1)) =
            fun s : ℕ ↦
              ((w + 1 : ℝ) / n) * ((s.stirlingSecond (w + 1) : ℝ) / (n : ℝ) ^ s) +
                (1 / (n : ℝ)) * ((s.stirlingSecond w : ℝ) / (n : ℝ) ^ s) := by
        ext s
        rw [Nat.stirlingSecond_succ_succ, pow_succ']
        push_cast
        ring
      calc
        S₁ = ((Nat.stirlingSecond 0 (w + 1) : ℝ) / (n : ℝ) ^ 0) +
              ∑' s : ℕ, ((s + 1).stirlingSecond (w + 1) : ℝ) / (n : ℝ) ^ (s + 1) :=
          hsum1.tsum_eq_zero_add
        _ = ∑' s : ℕ, ((s + 1).stirlingSecond (w + 1) : ℝ) / (n : ℝ) ^ (s + 1) := by
          simp only [Nat.stirlingSecond_zero_succ, Nat.cast_zero, pow_zero, div_one, zero_add]
        _ = ((w + 1 : ℝ) / n) * S₁ + (1 / (n : ℝ)) * S₀ := by
          rw [hterm, (hsum1.mul_left _).tsum_add (hsum0.mul_left _), tsum_mul_left, tsum_mul_left]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have hlin : ((n : ℝ) - (w + 1 : ℝ)) * S₁ = S₀ := by
      have hmul := congrArg ((n : ℝ) * ·) hstep
      have h1 : (n : ℝ) * (((w + 1 : ℝ) / n) * S₁ + (1 / (n : ℝ)) * S₀) =
          (w + 1 : ℝ) * S₁ + S₀ := by
        field_simp [hn_ne]
      linarith
    have hsub_eq : ((n : ℝ) - (w + 1 : ℝ)) = ((n - 1 - w : ℕ) : ℝ) := by
      have hle : w + 1 ≤ n := hw.le
      have hnat : n - (w + 1) = n - 1 - w := by omega
      rw [← hnat, Nat.cast_sub hle]
      push_cast
      ring
    have hfac_step :
        (n - 1 - w).factorial = (n - 1 - w) * (n - 1 - (w + 1)).factorial := by
      have hsucc : n - 1 - w = (n - 1 - (w + 1)) + 1 := by omega
      rw [hsucc, Nat.factorial_succ, ← hsucc]
    have hpos : ((n - 1 - w : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : n - 1 - w ≠ 0)
    rw [hsub_eq] at hlin
    have hS₀ : S₀ = (((n - 1 - w) * (n - 1 - (w + 1)).factorial : ℕ) : ℝ) /
        ((n - 1).factorial : ℝ) := by
      rw [← hfac_step]
      exact ih hw_lt
    rw [hS₀, Nat.cast_mul, mul_div_assoc] at hlin
    exact mul_left_cancel₀ hpos hlin

private def priorPrefixFinset {n : ℕ} [NeZero n] (t : ℕ) (W : Finset (Fin n)) :
    Finset (Fin (t + 1) → Fin n) :=
  Finset.univ.filter fun u ↦
    u (Fin.last t) = 0 ∧
      (∀ s : Fin t, u s.castSucc ∈ W) ∧
      (∀ i ∈ W, ∃ s : Fin t, u s.castSucc = i)

private lemma card_priorPrefixFinset {n : ℕ} [NeZero n] (t : ℕ) (W : Finset (Fin n)) :
    #(priorPrefixFinset t W) = (#W).factorial * t.stirlingSecond #W := by
  classical
  have hsurj_card :
      #{g : Fin t → W | Function.Surjective g} = (#W).factorial * t.stirlingSecond #W := by
    simpa [Fintype.card_coe, Fintype.card_fin] using
      (Finset.card_filter_surjective (α := Fin t) (β := W))
  rw [← hsurj_card]
  symm
  refine Finset.card_bij
    (fun g _ ↦ Fin.lastCases (0 : Fin n) (fun s : Fin t ↦ (g s).1)) ?_ ?_ ?_
  · intro g hg
    have hgsurj : Function.Surjective g := (Finset.mem_filter.1 hg).2
    simp only [priorPrefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lastCases_last,
      Fin.lastCases_castSucc]
    refine ⟨fun s ↦ (g s).2, fun i hi ↦ ?_⟩
    obtain ⟨s, hs⟩ := hgsurj ⟨i, hi⟩
    exact ⟨s, congrArg Subtype.val hs⟩
  · intro g₁ _ g₂ _ hEq
    funext s
    apply Subtype.ext
    have hs := congrFun hEq s.castSucc
    simpa only [Fin.lastCases_castSucc] using hs
  · intro u hu
    obtain ⟨hu0, hall, hsurj⟩ := (Finset.mem_filter.1 hu).2
    let g : Fin t → W := fun s ↦ ⟨u s.castSucc, hall s⟩
    have hgsurj : Function.Surjective g := by
      rintro ⟨i, hi⟩
      obtain ⟨s, hs⟩ := hsurj i hi
      exact ⟨s, Subtype.ext hs⟩
    refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ g, hgsurj⟩, ?_⟩
    funext k
    refine Fin.lastCases ?_ (fun s ↦ ?_) k
    · simpa only [Fin.lastCases_last] using hu0.symm
    · simp only [Fin.lastCases_castSucc, g]

private lemma card_priorPrefixTailFinset {n : ℕ} [NeZero n] (t d : ℕ) (W : Finset (Fin n))
    (tail : Fin d → Fin n) :
    #(Finset.univ.filter fun u : Fin (t + 1 + d) → Fin n ↦
        (fun k : Fin (t + 1) ↦ u ⟨k.1, by omega⟩) ∈ priorPrefixFinset t W ∧
          ∀ r : Fin d, u ⟨t + 1 + r.1, by omega⟩ = tail r) =
      (#W).factorial * t.stirlingSecond #W := by
  rw [← card_priorPrefixFinset t W]
  symm
  refine Finset.card_bij
    (fun u₀ _ m ↦
      if hm : m.1 < t + 1 then u₀ ⟨m.1, hm⟩ else tail ⟨m.1 - (t + 1), by omega⟩) ?_ ?_ ?_
  · intro u₀ hu₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun r ↦ ?_⟩
    · have heq :
          (fun k : Fin (t + 1) ↦
            if hm : k.1 < t + 1 then u₀ ⟨k.1, hm⟩ else tail ⟨k.1 - (t + 1), by omega⟩) = u₀ := by
        funext k
        simp only [dite_eq_left k.2]
      rwa [heq]
    · have hnot : ¬ t + 1 + r.1 < t + 1 := by omega
      simp only [dite_eq_right hnot]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  · intro u₁ _ u₂ _ hEq
    funext k
    have hk := congrFun hEq ⟨k.1, by omega⟩
    simpa only [dite_eq_left k.2] using hk
  · intro u hu
    obtain ⟨hu₀, htail⟩ := (Finset.mem_filter.1 hu).2
    refine ⟨fun k ↦ u ⟨k.1, by omega⟩, hu₀, ?_⟩
    funext m
    by_cases hm : m.1 < t + 1
    · simp only [dite_eq_left hm]
    · simp only [dite_eq_right hm]
      have hr := htail ⟨m.1 - (t + 1), by omega⟩
      refine hr.symm.trans ?_
      congr 1
      apply Fin.ext
      dsimp only
      omega

private lemma agentSeqMeasure_real_firstMoveTime_zero_and_priorAgents_and_tail_eq
    {n : ℕ} [NeZero n] {W : Finset (Fin n)} (h0W : (0 : Fin n) ∉ W)
    (t d : ℕ) (tail : Fin d → Fin n) :
    (agentSeqMeasure n).real
      {v : ℕ → Fin n | firstMoveTime v 0 = t ∧ priorAgents v = W ∧
        ∀ r : Fin d, v (t + 1 + r.1) = tail r} =
      ((#W).factorial * t.stirlingSecond #W : ℝ) / (n : ℝ) ^ (t + 1 + d) := by
  let S : Finset (Fin (t + 1 + d) → Fin n) :=
    Finset.univ.filter fun u ↦
      (fun k : Fin (t + 1) ↦ u ⟨k.1, by omega⟩) ∈ priorPrefixFinset t W ∧
        ∀ r : Fin d, u ⟨t + 1 + r.1, by omega⟩ = tail r
  rw [← agentSeqMeasure_real_inter_infiniteSchedules]
  have hinter :
      {v : ℕ → Fin n | firstMoveTime v 0 = t ∧ priorAgents v = W ∧
          ∀ r : Fin d, v (t + 1 + r.1) = tail r} ∩ infiniteSchedules n =
        {v : ℕ → Fin n | (fun m : Fin (t + 1 + d) ↦ v m.1) ∈ S} ∩ infiniteSchedules n := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ,
      true_and, priorPrefixFinset]
    refine ⟨fun ⟨⟨ht0, hW, htail⟩, hv⟩ ↦ ?_, fun ⟨⟨⟨hvlast, hall, hsurj⟩, htail⟩, hv⟩ ↦ ?_⟩
    · obtain ⟨_, hvt0, hall, hsurj⟩ := (firstMoveTime_zero_and_priorAgents_eq_iff hv).1 ⟨ht0, hW⟩
      refine ⟨⟨⟨hvt0, fun s ↦ ?_, fun i hi ↦ ?_⟩, htail⟩, hv⟩
      · simpa only [Fin.val_castSucc] using hall s.1 s.2
      · obtain ⟨s, hst, hvs⟩ := hsurj i hi
        exact ⟨⟨s, hst⟩, by simpa only [Fin.val_castSucc] using hvs⟩
    · have hiff : firstMoveTime v 0 = t ∧ priorAgents v = W := by
        rw [firstMoveTime_zero_and_priorAgents_eq_iff hv]
        refine ⟨h0W, hvlast, fun s hst ↦ ?_, fun i hi ↦ ?_⟩
        · simpa only [Fin.val_castSucc] using hall ⟨s, hst⟩
        · obtain ⟨s, hvs⟩ := hsurj i hi
          exact ⟨s.1, s.2, by simpa only [Fin.val_castSucc] using hvs⟩
      exact ⟨⟨hiff.1, hiff.2, htail⟩, hv⟩
  rw [hinter, agentSeqMeasure_real_inter_infiniteSchedules, agentSeqMeasure_real_prefix_mem,
    card_priorPrefixTailFinset]
  push_cast
  rfl

/-- Exact joint probability of `firstMoveTime v 0 = t` and `priorAgents v = W` for any finite set
`W ⊆ Fin n` not containing `0`: equal to `(#W)! * t.stirlingSecond #W / n ^ (t + 1)`. -/
theorem agentSeqMeasure_real_firstMoveTime_zero_and_priorAgents_eq {n : ℕ} [NeZero n]
    {W : Finset (Fin n)} (h0W : (0 : Fin n) ∉ W) (t : ℕ) :
    (agentSeqMeasure n).real {v : ℕ → Fin n | firstMoveTime v 0 = t ∧ priorAgents v = W} =
      ((#W).factorial * t.stirlingSecond #W : ℝ) / (n : ℝ) ^ (t + 1) := by
  have hset :
      {v : ℕ → Fin n | firstMoveTime v 0 = t ∧ priorAgents v = W} =
        {v : ℕ → Fin n | firstMoveTime v 0 = t ∧ priorAgents v = W ∧
          ∀ r : Fin 0, v (t + 1 + r.1) = Fin.elim0 r} := by
    ext v
    simp
  rw [hset, agentSeqMeasure_real_firstMoveTime_zero_and_priorAgents_and_tail_eq h0W t 0 Fin.elim0,
    Nat.add_zero]

private lemma agentSeqMeasure_real_priorAgents_eq_and_tail_eq {n : ℕ} [NeZero n]
    {W : Finset (Fin n)} (h0W : (0 : Fin n) ∉ W) (d : ℕ) (tail : Fin d → Fin n) :
    (agentSeqMeasure n).real
      {v : ℕ → Fin n | priorAgents v = W ∧
        ∀ r : Fin d, v (firstMoveTime v 0 + 1 + r.1) = tail r} =
      1 / ((n : ℝ) ^ (d + 1) * ((n - 1).choose #W : ℝ)) := by
  let E : ℕ → Set (ℕ → Fin n) := fun t ↦
    {v | firstMoveTime v 0 = t ∧ priorAgents v = W ∧ ∀ r : Fin d, v (t + 1 + r.1) = tail r}
  have hunion :
      {v : ℕ → Fin n | priorAgents v = W ∧
          ∀ r : Fin d, v (firstMoveTime v 0 + 1 + r.1) = tail r} =
        ⋃ t : ℕ, E t := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨hW, htail⟩ ↦ ⟨firstMoveTime v 0, rfl, hW, htail⟩,
      fun ⟨t, ht, hW, htail⟩ ↦ ⟨hW, ht.symm ▸ htail⟩⟩
  have hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (E t₁) (E t₂) := by
    intro t₁ t₂ hne
    refine Set.disjoint_left.2 fun v hv₁ hv₂ ↦ hne (hv₁.1.symm.trans hv₂.1)
  have hmeas : ∀ t : ℕ, MeasurableSet (E t) := by
    intro t
    have h1 : MeasurableSet {v : ℕ → Fin n | firstMoveTime v 0 = t} :=
      measurable_firstMoveTime 0 (measurableSet_singleton t)
    have h2 : MeasurableSet {v : ℕ → Fin n | priorAgents v = W} :=
      measurableSet_priorAgents_eq W
    have h3 : MeasurableSet {v : ℕ → Fin n | ∀ r : Fin d, v (t + 1 + r.1) = tail r} := by
      have heq :
          {v : ℕ → Fin n | ∀ r : Fin d, v (t + 1 + r.1) = tail r} =
            ⋂ r : Fin d, {v | v (t + 1 + r.1) = tail r} := by
        ext v; simp
      rw [heq]
      exact MeasurableSet.iInter fun r ↦
        measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    exact h1.inter (h2.inter h3)
  have htsum_real :
      (agentSeqMeasure n).real (⋃ t : ℕ, E t) = ∑' t : ℕ, (agentSeqMeasure n).real (E t) := by
    rw [measureReal_def, measure_iUnion hdisj hmeas,
      ENNReal.tsum_toReal_eq fun t ↦ measure_ne_top _ _]
    rfl
  have hW_sub : W ⊆ Finset.univ.erase 0 := fun i hi ↦
    Finset.mem_erase.2 ⟨fun hi0 ↦ h0W (hi0 ▸ hi), Finset.mem_univ i⟩
  have hW_le : #W ≤ n - 1 := by
    calc
      #W ≤ #(Finset.univ.erase (0 : Fin n)) := Finset.card_le_card hW_sub
      _ = n - 1 := by simp [Finset.card_erase_of_mem]
  have hW_lt : #W < n := hW_le.trans_lt (Nat.sub_lt (NeZero.pos n) Nat.one_pos)
  rw [hunion, htsum_real]
  have hterm :
      (fun t : ℕ ↦ (agentSeqMeasure n).real (E t)) =
        fun t : ℕ ↦
          (((#W).factorial : ℝ) / (n : ℝ) ^ (d + 1)) *
            ((t.stirlingSecond #W : ℝ) / (n : ℝ) ^ t) := by
    ext t
    rw [agentSeqMeasure_real_firstMoveTime_zero_and_priorAgents_and_tail_eq h0W t d tail]
    have hpow : (n : ℝ) ^ (t + 1 + d) = (n : ℝ) ^ (d + 1) * (n : ℝ) ^ t := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  rw [hterm, tsum_mul_left, tsum_stirlingSecond_div_pow hW_lt]
  have hchoose := Nat.choose_mul_factorial_mul_factorial hW_le
  have hfac_eq :
      ((n - 1).factorial : ℝ) =
        ((n - 1).choose #W : ℝ) * ((#W).factorial : ℝ) * ((n - 1 - #W).factorial : ℝ) := by
    exact_mod_cast hchoose.symm
  have hw_fac_ne : ((#W).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hsub_fac_ne : ((n - 1 - #W).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hch_ne : ((n - 1).choose #W : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos hW_le).ne'
  have hn_ne : (n : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne n))
  rw [hfac_eq]
  field_simp [hw_fac_ne, hsub_fac_ne, hch_ne, hn_ne]

/-- Exact probability of `priorAgents v = W` together with `v (firstMoveTime v 0 + 1) = i` for
`(0 : Fin n) ∉ W`: equal to `1 / (n ^ 2 * (n - 1).choose #W)`. -/
theorem agentSeqMeasure_real_priorAgents_eq_and_next_eq {n : ℕ} [NeZero n]
    {W : Finset (Fin n)} (h0W : (0 : Fin n) ∉ W) (i : Fin n) :
    (agentSeqMeasure n).real
      {v : ℕ → Fin n | priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i} =
      1 / ((n : ℝ) ^ 2 * ((n - 1).choose #W : ℝ)) := by
  have hset :
      {v : ℕ → Fin n | priorAgents v = W ∧ v (firstMoveTime v 0 + 1) = i} =
        {v : ℕ → Fin n | priorAgents v = W ∧
          ∀ r : Fin 1, v (firstMoveTime v 0 + 1 + r.1) = (fun _ : Fin 1 ↦ i) r} := by
    ext v
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.val_zero, Nat.add_zero]
  rw [hset, agentSeqMeasure_real_priorAgents_eq_and_tail_eq h0W 1 (fun _ ↦ i)]

/-- Exact probability of `priorAgents v = W` together with the next two moves
`v (firstMoveTime v 0 + 1) = i₁` and `v (firstMoveTime v 0 + 2) = i₂` for `(0 : Fin n) ∉ W`:
equal to `1 / (n ^ 3 * (n - 1).choose #W)`. -/
theorem agentSeqMeasure_real_priorAgents_eq_and_next_two_eq {n : ℕ} [NeZero n]
    {W : Finset (Fin n)} (h0W : (0 : Fin n) ∉ W) (i₁ i₂ : Fin n) :
    (agentSeqMeasure n).real
      {v : ℕ → Fin n | priorAgents v = W ∧
        v (firstMoveTime v 0 + 1) = i₁ ∧ v (firstMoveTime v 0 + 2) = i₂} =
      1 / ((n : ℝ) ^ 3 * ((n - 1).choose #W : ℝ)) := by
  let tail : Fin 2 → Fin n := fun r ↦ if r = 0 then i₁ else i₂
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hset :
      {v : ℕ → Fin n | priorAgents v = W ∧
          v (firstMoveTime v 0 + 1) = i₁ ∧ v (firstMoveTime v 0 + 2) = i₂} =
        {v : ℕ → Fin n | priorAgents v = W ∧
          ∀ r : Fin 2, v (firstMoveTime v 0 + 1 + r.1) = tail r} := by
    ext v
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.val_zero, Fin.val_one, Nat.add_zero,
      Nat.add_assoc, tail, ↓reduceIte, h10]
  rw [hset, agentSeqMeasure_real_priorAgents_eq_and_tail_eq h0W 2 tail]

/-- For any finite set `W ⊆ Fin n` with `(0 : Fin n) ∉ W`, the probability that the set of agents
moving before `0` equals `W` is `1 / (n * (n - 1).choose #W)`. -/
theorem agentSeqMeasure_real_priorAgents_eq {n : ℕ} [NeZero n] {W : Finset (Fin n)}
    (h0W : (0 : Fin n) ∉ W) :
    (agentSeqMeasure n).real {v : ℕ → Fin n | priorAgents v = W} =
      1 / ((n : ℝ) * ((n - 1).choose #W : ℝ)) := by
  have hset :
      {v : ℕ → Fin n | priorAgents v = W} =
        {v : ℕ → Fin n | priorAgents v = W ∧
          ∀ r : Fin 0, v (firstMoveTime v 0 + 1 + r.1) = Fin.elim0 r} := by
    ext v
    simp
  rw [hset, agentSeqMeasure_real_priorAgents_eq_and_tail_eq h0W 0 Fin.elim0, pow_one]

/-- The cardinality `#(priorAgents v)` of agents moving strictly before initial infected agent `0`
is uniformly distributed on `{0, 1, …, n - 1}`, taking each value `l < n` with probability
`1 / n` under `agentSeqMeasure n`. -/
theorem agentSeqMeasure_real_card_priorAgents_eq {n : ℕ} [NeZero n] {l : ℕ} (hl : l < n) :
    (agentSeqMeasure n).real {v : ℕ → Fin n | #(priorAgents v) = l} = 1 / (n : ℝ) := by
  let P : Finset (Finset (Fin n)) := (Finset.univ.erase (0 : Fin n)).powersetCard l
  have hunion :
      {v : ℕ → Fin n | #(priorAgents v) = l} =
        ⋃ W ∈ P, {v : ℕ → Fin n | priorAgents v = W} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P, Finset.mem_powersetCard]
    refine ⟨fun hcard ↦ ⟨priorAgents v, ⟨?_, hcard⟩, rfl⟩, fun ⟨W, ⟨_, hWcard⟩, hvW⟩ ↦ hvW ▸ hWcard⟩
    intro i hi
    exact Finset.mem_erase.2 ⟨fun hi0 ↦ zero_notMem_priorAgents v (hi0 ▸ hi), Finset.mem_univ i⟩
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin n)))
      (fun W ↦ {v : ℕ → Fin n | priorAgents v = W}) := by
    intro W₁ _ W₂ _ hne
    exact Set.disjoint_left.2 fun v hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)
  rw [hunion, measureReal_biUnion_finset hdisj fun W _ ↦ measurableSet_priorAgents_eq W]
  have hterm :
      ∀ W ∈ P, (agentSeqMeasure n).real {v : ℕ → Fin n | priorAgents v = W} =
        1 / ((n : ℝ) * ((n - 1).choose l : ℝ)) := by
    intro W hW
    obtain ⟨hsub, hWcard⟩ := Finset.mem_powersetCard.1 hW
    have h0W : (0 : Fin n) ∉ W := fun h0 ↦ (Finset.mem_erase.1 (hsub h0)).1 rfl
    rw [agentSeqMeasure_real_priorAgents_eq h0W, hWcard]
  have hcardP : #P = (n - 1).choose l := by
    simp [P, Finset.card_powersetCard, Finset.card_erase_of_mem]
  have hle : l ≤ n - 1 := Nat.le_sub_one_of_lt hl
  have hch_ne : ((n - 1).choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hle).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardP, nsmul_eq_mul]
  field_simp [hch_ne, hn_ne]

/-- The cardinality `#(priorAgents v.1)` is uniformly distributed on `{0, 1, …, n - 1}` under the
restricted probability measure `infiniteSchedulesMeasure n`. -/
theorem infiniteSchedulesMeasure_real_card_priorAgents_eq {n : ℕ} [NeZero n] {l : ℕ} (hl : l < n) :
    (infiniteSchedulesMeasure n).real {v : infiniteSchedules n | #(priorAgents v.1) = l} =
      1 / (n : ℝ) := by
  have hmeas : MeasurableSet {v : ℕ → Fin n | #(priorAgents v) = l} := by
    have hunion : {v : ℕ → Fin n | #(priorAgents v) = l} =
        ⋃ W ∈ (Finset.univ.erase (0 : Fin n)).powersetCard l,
          {v : ℕ → Fin n | priorAgents v = W} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard]
      refine ⟨fun hc ↦ ⟨priorAgents v, ⟨fun i hi ↦ Finset.mem_erase.2
        ⟨fun hi0 ↦ zero_notMem_priorAgents v (hi0 ▸ hi), Finset.mem_univ i⟩, hc⟩, rfl⟩,
        fun ⟨W, ⟨_, hc⟩, hW⟩ ↦ hW ▸ hc⟩
    rw [hunion]
    exact MeasurableSet.biUnion
      (Finset.countable_toSet ((Finset.univ.erase (0 : Fin n)).powersetCard l))
      fun W _ ↦ measurableSet_priorAgents_eq W
  rw [show {v : infiniteSchedules n | #(priorAgents v.1) = l} =
      Subtype.val ⁻¹' {v : ℕ → Fin n | #(priorAgents v) = l} from rfl,
    infiniteSchedulesMeasure_real_preimage hmeas, agentSeqMeasure_real_card_priorAgents_eq hl]

/-- The Stirling-series expression $\eta(\tilde{\alpha}, \bar{\alpha}, n) =
\frac{(n - 1)!}{n^3} \sum_{w = \bar{\alpha} - 1}^{\tilde{\alpha} - 1} \frac{1}{(n - w - 2)!}
\sum_{k = 0}^\infty \frac{\genfrac{\{}{\}}{0pt}{}{k + w}{w}}{n^{k + w}}$ for single-agent escape
probability. -/
noncomputable def stirlingEta (talpha balpha n : ℕ) : ℝ :=
  ((n - 1).factorial : ℝ) / (n : ℝ) ^ 3 *
    ∑ w ∈ Finset.Icc (balpha - 1) (talpha - 1),
      (1 / ((n - w - 2).factorial : ℝ)) *
        ∑' k : ℕ, ((k + w).stirlingSecond w : ℝ) / (n : ℝ) ^ (k + w)

theorem stirlingEta_def (talpha balpha n : ℕ) :
    stirlingEta talpha balpha n =
      ((n - 1).factorial : ℝ) / (n : ℝ) ^ 3 *
        ∑ w ∈ Finset.Icc (balpha - 1) (talpha - 1),
          (1 / ((n - w - 2).factorial : ℝ)) *
            ∑' k : ℕ, ((k + w).stirlingSecond w : ℝ) / (n : ℝ) ^ (k + w) :=
  rfl

/-- Boundary-corrected single-agent escape probability, adding `(n - 1) / n ^ 3` to
`stirlingEta talpha balpha n` when `balpha ≤ talpha` and `talpha = n - 1` (accounting for the
`w = n - 2` schedule branch where the sole remaining uninfected agent reaches infection exposure
`1` immediately after the first move of agent `0`). -/
noncomputable def repairedEta (talpha balpha n : ℕ) : ℝ :=
  stirlingEta talpha balpha n +
    if balpha ≤ talpha ∧ talpha = n - 1 then ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 3 else 0

theorem repairedEta_def (talpha balpha n : ℕ) :
    repairedEta talpha balpha n =
      stirlingEta talpha balpha n +
        if balpha ≤ talpha ∧ talpha = n - 1 then ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 3 else 0 :=
  rfl

/-- Whenever `talpha < n - 1`, the boundary correction vanishes and `repairedEta` agrees with
`stirlingEta`. -/
theorem repairedEta_eq_stirlingEta_of_lt {talpha balpha n : ℕ} (h : talpha < n - 1) :
    repairedEta talpha balpha n = stirlingEta talpha balpha n := by
  rw [repairedEta_def, ite_eq_right (fun h' ↦ h.ne h'.2), add_zero]

/-- Closed-form finite-sum evaluation of `stirlingEta`: for `1 ≤ balpha`, `1 ≤ talpha`, and
`talpha ≤ n - 1` (`[NeZero n]`), `stirlingEta talpha balpha n =
∑ w ∈ Finset.Icc (balpha - 1) (talpha - 1), (n - 1 - w) / n ^ 3`. -/
theorem stirlingEta_eq_sum {talpha balpha n : ℕ} [NeZero n]
    (hb : 1 ≤ balpha) (ht : 1 ≤ talpha) (htn : talpha ≤ n - 1) :
    stirlingEta talpha balpha n =
      ∑ w ∈ Finset.Icc (balpha - 1) (talpha - 1), ((n - 1 - w : ℕ) : ℝ) / (n : ℝ) ^ 3 := by
  rcases le_or_gt balpha talpha with hbt | htb
  · have ht' : 1 ≤ talpha := hb.trans hbt
    rw [stirlingEta_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw_hi : w ≤ talpha - 1 := (Finset.mem_Icc.1 hw).2
    have hw_lt : w < n := by omega
    have hsum := (summable_stirlingSecond_div_pow (n := n) hw_lt).sum_add_tsum_nat_add w
    have hinit : ∑ s ∈ Finset.range w, (s.stirlingSecond w : ℝ) / (n : ℝ) ^ s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.1 hs), Nat.cast_zero, zero_div]
    rw [hinit, zero_add, tsum_stirlingSecond_div_pow hw_lt] at hsum
    rw [hsum]
    have hfac :
        (n - 1 - w).factorial = (n - 1 - w) * (n - w - 2).factorial := by
      have hsucc : n - 1 - w = (n - w - 2) + 1 := by omega
      rw [hsucc, Nat.factorial_succ, ← hsucc]
    have hn1_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hnw_ne : ((n - w - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hn3_ne : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne n))
    rw [hfac, Nat.cast_mul]
    field_simp [hn1_ne, hnw_ne, hn3_ne]
  · have hemp : Finset.Icc (balpha - 1) (talpha - 1) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    simp only [stirlingEta_def, hemp, Finset.sum_empty, mul_zero]

/-- Concrete evaluation `stirlingEta 4 2 5 = 6 / 125` at `(talpha, balpha, n) = (4, 2, 5)`. -/
theorem stirlingEta_five_four_two : stirlingEta 4 2 5 = 6 / 125 := by
  rw [stirlingEta_eq_sum (by decide) (by decide) (by decide)]
  have hIcc : Finset.Icc (2 - 1) (4 - 1) = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc]
  norm_num

/-- Concrete evaluation `repairedEta 4 2 5 = 2 / 25` at `(talpha, balpha, n) = (4, 2, 5)`. -/
theorem repairedEta_five_four_two : repairedEta 4 2 5 = 2 / 25 := by
  rw [repairedEta_def, stirlingEta_five_four_two]
  norm_num

end StirlingAndPriorAgents

end Papers.arxiv_2303_09771
