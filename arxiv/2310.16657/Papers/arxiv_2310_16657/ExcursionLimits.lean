module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16657.BridgeAsymptotics
public import Papers.arxiv_2310_16657.TwoBarrierReflection

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Asymptotics of Excursion and Running-Maximum Events

This module establishes the exact return and positivity identities `(3.2)`–`(3.3)` and the
asymptotic limits of the excursion and barrier events `C₂(t)`, `D₁(t)`, and `D₂(r, t)` in
Section 3.1 (Lemma 3.2) of Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan, *The asymptotic
behavior of rarely visited edges of the simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.prob_eq_zero_even`: `ℙ(S_{2m} = 0) = (2m choose m) * (1 / 2) ^ (2m)`.
- `Papers.arxiv_2310_16657.prob_nonneg_even`: `ℙ(S_1 ≥ 0, …, S_{2m} ≥ 0) = ℙ(S_{2m} = 0)`.
- `Papers.arxiv_2310_16657.prob_strict_pos_even`: for `m ≥ 1`,
  `ℙ(S_1 > 0, …, S_{2m} > 0) = (1 / 2) * ℙ(S_{2m} = 0)`.
- `Papers.arxiv_2310_16657.prob_eventC1_succ`: `ℙ(C₁(t + 1)) = (1 / 2) * ℙ(C₂(t))` for `t ≥ 1`.
- `Papers.arxiv_2310_16657.tendsto_mul_prob_eventC2`: `t * ℙ(C₂(t)) → 1 / 2` as `t → ∞`.
- `Papers.arxiv_2310_16657.tendsto_sqrt_mul_prob_eventD1`: `√t * ℙ(D₁(t)) → √(2 / π)` as
  `t → ∞`.
- `Papers.arxiv_2310_16657.prob_eventD2_eq`: `ℙ(D₂(r, t)) = ℙ(D₂(0, t - r))` for `r ≤ t`.
- `Papers.arxiv_2310_16657.tendsto_sqrt_mul_prob_eventD2_zero`,
  `Papers.arxiv_2310_16657.tendsto_sqrt_sub_mul_prob_eventD2`:
  `√(t - r) * ℙ(D₂(r, t)) → 1 / √(2 * π)`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, equations `(3.2)`–`(3.3)` (lines 393–404):
  `prob_eq_zero_even`, `prob_strict_pos_even`, `prob_nonneg_even`.
- Section 3.1, Lemma 3.2 (lines 440–482):
  `prob_eventC1_succ`, `tendsto_mul_prob_eventC2`, `tendsto_sqrt_mul_prob_eventD1`,
  `prob_eventD2_eq`, `tendsto_sqrt_mul_prob_eventD2_zero`, `tendsto_sqrt_sub_mul_prob_eventD2`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Finite binary-word helpers for prefix events -/

section PrefixWordHelpers

private def wordWalk (m : ℕ) : ℕ → (Fin m → Bool) → ℤ :=
  fun k ε ↦ binaryWalkPos 0 ε k

@[simp]
private lemma wordWalk_zero (m : ℕ) (ε : Fin m → Bool) : wordWalk m 0 ε = 0 :=
  binaryWalkPos_zero 0 ε

private lemma wordWalk_succ_of_lt {m k : ℕ} (hk : k < m) (ε : Fin m → Bool) :
    wordWalk m (k + 1) ε = wordWalk m k ε + binaryStep (ε ⟨k, hk⟩) :=
  binaryWalkPos_succ_of_lt 0 ε hk

private lemma fairProb_weight_eq {m : ℕ} (ε : Fin m → Bool) :
    (fairProb : ℝ) ^ #{j : Fin m | ε j = true} *
      (1 - (fairProb : ℝ)) ^ (m - #{j : Fin m | ε j = true}) = (1 / 2 : ℝ) ^ m := by
  have hle : #{j : Fin m | ε j = true} ≤ m := by
    simpa using card_filter_le (univ : Finset (Fin m)) (fun j : Fin m ↦ ε j = true)
  rw [coe_fairProb, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]

private lemma prob_prefix_eq_card {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    (m : ℕ) (Q : (Fin (m + 1) → ℤ) → Prop) [DecidablePred Q] :
    P.real {ω | Q (fun i : Fin (m + 1) ↦ S i.1 ω)} =
      (1 / 2 : ℝ) ^ m * (#{ε : Fin m → Bool | Q (fun i : Fin (m + 1) ↦ wordWalk m i.1 ε)} : ℝ) := by
  let A : Set (ℕ → ℤ) := {w | Q (fun i : Fin (m + 1) ↦ w i.1)}
  have hA : MeasurableSet A :=
    (measurable_pi_iff.mpr fun i : Fin (m + 1) ↦ measurable_pi_apply i.1)
      MeasurableSet.of_discrete
  have hpre : {ω : Ω | Q (fun i : Fin (m + 1) ↦ S i.1 ω)} = (fun ω k ↦ S k ω) ⁻¹' A := rfl
  rw [hpre, measureReal_preimage_path_eq_markovChainLaw (P := P) (S := S) (x := 0) hA,
    measureReal_def]
  have hsum : markovChainLaw (Measure.dirac 0) (integerWalk fairProb) A =
      #{ε : Fin m → Bool | Q (fun i : Fin (m + 1) ↦ wordWalk m i.1 ε)} •
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    rw [markovChainLaw_integerWalk_prefix_event fairProb 0 m Q, ← sum_const]
    exact sum_congr rfl fun ε _ ↦ by rw [fairProb_weight_eq ε]
  rw [hsum, ENNReal.toReal_nsmul, ENNReal.toReal_ofReal (by positivity), nsmul_eq_mul, mul_comm]

private lemma wordWalk_rev {m k : ℕ} (hk : k ≤ m) (ε : Fin m → Bool) :
    wordWalk m k (fun i ↦ ε i.rev) = wordWalk m m ε - wordWalk m (m - k) ε := by
  simp only [wordWalk, binaryWalkPos_def, zero_add]
  have hpart : ∑ j : Fin m with j.1 < m, binaryStep (ε j) =
      (∑ j : Fin m with j.1 < m - k, binaryStep (ε j)) +
        ∑ j : Fin m with m - k ≤ j.1, binaryStep (ε j) := by
    have huniv : ({j : Fin m | j.1 < m} : Finset (Fin m)) = univ := by ext j; simp
    rw [huniv, ← sum_filter_add_sum_filter_not univ (fun j : Fin m ↦ j.1 < m - k)]
    congr 2; ext j; simp
  rw [hpart, add_sub_cancel_left]
  refine sum_bij (fun i _ ↦ i.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_ (fun _ _ ↦ rfl)
  · intro i hi
    have hik : i.1 < k := (mem_filter.mp hi).2
    simp only [mem_filter, mem_univ, true_and, Fin.val_rev]; omega
  · intro j hj
    have hjnk : m - k ≤ j.1 := (mem_filter.mp hj).2
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [mem_filter, mem_univ, true_and, Fin.val_rev]; omega

private lemma wordWalk_rev_end {m : ℕ} (ε : Fin m → Bool) :
    wordWalk m m (fun i ↦ ε i.rev) = wordWalk m m ε := by
  rw [wordWalk_rev le_rfl, Nat.sub_self, wordWalk_zero, sub_zero]

private lemma wordWalk_cons_true {m k : ℕ} (η : Fin m → Bool) :
    wordWalk (m + 1) (k + 1) (Fin.cons true η) = wordWalk m k η + 1 := by
  simp only [wordWalk, binaryWalkPos_def, zero_add]
  have hfilt : ({j : Fin (m + 1) | j.1 < k + 1} : Finset (Fin (m + 1))) =
      insert 0 (({i : Fin m | i.1 < k} : Finset (Fin m)).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
    ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j
  have h0 : (0 : Fin (m + 1)) ∉
      (({i : Fin m | i.1 < k} : Finset (Fin m)).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
    simp [Fin.succ_ne_zero]
  rw [hfilt, sum_insert h0, sum_map]
  simp only [Function.Embedding.coeFn_mk, Fin.cons_zero, binaryStep_true, Fin.cons_succ]
  ring

private def snocWord {m : ℕ} (η : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  fun i ↦ if h : i.1 < m then η ⟨i.1, h⟩ else b

private def initWord {m : ℕ} (ξ : Fin (m + 1) → Bool) : Fin m → Bool :=
  fun i ↦ ξ i.castSucc

@[simp]
private lemma snocWord_castSucc {m : ℕ} (η : Fin m → Bool) (b : Bool) (i : Fin m) :
    snocWord η b i.castSucc = η i := by
  dsimp [snocWord]
  exact ite_eq_left_iff.mpr fun h ↦ absurd i.2 h

@[simp]
private lemma snocWord_last {m : ℕ} (η : Fin m → Bool) (b : Bool) :
    snocWord η b ⟨m, Nat.lt_succ_self m⟩ = b :=
  dite_eq_right (Nat.lt_irrefl m)

@[simp]
private lemma initWord_snocWord {m : ℕ} (η : Fin m → Bool) (b : Bool) :
    initWord (snocWord η b) = η := by
  ext i; exact snocWord_castSucc η b i

private lemma snocWord_initWord {m : ℕ} (ξ : Fin (m + 1) → Bool) :
    snocWord (initWord ξ) (ξ ⟨m, Nat.lt_succ_self m⟩) = ξ := by
  ext i
  dsimp [snocWord, initWord]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp only; omega

private lemma wordWalk_snoc {m k : ℕ} (hk : k ≤ m) (η : Fin m → Bool) (b : Bool) :
    wordWalk (m + 1) k (snocWord η b) = wordWalk m k η := by
  simp only [wordWalk, binaryWalkPos_def, zero_add]
  refine (sum_bij (fun (i : Fin m) _ ↦ (i.castSucc : Fin (m + 1)))
    ?_ (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_ ?_).symm
  · intro i hi
    have hik : i.1 < k := (mem_filter.mp hi).2
    simp only [mem_filter, mem_univ, true_and, Fin.val_castSucc]; omega
  · intro j hj
    have hjk : j.1 < k := (mem_filter.mp hj).2
    refine ⟨⟨j.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, hjk⟩, Fin.ext rfl⟩
  · intro i _; simp

private lemma wordWalk_snoc_last {m : ℕ} (η : Fin m → Bool) (b : Bool) :
    wordWalk (m + 1) (m + 1) (snocWord η b) = wordWalk m m η + binaryStep b := by
  rw [wordWalk_succ_of_lt (Nat.lt_succ_self m), wordWalk_snoc le_rfl]
  simp

private lemma wordWalk_even_even (m : ℕ) (η : Fin (2 * m) → Bool) :
    Even (wordWalk (2 * m) (2 * m) η) := by
  rw [wordWalk, binaryWalkPos_end]
  refine ⟨(#{j : Fin (2 * m) | η j = true} : ℤ) - (m : ℤ), ?_⟩
  push_cast
  ring

private lemma wordWalk_odd_odd (m : ℕ) (η : Fin (2 * m + 1) → Bool) :
    Odd (wordWalk (2 * m + 1) (2 * m + 1) η) := by
  rw [wordWalk, binaryWalkPos_end]
  refine ⟨(#{j : Fin (2 * m + 1) | η j = true} : ℤ) - (m : ℤ) - 1, ?_⟩
  push_cast
  ring

private lemma card_wordWalk_end_zero (m : ℕ) :
    #{ε : Fin (2 * m) → Bool | wordWalk (2 * m) (2 * m) ε = 0} = (2 * m).choose m := by
  classical
  have hset : ({ε : Fin (2 * m) → Bool | wordWalk (2 * m) (2 * m) ε = 0} :
      Finset (Fin (2 * m) → Bool)) =
      univ.filter fun ε : Fin (2 * m) → Bool ↦ #{j : Fin (2 * m) | ε j = true} = m := by
    ext ε
    simp only [mem_filter, mem_univ, true_and, wordWalk, binaryWalkPos_end]
    omega
  rw [hset]
  have heq : #{ε : Fin (2 * m) → Bool | #{j : Fin (2 * m) | ε j = true} = m} =
      #(powersetCard m (univ : Finset (Fin (2 * m)))) := by
    refine card_bij (fun ε _ ↦ univ.filter fun j : Fin (2 * m) ↦ ε j = true) ?_ ?_ ?_
    · intro ε hε; exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hε).2⟩
    · intro ε₁ _ ε₂ _ h
      ext j
      have hj := Finset.ext_iff.mp h j
      simp only [mem_filter, mem_univ, true_and] at hj
      cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp_all
    · intro s hs
      refine ⟨fun j ↦ decide (j ∈ s), ?_, ?_⟩
      · simp [(mem_powersetCard.mp hs).2]
      · ext j; simp
  rw [heq, card_powersetCard, card_fin]

/-- Exact return-to-origin probability at an even time `2 * m` for a simple symmetric random walk
started at `0`. -/
theorem prob_eq_zero_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] (m : ℕ) :
    P.real {ω | S (2 * m) ω = 0} = ((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
  have h := prob_prefix_eq_card (P := P) (S := S) (2 * m)
    (fun w : Fin (2 * m + 1) → ℤ ↦ w (Fin.last (2 * m)) = 0)
  simp only [Fin.val_last] at h
  rw [h, card_wordWalk_end_zero m, mul_comm]

private lemma card_nonneg_words_even (m : ℕ) :
    #{η : Fin (2 * m) → Bool | ∀ j ≤ 2 * m, 0 ≤ wordWalk (2 * m) j η} = (2 * m).choose m := by
  classical
  have hbij : #{η : Fin (2 * m) → Bool | ∀ j ≤ 2 * m, 0 ≤ wordWalk (2 * m) j η} =
      #{ε : Fin (2 * m) → Bool |
        ∀ l ≤ 2 * m, wordWalk (2 * m) l ε ≤ wordWalk (2 * m) (2 * m) ε} := by
    refine card_bij (fun η _ i ↦ η i.rev) ?_ ?_ ?_
    · intro η hη
      rw [mem_filter] at hη ⊢
      refine ⟨mem_univ _, fun l hl ↦ ?_⟩
      rw [wordWalk_rev_end, wordWalk_rev hl]
      have hnn := hη.2 (2 * m - l) (by omega)
      omega
    · intro η₁ _ η₂ _ h
      ext i
      simpa using congrFun h i.rev
    · intro ε hε
      rw [mem_filter] at hε
      refine ⟨fun i ↦ ε i.rev, mem_filter.mpr ⟨mem_univ _, fun j hj ↦ ?_⟩, by ext i; simp⟩
      rw [wordWalk_rev hj]
      have hle := hε.2 (2 * m - j) (by omega)
      omega
  have hprob := prob_prefix_eq_card (P := markovChainLaw (Measure.dirac 0) (integerWalk fairProb))
    (S := coordWalk) (2 * m)
    (fun w : Fin (2 * m + 1) → ℤ ↦ ∀ i : Fin (2 * m + 1), w i ≤ w (Fin.last (2 * m)))
  simp only [coordWalk_apply] at hprob
  have hev : {w : ℕ → ℤ | ∀ i : Fin (2 * m + 1), w i.1 ≤ w (Fin.last (2 * m)).1} =
      eventD1 coordWalk (2 * m) := by
    ext w
    simp only [Set.mem_ofPred_eq, Fin.val_last, mem_eventD1]
    exact ⟨fun h l hl ↦ h ⟨l, Nat.lt_succ_of_le hl⟩, fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩
  rw [hev] at hprob
  have hrefl : (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
      (eventD1 coordWalk (2 * m)) =
      ((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
    have hneg : (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
        (eventD1 coordWalk (2 * m)) =
        1 - (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
          {w : ℕ → ℤ | ∃ k ≤ 2 * m, (1 : ℤ) ≤ w k - w (2 * m)} := by
      have hmeas : MeasurableSet (eventD1 coordWalk (2 * m)) :=
        measurableSet_eventD1 measurable_coordWalk (2 * m)
      have hcompl : (eventD1 coordWalk (2 * m))ᶜ =
          {w : ℕ → ℤ | ∃ k ≤ 2 * m, (1 : ℤ) ≤ w k - w (2 * m)} := by
        ext w
        simp only [Set.mem_compl_iff, mem_eventD1, coordWalk_apply, Set.mem_ofPred_eq]
        refine ⟨fun hnot ↦ ?_, fun ⟨k, hk, hle⟩ hall ↦ ?_⟩
        · by_contra hex
          refine hnot fun l hl ↦ ?_
          by_contra hlt
          exact hex ⟨l, hl, by omega⟩
        · have := hall k hk; omega
      have hadd := probReal_add_probReal_compl
        (μ := markovChainLaw (Measure.dirac 0) (integerWalk fairProb)) hmeas
      rw [hcompl] at hadd; linarith
    have hex_eq : (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
        {w : ℕ → ℤ | ∃ k ≤ 2 * m, (1 : ℤ) ≤ w k - w (2 * m)} =
        (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
          {w : ℕ → ℤ | ∃ k ≤ 2 * m, (1 : ℤ) ≤ w k} := by
      have hlhs := prob_prefix_eq_card
        (P := markovChainLaw (Measure.dirac 0) (integerWalk fairProb))
        (S := coordWalk) (2 * m)
        (fun w : Fin (2 * m + 1) → ℤ ↦
          ∃ i : Fin (2 * m + 1), (1 : ℤ) ≤ w i - w (Fin.last (2 * m)))
      have hrhs := prob_prefix_eq_card
        (P := markovChainLaw (Measure.dirac 0) (integerWalk fairProb))
        (S := coordWalk) (2 * m)
        (fun w : Fin (2 * m + 1) → ℤ ↦ ∃ i : Fin (2 * m + 1), (1 : ℤ) ≤ w i)
      simp only [coordWalk_apply, Fin.val_last] at hlhs hrhs
      have hs1 : {x : ℕ → ℤ | ∃ i : Fin (2 * m + 1), (1 : ℤ) ≤ x i.1 - x (2 * m)} =
          {x : ℕ → ℤ | ∃ k ≤ 2 * m, (1 : ℤ) ≤ x k - x (2 * m)} := by
        ext x
        change (∃ i : Fin (2 * m + 1), (1 : ℤ) ≤ x i.1 - x (2 * m)) ↔
          (∃ k ≤ 2 * m, (1 : ℤ) ≤ x k - x (2 * m))
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, Nat.lt_succ_iff.mp i.2, hi⟩,
          fun ⟨k, hk, hle⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hle⟩⟩
      have hs2 : {x : ℕ → ℤ | ∃ i : Fin (2 * m + 1), (1 : ℤ) ≤ x i.1} =
          {x : ℕ → ℤ | ∃ k ≤ 2 * m, (1 : ℤ) ≤ x k} := by
        ext x
        change (∃ i : Fin (2 * m + 1), (1 : ℤ) ≤ x i.1) ↔ (∃ k ≤ 2 * m, (1 : ℤ) ≤ x k)
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, Nat.lt_succ_iff.mp i.2, hi⟩,
          fun ⟨k, hk, hle⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hle⟩⟩
      have hnot_rev : ∀ (k : ℕ) (hk : k ≤ 2 * m) (ε : Fin (2 * m) → Bool),
          wordWalk (2 * m) k (fun i ↦ !ε i.rev) =
            wordWalk (2 * m) (2 * m - k) ε - wordWalk (2 * m) (2 * m) ε := by
        intro k hk ε
        have hn : wordWalk (2 * m) k (fun i ↦ !ε i.rev) =
            -wordWalk (2 * m) k (fun i ↦ ε i.rev) := by
          simp only [wordWalk, binaryWalkPos_def, zero_add, binaryStep_not, sum_neg_distrib]
        rw [hn, wordWalk_rev hk]
        ring
      rw [hs1] at hlhs
      rw [hs2] at hrhs
      rw [hlhs, hrhs]
      congr 2; exact Nat.cast_inj.mpr <|
        card_bij (fun ε _ i ↦ !ε i.rev)
          (fun ε hε ↦ by
            rcases mem_filter.mp hε with ⟨_, i, hi⟩
            refine mem_filter.mpr ⟨mem_univ _, ⟨⟨2 * m - i.1, by omega⟩, ?_⟩⟩
            dsimp only at hi ⊢
            rw [hnot_rev (2 * m - i.1) (by omega) ε,
              Nat.sub_sub_self (Nat.lt_succ_iff.mp i.2)]
            omega)
          (fun _ _ _ _ h ↦ by
            ext i
            have hi := congrFun h i.rev
            simp only [Fin.rev_rev, Bool.not_inj_iff] at hi
            exact hi)
          (fun η hη ↦ by
            rcases mem_filter.mp hη with ⟨_, j, hj⟩
            refine ⟨fun i ↦ !η i.rev, mem_filter.mpr ⟨mem_univ _, ⟨⟨2 * m - j.1, by omega⟩, ?_⟩⟩,
              by ext i; simp⟩
            dsimp only at hj ⊢
            have h1 := hnot_rev (2 * m - j.1) (by omega) η
            rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp j.2)] at h1
            have h2 := hnot_rev (2 * m) le_rfl η
            rw [Nat.sub_self, wordWalk_zero, zero_sub] at h2
            rw [h1, h2]
            omega)
    rw [hneg, hex_eq, integerWalk_markovChainLaw_real_exists_ge coe_fairProb (x := 0) (a := 1)
      zero_le_one (2 * m)]
    have hodd : (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
        {w : ℕ → ℤ | w (2 * m) = -1} = 0 := by
      have h := prob_prefix_eq_card
        (P := markovChainLaw (Measure.dirac 0) (integerWalk fairProb))
        (S := coordWalk) (2 * m)
        (fun w : Fin (2 * m + 1) → ℤ ↦ w (Fin.last (2 * m)) = -1)
      simp only [coordWalk_apply, Fin.val_last] at h
      have hempty : #{ε : Fin (2 * m) → Bool | wordWalk (2 * m) (2 * m) ε = -1} = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro ε hε
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
        rcases wordWalk_even_even m ε with ⟨k, hk⟩
        omega
      rw [h, hempty]; simp
    have hsym : (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
        {w : ℕ → ℤ | (1 : ℤ) < w (2 * m)} =
        (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
          {w : ℕ → ℤ | w (2 * m) < 0} := by
      let _ : IsSimpleSymmRandomWalk (markovChainLaw (Measure.dirac 0) (integerWalk fairProb))
          (fun k w ↦ -coordWalk k w) := IsSimpleSymmRandomWalk.neg
      have h1 : {w : ℕ → ℤ | (1 : ℤ) < w (2 * m)} =
          (fun w k ↦ -coordWalk k w) ⁻¹' {w : ℕ → ℤ | w (2 * m) < -1} := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, coordWalk_apply]; omega
      have hpre_id : ((fun ω' n ↦ coordWalk n ω') ⁻¹' {w : ℕ → ℤ | w (2 * m) < -1}) =
          {w : ℕ → ℤ | w (2 * m) < -1} := by
        ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, coordWalk_apply]
      have hsplit : {w : ℕ → ℤ | w (2 * m) < 0} =
          {w : ℕ → ℤ | w (2 * m) < -1} ∪ {w : ℕ → ℤ | w (2 * m) = -1} := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
      have hdisj : Disjoint {w : ℕ → ℤ | w (2 * m) < -1} {w : ℕ → ℤ | w (2 * m) = -1} :=
        Set.disjoint_left.mpr fun w h1' h2' ↦ by
          change w (2 * m) < -1 at h1'; change w (2 * m) = -1 at h2'; omega
      have hm1 : MeasurableSet {w : ℕ → ℤ | w (2 * m) < -1} :=
        measurableSet_lt (measurable_pi_apply (2 * m)) measurable_const
      have hm2 : MeasurableSet {w : ℕ → ℤ | w (2 * m) = -1} :=
        measurableSet_eq_fun (measurable_pi_apply (2 * m)) measurable_const
      have hmeas_eq : (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
          {w : ℕ → ℤ | w (2 * m) < -1} =
          (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
            {w : ℕ → ℤ | w (2 * m) < 0} := by
        rw [hsplit, measureReal_union hdisj hm2, hodd, add_zero]
      rw [h1, measureReal_preimage_path_eq
        (P := markovChainLaw (Measure.dirac 0) (integerWalk fairProb))
        (P' := markovChainLaw (Measure.dirac 0) (integerWalk fairProb))
        (S := fun k w ↦ -coordWalk k w) (S' := coordWalk) (x := 0) hm1, hpre_id, hmeas_eq]
    have hpart : (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
        {w : ℕ → ℤ | w (2 * m) = 0} +
        ((markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
          {w : ℕ → ℤ | (1 : ℤ) ≤ w (2 * m)} +
        (markovChainLaw (Measure.dirac 0) (integerWalk fairProb)).real
          {w : ℕ → ℤ | w (2 * m) < 0}) = 1 := by
      have huniv : ({w : ℕ → ℤ | w (2 * m) = 0} ∪
          ({w : ℕ → ℤ | (1 : ℤ) ≤ w (2 * m)} ∪ {w : ℕ → ℤ | w (2 * m) < 0})) = Set.univ := by
        ext w; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
      have hdisj12 : Disjoint {w : ℕ → ℤ | (1 : ℤ) ≤ w (2 * m)}
          {w : ℕ → ℤ | w (2 * m) < 0} :=
        Set.disjoint_left.mpr fun w h1' h2' ↦ by
          change (1 : ℤ) ≤ w (2 * m) at h1'; change w (2 * m) < 0 at h2'; omega
      have hdisj0 : Disjoint {w : ℕ → ℤ | w (2 * m) = 0}
          ({w : ℕ → ℤ | (1 : ℤ) ≤ w (2 * m)} ∪ {w : ℕ → ℤ | w (2 * m) < 0}) :=
        Set.disjoint_left.mpr fun w h0' h12' ↦ by
          change w (2 * m) = 0 at h0'
          rcases h12' with h1' | h2'
          · change (1 : ℤ) ≤ w (2 * m) at h1'; omega
          · change w (2 * m) < 0 at h2'; omega
      have hm_lt : MeasurableSet {w : ℕ → ℤ | w (2 * m) < 0} :=
        measurableSet_lt (measurable_pi_apply (2 * m)) measurable_const
      have hm_ge : MeasurableSet {w : ℕ → ℤ | (1 : ℤ) ≤ w (2 * m)} :=
        measurableSet_le measurable_const (measurable_pi_apply (2 * m))
      have h12_eq := measureReal_union
        (μ := markovChainLaw (Measure.dirac 0) (integerWalk fairProb)) hdisj12 hm_lt
      have h012_eq := measureReal_union
        (μ := markovChainLaw (Measure.dirac 0) (integerWalk fairProb)) hdisj0 (hm_ge.union hm_lt)
      rw [huniv, probReal_univ] at h012_eq
      linarith
    have hzero := prob_eq_zero_even
      (P := markovChainLaw (Measure.dirac 0) (integerWalk fairProb)) (S := coordWalk) m
    simp only [coordWalk_apply] at hzero
    linarith
  have hfilt : #{ε : Fin (2 * m) → Bool |
      ∀ i : Fin (2 * m + 1), wordWalk (2 * m) i.1 ε ≤ wordWalk (2 * m) (Fin.last (2 * m)).1 ε} =
      #{ε : Fin (2 * m) → Bool |
        ∀ l ≤ 2 * m, wordWalk (2 * m) l ε ≤ wordWalk (2 * m) (2 * m) ε} := by
    congr 1
  rw [hprob, hfilt, ← hbij] at hrefl
  have hpow_ne : ((1 / 2 : ℝ) ^ (2 * m)) ≠ 0 := by positivity
  have hcast : (#{η : Fin (2 * m) → Bool | ∀ j ≤ 2 * m, 0 ≤ wordWalk (2 * m) j η} : ℝ) =
      ((2 * m).choose m : ℝ) := by
    apply mul_left_cancel₀ hpow_ne
    linarith [mul_comm ((1 / 2 : ℝ) ^ (2 * m))
      (#{η : Fin (2 * m) → Bool | ∀ j ≤ 2 * m, 0 ≤ wordWalk (2 * m) j η} : ℝ)]
  exact Nat.cast_inj.mp hcast

private lemma card_nonneg_words_odd_mul_two (m : ℕ) :
    2 * #{η : Fin (2 * m + 1) → Bool | ∀ k ≤ 2 * m + 1, 0 ≤ wordWalk (2 * m + 1) k η} =
      #{ξ : Fin (2 * m + 2) → Bool | ∀ k ≤ 2 * m + 2, 0 ≤ wordWalk (2 * m + 2) k ξ} := by
  classical
  have hprod : 2 * #{η : Fin (2 * m + 1) → Bool |
      ∀ k ≤ 2 * m + 1, 0 ≤ wordWalk (2 * m + 1) k η} =
      #(({η : Fin (2 * m + 1) → Bool |
        ∀ k ≤ 2 * m + 1, 0 ≤ wordWalk (2 * m + 1) k η} : Finset (Fin (2 * m + 1) → Bool)) ×ˢ
        (univ : Finset Bool)) := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  rw [hprod]
  refine card_bij (fun p _ ↦ snocWord p.1 p.2) ?_ ?_ ?_
  · rintro ⟨η, b⟩ hp
    rcases mem_product.mp hp with ⟨hη, _⟩
    have hη' := (mem_filter.mp hη).2
    refine mem_filter.mpr ⟨mem_univ _, fun k hk ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [wordWalk_snoc_last]
      have hend0 := hη' (2 * m + 1) le_rfl
      rcases wordWalk_odd_odd m η with ⟨r, hr⟩
      rw [hr] at hend0 ⊢
      cases b <;> simp only [binaryStep_true, binaryStep_false] <;> omega
    · rw [wordWalk_snoc (Nat.lt_succ_iff.mp hlt)]
      exact hη' k (Nat.lt_succ_iff.mp hlt)
  · rintro ⟨η₁, b₁⟩ _ ⟨η₂, b₂⟩ _ heq
    ext i
    · have := congrFun heq i.castSucc
      simpa using this
    · have := congrFun heq ⟨2 * m + 1, Nat.lt_succ_self (2 * m + 1)⟩
      simpa using this
  · intro ξ hξ
    have hξ' := (mem_filter.mp hξ).2
    refine ⟨(initWord ξ, ξ ⟨2 * m + 1, Nat.lt_succ_self (2 * m + 1)⟩),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun k hk ↦ ?_⟩, mem_univ _⟩,
      snocWord_initWord ξ⟩
    have hsnoc := snocWord_initWord ξ
    have hk' := hξ' k (by omega)
    rw [← hsnoc, wordWalk_snoc hk] at hk'
    exact hk'

private lemma card_strict_pos_words_succ (d : ℕ) :
    #{ε : Fin (d + 1) → Bool | ∀ i : Fin (d + 1), 0 < wordWalk (d + 1) (i.1 + 1) ε} =
      #{η : Fin d → Bool | ∀ k ≤ d, 0 ≤ wordWalk d k η} := by
  refine card_bij (fun ε _ ↦ Fin.tail ε) ?_ ?_ ?_
  · intro ε hε
    have hε' : ∀ i : Fin (d + 1), 0 < wordWalk (d + 1) (i.1 + 1) ε := (mem_filter.mp hε).2
    have h0 : ε 0 = true := by
      have h1 := hε' ⟨0, Nat.zero_lt_succ d⟩
      dsimp only at h1
      rw [zero_add] at h1
      have hs := wordWalk_succ_of_lt (Nat.zero_lt_succ d) ε
      simp only [wordWalk_zero, zero_add] at hs
      change wordWalk (d + 1) 1 ε = binaryStep (ε 0) at hs
      cases hb : ε 0
      · rw [hb, binaryStep_false] at hs; omega
      · rfl
    have hcons : (Fin.cons true (Fin.tail ε) : Fin (d + 1) → Bool) = ε := by
      rw [← h0]; exact Fin.cons_self_tail ε
    refine mem_filter.mpr ⟨mem_univ _, fun k hk ↦ ?_⟩
    have hk1 := hε' ⟨k, Nat.lt_succ_of_le hk⟩
    dsimp only at hk1
    rw [← hcons, wordWalk_cons_true] at hk1
    omega
  · intro ε₁ hε₁ ε₂ hε₂ htail
    have hε₁' : ∀ i : Fin (d + 1), 0 < wordWalk (d + 1) (i.1 + 1) ε₁ := (mem_filter.mp hε₁).2
    have hε₂' : ∀ i : Fin (d + 1), 0 < wordWalk (d + 1) (i.1 + 1) ε₂ := (mem_filter.mp hε₂).2
    have h1 := hε₁' ⟨0, Nat.zero_lt_succ d⟩
    have h2 := hε₂' ⟨0, Nat.zero_lt_succ d⟩
    have hs1 := wordWalk_succ_of_lt (Nat.zero_lt_succ d) ε₁
    have hs2 := wordWalk_succ_of_lt (Nat.zero_lt_succ d) ε₂
    simp only [wordWalk_zero, zero_add] at hs1 hs2
    change wordWalk (d + 1) 1 ε₁ = binaryStep (ε₁ 0) at hs1
    change wordWalk (d + 1) 1 ε₂ = binaryStep (ε₂ 0) at hs2
    have he0 : ε₁ 0 = true := by
      cases hb : ε₁ 0 <;> simp_all
    have he0' : ε₂ 0 = true := by
      cases hb : ε₂ 0 <;> simp_all
    rw [← Fin.cons_self_tail ε₁, ← Fin.cons_self_tail ε₂, he0, he0', htail]
  · intro η hη
    have hη' : ∀ k ≤ d, 0 ≤ wordWalk d k η := (mem_filter.mp hη).2
    refine ⟨(Fin.cons true η : Fin (d + 1) → Bool),
      mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_⟩, Fin.tail_cons (α := fun _ ↦ Bool) true η⟩
    rw [wordWalk_cons_true]
    have hk := hη' i.1 (Nat.lt_succ_iff.mp i.2)
    omega

end PrefixWordHelpers

/-! ### Exact positivity identities `(3.2)`–`(3.3)` and bridge step -/

section ExactIdentities

/-- Exact non-negativity probability up to an even horizon `2 * m` (equation `(3.3)`
`\label{e:rs3}` of `arXiv:2310.16657v2`): `ℙ(S_1 ≥ 0, …, S_{2m} ≥ 0) = ℙ(S_{2m} = 0)`. -/
theorem prob_nonneg_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] (m : ℕ) :
    P.real {ω | ∀ j ≤ 2 * m, 0 ≤ S j ω} = P.real {ω | S (2 * m) ω = 0} := by
  classical
  have h := prob_prefix_eq_card (P := P) (S := S) (2 * m)
    (fun w : Fin (2 * m + 1) → ℤ ↦ ∀ i : Fin (2 * m + 1), 0 ≤ w i)
  have hev : {ω : Ω | ∀ i : Fin (2 * m + 1), 0 ≤ S i.1 ω} =
      {ω : Ω | ∀ j ≤ 2 * m, 0 ≤ S j ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩
  have hfilt : #{ε : Fin (2 * m) → Bool | ∀ i : Fin (2 * m + 1), 0 ≤ wordWalk (2 * m) i.1 ε} =
      #{ε : Fin (2 * m) → Bool | ∀ j ≤ 2 * m, 0 ≤ wordWalk (2 * m) j ε} := by
    congr 1
  rw [hev] at h
  rw [h, hfilt, card_nonneg_words_even m, mul_comm, prob_eq_zero_even (P := P) (S := S) m]

private lemma prob_strict_pos_eq_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Ω → ℤ} (d : ℕ) :
    P.real {ω | ∀ j ∈ Finset.Icc 1 d, 0 < S j ω} =
      P.real {ω | ∀ i : Fin d, 0 < S (i.1 + 1) ω} := by
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, mem_Icc]
  exact ⟨fun h i ↦ h (i.1 + 1) ⟨by omega, by omega⟩,
    fun h j ⟨hj1, hjd⟩ ↦ by simpa [Nat.sub_add_cancel hj1] using h ⟨j - 1, by omega⟩⟩

/-- Exact strict-positivity probability up to an even horizon `2 * m` with `1 ≤ m` (equation `(3.2)`
`\label{e:rs2}` of `arXiv:2310.16657v2`): `ℙ(S_1 > 0, …, S_{2m} > 0) = (1 / 2) * ℙ(S_{2m} = 0)`. -/
theorem prob_strict_pos_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] {m : ℕ} (hm : 1 ≤ m) :
    P.real {ω | ∀ j ∈ Finset.Icc 1 (2 * m), 0 < S j ω} =
      (1 / 2) * P.real {ω | S (2 * m) ω = 0} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [prob_strict_pos_eq_fin]
  have h := prob_prefix_eq_card (P := P) (S := S) (2 * (k + 1))
    (fun w : Fin (2 * (k + 1) + 1) → ℤ ↦ ∀ i : Fin (2 * (k + 1)), 0 < w i.succ)
  simp only [Fin.val_succ] at h
  have hcard2 := card_nonneg_words_odd_mul_two k
  rw [show 2 * k + 2 = 2 * (k + 1) by omega] at hcard2
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega] at h ⊢
  rw [h, card_strict_pos_words_succ (2 * k + 1)]
  have hcast : (#{η : Fin (2 * k + 1) → Bool | ∀ l ≤ 2 * k + 1, 0 ≤ wordWalk (2 * k + 1) l η} : ℝ) =
      (1 / 2 : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ) := by
    have hnat : 2 * #{η : Fin (2 * k + 1) → Bool |
        ∀ l ≤ 2 * k + 1, 0 ≤ wordWalk (2 * k + 1) l η} = (2 * (k + 1)).choose (k + 1) := by
      rw [hcard2, card_nonneg_words_even (k + 1)]
    have hreal : (2 : ℝ) * (#{η : Fin (2 * k + 1) → Bool |
        ∀ l ≤ 2 * k + 1, 0 ≤ wordWalk (2 * k + 1) l η} : ℝ) =
        ((2 * (k + 1)).choose (k + 1) : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hcast, ← show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    prob_eq_zero_even (P := P) (S := S) (k + 1)]
  ring

/-- One-step excursion bridge identity `ℙ(C₁(t + 1)) = (1 / 2) * ℙ(C₂(t))` for `1 ≤ t`
(Lemma 3.2(i) of `arXiv:2310.16657v2`). -/
theorem prob_eventC1_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] {t : ℕ} (ht : 1 ≤ t) :
    P.real (eventC1 S (t + 1)) = (1 / 2) * P.real (eventC2 S t) := by
  classical
  have h1 := prob_prefix_eq_card (P := P) (S := S) (t + 1)
    (fun w : Fin (t + 2) → ℤ ↦ ∀ l : ℕ, 0 < l → (hlt : l < t + 1) →
      0 < w ⟨l, by omega⟩ ∧ w ⟨l, by omega⟩ < w (Fin.last (t + 1)))
  have h2 := prob_prefix_eq_card (P := P) (S := S) t
    (fun w : Fin (t + 1) → ℤ ↦ ∀ l : ℕ, 0 < l → (hlt : l ≤ t) →
      0 < w ⟨l, by omega⟩ ∧ w ⟨l, by omega⟩ ≤ w (Fin.last t))
  have hev1 : {ω : Ω | ∀ l : ℕ, 0 < l → (hlt : l < t + 1) →
      0 < S l ω ∧ S l ω < S (Fin.last (t + 1)).1 ω} = eventC1 S (t + 1) := by
    ext ω; simp only [Set.mem_ofPred_eq, Fin.val_last, mem_eventC1]
  have hev2 : {ω : Ω | ∀ l : ℕ, 0 < l → (hlt : l ≤ t) →
      0 < S l ω ∧ S l ω ≤ S (Fin.last t).1 ω} = eventC2 S t := by
    ext ω; simp only [Set.mem_ofPred_eq, Fin.val_last, mem_eventC2]
  rw [hev1] at h1
  rw [hev2] at h2
  have hbij : #{ε : Fin (t + 1) → Bool |
      ∀ l : ℕ, 0 < l → l < t + 1 →
        0 < wordWalk (t + 1) l ε ∧ wordWalk (t + 1) l ε < wordWalk (t + 1) (t + 1) ε} =
      #{η : Fin t → Bool |
        ∀ l : ℕ, 0 < l → l ≤ t →
          0 < wordWalk t l η ∧ wordWalk t l η ≤ wordWalk t t η} := by
    refine card_bij (fun ε _ ↦ initWord ε) ?_ ?_ ?_
    · intro ε hε
      have hε' : ∀ l : ℕ, 0 < l → l < t + 1 →
          0 < wordWalk (t + 1) l ε ∧ wordWalk (t + 1) l ε < wordWalk (t + 1) (t + 1) ε :=
        (mem_filter.mp hε).2
      have hlast : ε ⟨t, Nat.lt_succ_self t⟩ = true := by
        have ht_lt := (hε' t ht (Nat.lt_succ_self t)).2
        rw [wordWalk_succ_of_lt (Nat.lt_succ_self t) ε] at ht_lt
        simp only [Nat.succ_eq_add_one] at ht_lt
        cases hb : ε ⟨t, Nat.lt_succ_self t⟩
        · rw [hb, binaryStep_false] at ht_lt; omega
        · rfl
      have hsnoc : snocWord (initWord ε) true = ε := by
        rw [← hlast]; exact snocWord_initWord ε
      refine mem_filter.mpr ⟨mem_univ _, fun l hl0 hlt ↦ ?_⟩
      have hl' := hε' l hl0 (by omega)
      rw [← hsnoc, wordWalk_snoc hlt, wordWalk_snoc_last, binaryStep_true] at hl'
      exact ⟨hl'.1, by omega⟩
    · intro ε₁ hε₁ ε₂ hε₂ hinit
      have hε₁' : ∀ l : ℕ, 0 < l → l < t + 1 →
          0 < wordWalk (t + 1) l ε₁ ∧ wordWalk (t + 1) l ε₁ < wordWalk (t + 1) (t + 1) ε₁ :=
        (mem_filter.mp hε₁).2
      have hε₂' : ∀ l : ℕ, 0 < l → l < t + 1 →
          0 < wordWalk (t + 1) l ε₂ ∧ wordWalk (t + 1) l ε₂ < wordWalk (t + 1) (t + 1) ε₂ :=
        (mem_filter.mp hε₂).2
      have h1' := (hε₁' t ht (Nat.lt_succ_self t)).2
      have h2' := (hε₂' t ht (Nat.lt_succ_self t)).2
      rw [wordWalk_succ_of_lt (Nat.lt_succ_self t) ε₁] at h1'
      rw [wordWalk_succ_of_lt (Nat.lt_succ_self t) ε₂] at h2'
      simp only [Nat.succ_eq_add_one] at h1' h2'
      have hl1 : ε₁ ⟨t, Nat.lt_succ_self t⟩ = true := by
        cases hb : ε₁ ⟨t, Nat.lt_succ_self t⟩
        · rw [hb, binaryStep_false] at h1'; omega
        · rfl
      have hl2 : ε₂ ⟨t, Nat.lt_succ_self t⟩ = true := by
        cases hb : ε₂ ⟨t, Nat.lt_succ_self t⟩
        · rw [hb, binaryStep_false] at h2'; omega
        · rfl
      rw [← snocWord_initWord ε₁, ← snocWord_initWord ε₂, hl1, hl2, hinit]
    · intro η hη
      have hη' : ∀ l : ℕ, 0 < l → l ≤ t →
          0 < wordWalk t l η ∧ wordWalk t l η ≤ wordWalk t t η := (mem_filter.mp hη).2
      refine ⟨snocWord η true, mem_filter.mpr ⟨mem_univ _, fun l hl0 hlt ↦ ?_⟩,
        initWord_snocWord η true⟩
      have hle : l ≤ t := Nat.lt_succ_iff.mp hlt
      rw [wordWalk_snoc hle, wordWalk_snoc_last, binaryStep_true]
      have hl' := hη' l hl0 hle
      exact ⟨hl'.1, by omega⟩
  simp only [Fin.val_last] at h1 h2
  rw [h1, h2, hbij, pow_succ']
  ring

/-- Asymptotic excursion probability `t * ℙ(C₂(t)) → 1 / 2` as `t → ∞`
(Lemma 3.2(i) of `arXiv:2310.16657v2`). -/
theorem tendsto_mul_prob_eventC2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) * P.real (eventC2 S t)) Filter.atTop (nhds (1 / 2)) := by
  have hC1_succ : Filter.Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) * P.real (eventC1 S (t + 1)))
      Filter.atTop (nhds (1 / 4)) :=
    (tendsto_mul_prob_eventC1 (P := P) (S := S)).comp (Filter.tendsto_add_atTop_nat 1)
  have hratio : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) / ((t + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun t : ℕ ↦ 1 - 1 / ((t + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t _ht
    have hne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  have hprod := ((hratio.mul hC1_succ).const_mul (2 : ℝ))
  rw [one_mul, show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have hne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [prob_eventC1_succ (P := P) (S := S) ht]
  field_simp [hne]

end ExactIdentities

/-! ### Stirling asymptotics for running-maximum events `D₁(t)` and `D₂(r, t)` -/

section BarrierAsymptotics

private noncomputable def centralBinomProb (m : ℕ) : ℝ :=
  ((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)

private lemma sqrt_mul_centralBinomProb_eq_stirling {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (m : ℝ) * centralBinomProb m =
      Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_m : (m.factorial : ℝ) =
      Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    rw [Stirling.stirlingSeq]
    have hden : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    field_simp [hden]
  have hfact_2m : ((2 * m).factorial : ℝ) =
      Stirling.stirlingSeq (2 * m) * Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) *
        (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) := by
    rw [Stirling.stirlingSeq]
    have hden : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) *
        (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) ≠ 0 := by positivity
    field_simp [hden]
  have hchoose : ((2 * m).choose m : ℝ) =
      ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * (m.factorial : ℝ)) := by
    have h := Nat.cast_choose (K := ℝ) (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at h
    exact h
  have hpow : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) * (1 / 2 : ℝ) ^ (2 * m) =
      (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    rw [← mul_pow, show 2 * m = m * 2 by omega, pow_mul]
    congr 1
    push_cast
    ring
  have hsqrt_num : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
    rw [show 2 * ((2 * m : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (m : ℝ) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt_den : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
  have hsm_ne : Stirling.stirlingSeq m ≠ 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact (Stirling.stirlingSeq'_pos k).ne'
  have hexp_ne : (((m : ℝ) / Real.exp 1) ^ m) ≠ 0 := by positivity
  rw [centralBinomProb, hchoose, hfact_2m, hfact_m, div_mul_eq_mul_div, mul_assoc, hpow,
    hsqrt_num]
  have hden_simp :
      (Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) *
        (Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) =
      (Stirling.stirlingSeq m) ^ 2 * (2 * (m : ℝ)) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    calc _ = (Stirling.stirlingSeq m) ^ 2 * (Real.sqrt (2 * (m : ℝ)) ^ 2) *
            (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by ring
      _ = _ := by rw [hsqrt_den]
  rw [hden_simp]
  have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  calc Real.sqrt (m : ℝ) *
        (Stirling.stirlingSeq (2 * m) * (2 * Real.sqrt (m : ℝ)) *
            (((m : ℝ) / Real.exp 1) ^ m) ^ 2 /
          ((Stirling.stirlingSeq m) ^ 2 * (2 * (m : ℝ)) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2))
    _ = (Stirling.stirlingSeq (2 * m) * (2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))) *
          (((m : ℝ) / Real.exp 1) ^ m) ^ 2) /
        ((Stirling.stirlingSeq m) ^ 2 * (2 * (m : ℝ)) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2) := by
      ring
    _ = (Stirling.stirlingSeq (2 * m) * (2 * (m : ℝ)) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2) /
        ((Stirling.stirlingSeq m) ^ 2 * (2 * (m : ℝ)) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2) := by
      rw [hsq_m]
    _ = Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2 := by
      have h2m_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
      have hexp2_ne : (((m : ℝ) / Real.exp 1) ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 hexp_ne
      field_simp [hsm_ne, h2m_ne, hexp2_ne]

private lemma tendsto_sqrt_mul_centralBinomProb :
    Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) * centralBinomProb m)
      Filter.atTop (nhds (1 / Real.sqrt Real.pi)) := by
  have h2m : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hnum := Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2m
  have hden := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  rw [Real.sq_sqrt Real.pi_pos.le] at hden
  have hdiv := hnum.div hden Real.pi_ne_zero
  have hlim : Real.sqrt Real.pi / Real.pi = 1 / Real.sqrt Real.pi := by
    rw [div_eq_div_iff Real.pi_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne',
      one_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact (sqrt_mul_centralBinomProb_eq_stirling hm).symm

private lemma tendsto_atTop_of_even_odd {f : ℕ → ℝ} {L : ℝ}
    (heven : Filter.Tendsto (fun m : ℕ ↦ f (2 * m)) Filter.atTop (nhds L))
    (hodd : Filter.Tendsto (fun m : ℕ ↦ f (2 * m + 1)) Filter.atTop (nhds L)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven ε hε
  obtain ⟨N₂, hN₂⟩ := hodd ε hε
  refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul] at hn ⊢
    exact hN₁ m (by omega)
  · exact hN₂ m (by omega)

private lemma prob_eventD1_eq_prob_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] (t : ℕ) :
    P.real (eventD1 S t) = P.real {ω | ∀ j ≤ t, 0 ≤ S j ω} := by
  classical
  have h1 := prob_prefix_eq_card (P := P) (S := S) t
    (fun w : Fin (t + 1) → ℤ ↦ ∀ i : Fin (t + 1), w i ≤ w (Fin.last t))
  have h2 := prob_prefix_eq_card (P := P) (S := S) t
    (fun w : Fin (t + 1) → ℤ ↦ ∀ i : Fin (t + 1), 0 ≤ w i)
  have hev1 : {ω : Ω | ∀ i : Fin (t + 1), S i.1 ω ≤ S (Fin.last t).1 ω} = eventD1 S t := by
    ext ω; simp only [Set.mem_ofPred_eq, Fin.val_last, mem_eventD1]
    exact ⟨fun h l hl ↦ h ⟨l, Nat.lt_succ_of_le hl⟩, fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩
  have hev2 : {ω : Ω | ∀ i : Fin (t + 1), 0 ≤ S i.1 ω} = {ω : Ω | ∀ j ≤ t, 0 ≤ S j ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩
  rw [hev1] at h1
  rw [hev2] at h2
  have hbij : #{ε : Fin t → Bool |
      ∀ i : Fin (t + 1), wordWalk t i.1 ε ≤ wordWalk t (Fin.last t).1 ε} =
      #{η : Fin t → Bool | ∀ i : Fin (t + 1), 0 ≤ wordWalk t i.1 η} := by
    refine card_bij (fun ε _ i ↦ ε i.rev) ?_ ?_ ?_
    · intro ε hε
      have hε' : ∀ i : Fin (t + 1), wordWalk t i.1 ε ≤ wordWalk t (Fin.last t).1 ε :=
        (mem_filter.mp hε).2
      refine mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_⟩
      rw [wordWalk_rev (Nat.lt_succ_iff.mp i.2)]
      have hle := hε' ⟨t - i.1, by omega⟩
      simp only [Fin.val_last] at hle
      omega
    · intro _ _ _ _ h; ext i; simpa using congrFun h i.rev
    · intro η hη
      have hη' : ∀ i : Fin (t + 1), 0 ≤ wordWalk t i.1 η := (mem_filter.mp hη).2
      refine ⟨fun i ↦ η i.rev, mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_⟩, by ext i; simp⟩
      simp only [Fin.val_last]
      rw [wordWalk_rev_end, wordWalk_rev (Nat.lt_succ_iff.mp i.2)]
      have hnn := hη' ⟨t - i.1, by omega⟩
      dsimp only at hnn
      omega
  rw [h1, h2, hbij]

private lemma prob_eventD1_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] (m : ℕ) :
    P.real (eventD1 S (2 * m)) = centralBinomProb m := by
  rw [prob_eventD1_eq_prob_nonneg, prob_nonneg_even, prob_eq_zero_even, centralBinomProb]

private lemma prob_eventD1_odd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] (m : ℕ) :
    P.real (eventD1 S (2 * m + 1)) = centralBinomProb (m + 1) := by
  classical
  rw [prob_eventD1_eq_prob_nonneg]
  have h := prob_prefix_eq_card (P := P) (S := S) (2 * m + 1)
    (fun w : Fin (2 * m + 2) → ℤ ↦ ∀ i : Fin (2 * m + 2), 0 ≤ w i)
  have hev : {ω : Ω | ∀ i : Fin (2 * m + 2), 0 ≤ S i.1 ω} =
      {ω : Ω | ∀ j ≤ 2 * m + 1, 0 ≤ S j ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩
  have hfilt : #{ε : Fin (2 * m + 1) → Bool |
      ∀ i : Fin (2 * m + 2), 0 ≤ wordWalk (2 * m + 1) i.1 ε} =
      #{ε : Fin (2 * m + 1) → Bool | ∀ k ≤ 2 * m + 1, 0 ≤ wordWalk (2 * m + 1) k ε} := by
    congr 1
  rw [hev] at h
  rw [h, hfilt, centralBinomProb]
  have hcard2 := card_nonneg_words_odd_mul_two m
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, card_nonneg_words_even (m + 1)] at hcard2
  have hcast : (#{ε : Fin (2 * m + 1) → Bool |
      ∀ k ≤ 2 * m + 1, 0 ≤ wordWalk (2 * m + 1) k ε} : ℝ) =
      (1 / 2 : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) := by
    have hreal : (2 : ℝ) * (#{ε : Fin (2 * m + 1) → Bool |
        ∀ k ≤ 2 * m + 1, 0 ≤ wordWalk (2 * m + 1) k ε} : ℝ) =
        ((2 * (m + 1)).choose (m + 1) : ℝ) := by exact_mod_cast hcard2
    linarith
  rw [hcast, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ' (1 / 2 : ℝ) (2 * m + 1)]
  ring

/-- Asymptotic running-maximum probability `√t * ℙ(D₁(t)) → √(2 / π)` as `t → ∞`
(Lemma 3.2(ii) of `arXiv:2310.16657v2`). -/
theorem tendsto_sqrt_mul_prob_eventD1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ) * P.real (eventD1 S t))
      Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
  have hlim_eq : Real.sqrt 2 * (1 / Real.sqrt Real.pi) = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
  have heven : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt ((2 * m : ℕ) : ℝ) * P.real (eventD1 S (2 * m)))
      Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
    rw [← hlim_eq]
    have h1 := tendsto_sqrt_mul_centralBinomProb.const_mul (Real.sqrt 2)
    refine h1.congr fun m ↦ ?_
    rw [prob_eventD1_even (P := P) (S := S) m]
    push_cast
    rw [Real.sqrt_mul (by norm_num)]
    ring
  have hodd : Filter.Tendsto
      (fun m : ℕ ↦ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * P.real (eventD1 S (2 * m + 1)))
      Filter.atTop (nhds (Real.sqrt (2 / Real.pi))) := by
    rw [← hlim_eq]
    have hshift : Filter.Tendsto
        (fun m : ℕ ↦ Real.sqrt ((m + 1 : ℕ) : ℝ) * centralBinomProb (m + 1))
        Filter.atTop (nhds (1 / Real.sqrt Real.pi)) :=
      tendsto_sqrt_mul_centralBinomProb.comp (Filter.tendsto_add_atTop_nat 1)
    have hratio_sq : Filter.Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 2) := by
      have h1 : Filter.Tendsto (fun m : ℕ ↦ 2 - 1 / ((m : ℝ) + 1)) Filter.atTop (nhds (2 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards with m
      have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    have hratio : Filter.Tendsto
        (fun m : ℕ ↦ Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds (Real.sqrt 2)) :=
      (Real.continuous_sqrt.tendsto 2).comp hratio_sq
    refine (hratio.mul hshift).congr' ?_
    filter_upwards with m
    rw [prob_eventD1_odd (P := P) (S := S) m, Real.sqrt_div (Nat.cast_nonneg _)]
    have hne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    field_simp [hne]
  exact tendsto_atTop_of_even_odd heven hodd

/-- Stationarity of the post-time strict lower-barrier event `D₂(r, t)` for `r ≤ t`:
`ℙ(D₂(r, t)) = ℙ(D₂(0, t - r))` (Lemma 3.2(iii) of `arXiv:2310.16657v2`). -/
theorem prob_eventD2_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {r t : ℕ} (hrt : r ≤ t) :
    P.real (eventD2 S r t) = P.real (eventD2 S 0 (t - r)) := by
  conv_lhs => rw [← Nat.add_sub_of_le hrt]
  rw [eventD2_add_eq_eventD2_shift, eventD2_eq_preimage_coordWalk]
  conv_rhs => rw [eventD2_eq_preimage_coordWalk]
  let _ : IsSimpleSymmRandomWalk P (fun m ω ↦ S (r + m) ω - S r ω) :=
    IsSimpleSymmRandomWalkAt.shift_sub (P := P) (S := S) (x := 0) r
  exact measureReal_preimage_path_eq (P := P) (P' := P)
    (S := fun m ω ↦ S (r + m) ω - S r ω) (S' := S) (x := 0)
    (measurableSet_eventD2 measurable_coordWalk 0 (t - r))

private lemma prob_eventD2_zero_eq_strict_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] (d : ℕ) :
    P.real (eventD2 S 0 d) = P.real {ω | ∀ j ∈ Finset.Icc 1 d, 0 < S j ω} := by
  have hae : eventD2 S 0 d =ᶠ[ae P] {ω | ∀ j ∈ Finset.Icc 1 d, 0 < S j ω} := by
    filter_upwards [IsSimpleSymmRandomWalkAt.ae_zero_eq (P := P) (S := S) (x := 0)] with ω h0
    simp only [mem_eventD2, mem_Icc, h0]
    exact ⟨fun h j ⟨hj1, hjd⟩ ↦ h j (by omega) hjd, fun h j hj0 hjd ↦ h j ⟨by omega, hjd⟩⟩
  exact measureReal_congr hae

private lemma prob_eventD2_zero_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {m : ℕ} (hm : 1 ≤ m) :
    P.real (eventD2 S 0 (2 * m)) = (1 / 2) * centralBinomProb m := by
  rw [prob_eventD2_zero_eq_strict_pos, prob_strict_pos_even (P := P) (S := S) hm,
    prob_eq_zero_even (P := P) (S := S) m, centralBinomProb]

private lemma prob_eventD2_zero_odd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] (m : ℕ) :
    P.real (eventD2 S 0 (2 * m + 1)) = (1 / 2) * centralBinomProb m := by
  rw [prob_eventD2_zero_eq_strict_pos, prob_strict_pos_eq_fin]
  have h := prob_prefix_eq_card (P := P) (S := S) (2 * m + 1)
    (fun w : Fin (2 * m + 2) → ℤ ↦ ∀ i : Fin (2 * m + 1), 0 < w i.succ)
  simp only [Fin.val_succ] at h
  rw [h, card_strict_pos_words_succ (2 * m), card_nonneg_words_even m, centralBinomProb, pow_succ']
  ring

/-- Origin-anchored asymptotic barrier probability `√t * ℙ(D₂(0, t)) → 1 / √(2 * π)` as `t → ∞`
(Lemma 3.2(iii) of `arXiv:2310.16657v2`). -/
theorem tendsto_sqrt_mul_prob_eventD2_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ) * P.real (eventD2 S 0 t))
      Filter.atTop (nhds (1 / Real.sqrt (2 * Real.pi))) := by
  have hlim_eq : (Real.sqrt 2 / 2) * (1 / Real.sqrt Real.pi) = 1 / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hnepi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc (Real.sqrt 2 / 2) * (1 / Real.sqrt Real.pi)
      _ = (Real.sqrt 2 / (Real.sqrt 2) ^ 2) * (1 / Real.sqrt Real.pi) := by rw [h2]
      _ = 1 / (Real.sqrt 2 * Real.sqrt Real.pi) := by field_simp [hne2, hnepi]
  have heven : Filter.Tendsto
      (fun m : ℕ ↦ Real.sqrt ((2 * m : ℕ) : ℝ) * P.real (eventD2 S 0 (2 * m)))
      Filter.atTop (nhds (1 / Real.sqrt (2 * Real.pi))) := by
    rw [← hlim_eq]
    refine (tendsto_sqrt_mul_centralBinomProb.const_mul (Real.sqrt 2 / 2)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [prob_eventD2_zero_even (P := P) (S := S) hm]
    push_cast
    rw [Real.sqrt_mul (by norm_num)]
    ring
  have hodd : Filter.Tendsto
      (fun m : ℕ ↦ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * P.real (eventD2 S 0 (2 * m + 1)))
      Filter.atTop (nhds (1 / Real.sqrt (2 * Real.pi))) := by
    rw [← hlim_eq]
    have hratio_sq : Filter.Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) / (m : ℝ))
        Filter.atTop (nhds 2) := by
      have h1 : Filter.Tendsto (fun m : ℕ ↦ 2 + 1 / (m : ℝ)) Filter.atTop (nhds (2 + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hne]
    have hratio : Filter.Tendsto
        (fun m : ℕ ↦ Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / (m : ℝ)) / 2)
        Filter.atTop (nhds (Real.sqrt 2 / 2)) :=
      ((Real.continuous_sqrt.tendsto 2).comp hratio_sq).div_const 2
    refine (hratio.mul tendsto_sqrt_mul_centralBinomProb).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [prob_eventD2_zero_odd (P := P) (S := S) m, Real.sqrt_div (Nat.cast_nonneg _)]
    have hne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    field_simp [hne]
  exact tendsto_atTop_of_even_odd heven hodd

/-- General two-time asymptotic barrier probability `√(t - r) * ℙ(D₂(r, t)) → 1 / √(2 * π)` as
`t - r → ∞` (Lemma 3.2(iii) of `arXiv:2310.16657v2`). -/
theorem tendsto_sqrt_sub_mul_prob_eventD2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ Real.sqrt ((p.2 - p.1 : ℕ) : ℝ) * P.real (eventD2 S p.1 p.2))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) Filter.atTop)
      (nhds (1 / Real.sqrt (2 * Real.pi))) := by
  have hbase : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ Real.sqrt ((p.2 - p.1 : ℕ) : ℝ) * P.real (eventD2 S 0 (p.2 - p.1)))
      (Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) Filter.atTop)
      (nhds (1 / Real.sqrt (2 * Real.pi))) :=
    (tendsto_sqrt_mul_prob_eventD2_zero (P := P) (S := S)).comp Filter.tendsto_comap
  refine hbase.congr' ?_
  filter_upwards [Filter.eventually_comap.mpr
    ((Filter.eventually_ge_atTop 1).mono fun d hd p hp ↦ hp ▸ hd)] with p hp
  rw [prob_eventD2_eq (P := P) (S := S) (by omega : p.1 ≤ p.2)]

end BarrierAsymptotics

end Papers.arxiv_2310_16657
