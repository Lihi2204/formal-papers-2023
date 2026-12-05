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

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2310_16657.PathLaw

/-!
# Expected Number of Rarely Visited Edges of the Simple Symmetric Random Walk

This module evaluates the expected number `𝔼[α(n)]` of rarely visited edges up to time `n` for a
simple symmetric random walk on `ℤ` started at `0`, establishes its one-step recurrence in terms of
nonnegative return probabilities and double factorials, proves that `n ↦ 𝔼[α(n)]` is nondecreasing,
and proves the asymptotic limit `lim_{n → ∞} 𝔼[α(n)] = 2` for Ze-Chun Hu, Xue Peng, Renming Song,
and Yuan Tan, *The asymptotic behavior of rarely visited edges of the simple random walk*
(`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.integral_rarelyVisitedEdgeCount_one`: at time `1`, `𝔼[α(1)] = 1`.
- `Papers.arxiv_2310_16657.integral_rarelyVisitedEdgeCount_succ_sub`: for `n ≥ 1`,
  `𝔼[α(n + 1)] - 𝔼[α(n)] = ℙ(S_j ≥ 0 for all j ≤ n, S_n = 0)`.
- `Papers.arxiv_2310_16657.prob_nonneg_and_eq_zero_of_odd`,
  `Papers.arxiv_2310_16657.prob_nonneg_and_eq_zero_of_even`: evaluation of the nonnegative return
  probability `ℙ(S_j ≥ 0 for all j ≤ n, S_n = 0)` as `0` for odd `n` and
  `2 * (n - 1)‼ / (n + 2)‼` for even `n ≥ 1`.
- `Papers.arxiv_2310_16657.integral_rarelyVisitedEdgeCount_succ_of_odd`,
  `Papers.arxiv_2310_16657.integral_rarelyVisitedEdgeCount_succ_of_even`: parity-split one-step
  recurrence for `𝔼[α(n + 1)]` when `n ≥ 1`.
- `Papers.arxiv_2310_16657.monotone_integral_rarelyVisitedEdgeCount`: `n ↦ 𝔼[α(n)]` is
  nondecreasing.
- `Papers.arxiv_2310_16657.tendsto_integral_rarelyVisitedEdgeCount`: `𝔼[α(n)] → 2` as `n → ∞`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Abstract (line 59) and Section 1 (lines 165–166): `monotone_integral_rarelyVisitedEdgeCount`.
- Section 1 (`\label{thm: expectation of alpha(n)}`, lines 136–145):
  `integral_rarelyVisitedEdgeCount_one`, `integral_rarelyVisitedEdgeCount_succ_of_odd`,
  `integral_rarelyVisitedEdgeCount_succ_of_even`, `tendsto_integral_rarelyVisitedEdgeCount`.
- Section 2 (`\label{eq: expectation n+1 minus n}`, line 304):
  `integral_rarelyVisitedEdgeCount_succ_sub`.
- Section 2 (`\label{eq: n prob 03 odd}`, line 310, and `\label{eq: n prob 03}`, line 320):
  `prob_nonneg_and_eq_zero_of_odd`, `prob_nonneg_and_eq_zero_of_even`.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Nat

namespace Papers.arxiv_2310_16657

/-! ### Finite binary-word bridge for prefix observables and events -/

section FiniteWordHelpers

private def wordWalk (m : ℕ) : ℕ → (Fin m → Bool) → ℤ :=
  fun k ε ↦ binaryWalkPos 0 ε k

@[simp]
private lemma wordWalk_zero (m : ℕ) (ε : Fin m → Bool) : wordWalk m 0 ε = 0 :=
  binaryWalkPos_zero 0 ε

private lemma wordWalk_succ_of_lt {m k : ℕ} (hk : k < m) (ε : Fin m → Bool) :
    wordWalk m (k + 1) ε = wordWalk m k ε + binaryStep (ε ⟨k, hk⟩) :=
  binaryWalkPos_succ_of_lt 0 ε hk

private lemma abs_wordWalk_succ_sub_le_one (m k : ℕ) (ε : Fin m → Bool) :
    |wordWalk m (k + 1) ε - wordWalk m k ε| ≤ 1 :=
  abs_binaryWalkPos_succ_sub_le_one 0 ε k

private lemma fairProb_weight_eq {m : ℕ} (ε : Fin m → Bool) :
    (fairProb : ℝ) ^ #{j : Fin m | ε j = true} *
      (1 - (fairProb : ℝ)) ^ (m - #{j : Fin m | ε j = true}) = (1 / 2 : ℝ) ^ m := by
  have hle : #{j : Fin m | ε j = true} ≤ m := by
    simpa using card_filter_le (univ : Finset (Fin m)) (fun j : Fin m ↦ ε j = true)
  rw [coe_fairProb, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]

private def extendFinPrefix {m : ℕ} (u : Fin (m + 1) → ℤ) : ℕ → ℤ :=
  fun k ↦ if hk : k ≤ m then u ⟨k, Nat.lt_succ_of_le hk⟩ else 0

private lemma coordWalk_extendFinPrefix {m k : ℕ} (hk : k ≤ m) (u : Fin (m + 1) → ℤ) :
    coordWalk k (extendFinPrefix u) = u ⟨k, Nat.lt_succ_of_le hk⟩ := by
  simp [extendFinPrefix, hk]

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

private lemma integral_rarelyVisitedEdgeCount_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    (m : ℕ) :
    ∫ ω, (rarelyVisitedEdgeCount S m ω : ℝ) ∂P =
      (1 / 2 : ℝ) ^ m *
        ∑ ε : Fin m → Bool, (rarelyVisitedEdgeCount (wordWalk m) m ε : ℝ) := by
  have hpath : ∫ ω, (rarelyVisitedEdgeCount S m ω : ℝ) ∂P =
      ∫ w, (rarelyVisitedEdgeCount coordWalk m w : ℝ)
        ∂markovChainLaw (Measure.dirac 0) (integerWalk fairProb) := by
    have heq := integral_path_eq_markovChainLaw (P := P) (S := S) (x := 0)
      (integrable_rarelyVisitedEdgeCount measurable_coordWalk m)
    simp_rw [← rarelyVisitedEdgeCount_eq_coordWalk] at heq
    exact heq
  rw [hpath]
  let F : (Fin (m + 1) → ℤ) → ℝ :=
    fun u ↦ (rarelyVisitedEdgeCount coordWalk m (extendFinPrefix u) : ℝ)
  have hF_meas : Measurable F := Measurable.of_discrete
  have hcongr1 : (fun w : ℕ → ℤ ↦ (rarelyVisitedEdgeCount coordWalk m w : ℝ)) =
      fun w ↦ F (fun i : Fin (m + 1) ↦ w i.1) := by
    ext w
    exact congrArg Nat.cast (rarelyVisitedEdgeCount_congr fun k hk ↦
      (coordWalk_apply k w).trans
        (coordWalk_extendFinPrefix hk (fun i : Fin (m + 1) ↦ w i.1)).symm)
  have hproj1 : Measurable (fun (w : ℕ → ℤ) (i : Fin (m + 1)) ↦ w i.1) := by fun_prop
  have hproj2 : Measurable (fun (ε : Fin m → Bool) (i : Fin (m + 1)) ↦ binaryWalkPos 0 ε i.1) :=
    Measurable.of_discrete
  rw [hcongr1, ← integral_map hproj1.aemeasurable hF_meas.aestronglyMeasurable,
    markovChainLaw_integerWalk_map_prefix fairProb 0 m,
    integral_map hproj2.aemeasurable hF_meas.aestronglyMeasurable]
  have hcongr2 : (fun ε : Fin m → Bool ↦ F (fun i : Fin (m + 1) ↦ binaryWalkPos 0 ε i.1)) =
      fun ε ↦ (rarelyVisitedEdgeCount (wordWalk m) m ε : ℝ) := by
    ext ε
    exact congrArg Nat.cast (rarelyVisitedEdgeCount_congr fun k hk ↦
      coordWalk_extendFinPrefix hk (fun i : Fin (m + 1) ↦ binaryWalkPos 0 ε i.1))
  rw [hcongr2, integral_fintype Integrable.of_finite, mul_sum]
  refine sum_congr rfl fun ε _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, pi_bernoulliMeasure_singleton fairProb ε,
    fairProb_weight_eq ε, ENNReal.toReal_ofReal (by positivity)]

private lemma rarelyVisitedEdgeCount_wordWalk_one (ε : Fin 1 → Bool) :
    rarelyVisitedEdgeCount (wordWalk 1) 1 ε = 1 := by
  have hstep : wordWalk 1 1 ε = binaryStep (ε 0) := by
    simpa using wordWalk_succ_of_lt Nat.zero_lt_one ε
  have hsite : rarelyVisitedEdgeSites (wordWalk 1) 1 ε = {if ε 0 then 0 else -1} := by
    ext x
    rw [mem_rarelyVisitedEdgeSites, mem_singleton, edgeLocalTime_eq_card_range, range_one,
      filter_singleton]
    cases h0 : ε 0 <;> simp only [wordWalk_zero, hstep, h0, binaryStep_false, binaryStep_true,
       Bool.false_eq_true, ↓reduceIte]
    · split_ifs with hx
      · exact ⟨fun _ ↦ by omega, fun _ ↦ card_singleton 0⟩
      · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (Or.inr ⟨by omega, h.symm⟩) hx⟩
    · split_ifs with hx
      · exact ⟨fun _ ↦ by omega, fun _ ↦ card_singleton 0⟩
      · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (Or.inl ⟨h.symm, by omega⟩) hx⟩
  rw [rarelyVisitedEdgeCount_eq_card_sites, hsite, card_singleton]

end FiniteWordHelpers

/-! ### Step-one path decomposition and last-visit reflection bijection -/

section OneStepCombinatorics

private def shiftWordWalk (n : ℕ) : ℕ → (Fin (n + 1) → Bool) → ℤ :=
  fun k ε ↦ wordWalk (n + 1) (k + 1) ε

private lemma wordWalk_succ_eq_tail (n k : ℕ) (ε : Fin (n + 1) → Bool) :
    wordWalk (n + 1) (k + 1) ε = wordWalk n k (Fin.tail ε) + binaryStep (ε 0) := by
  simp only [wordWalk, binaryWalkPos_def, zero_add]
  have hfilt : ({j : Fin (n + 1) | j.1 < k + 1} : Finset (Fin (n + 1))) =
      insert 0 (({i : Fin n | i.1 < k} : Finset (Fin n)).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
    ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j
  have h0 : (0 : Fin (n + 1)) ∉
      (({i : Fin n | i.1 < k} : Finset (Fin n)).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
    simp [Fin.succ_ne_zero]
  rw [hfilt, sum_insert h0, sum_map]
  simp only [Function.Embedding.coeFn_mk, Fin.tail]
  ring

private lemma rarelyVisitedEdgeCount_shiftWordWalk (n : ℕ) (ε : Fin (n + 1) → Bool) :
    rarelyVisitedEdgeCount (shiftWordWalk n) n ε =
      rarelyVisitedEdgeCount (wordWalk n) n (Fin.tail ε) := by
  have hcongr : rarelyVisitedEdgeCount (shiftWordWalk n) n ε =
      rarelyVisitedEdgeCount (fun k η ↦ wordWalk n k η + binaryStep (ε 0)) n (Fin.tail ε) :=
    rarelyVisitedEdgeCount_congr fun k _ ↦ wordWalk_succ_eq_tail n k ε
  rw [hcongr, rarelyVisitedEdgeCount_add_const]

private lemma sum_rarelyVisitedEdgeCount_shiftWordWalk (n : ℕ) :
    ∑ ε : Fin (n + 1) → Bool, (rarelyVisitedEdgeCount (shiftWordWalk n) n ε : ℝ) =
      2 * ∑ η : Fin n → Bool, (rarelyVisitedEdgeCount (wordWalk n) n η : ℝ) := by
  simp_rw [rarelyVisitedEdgeCount_shiftWordWalk]
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.tail_cons, Fintype.sum_bool]
  ring

private lemma edgeLocalTime_wordWalk_succ_of_true (n : ℕ) {ε : Fin (n + 1) → Bool}
    (hε0 : ε 0 = true) (y : ℤ) :
    edgeLocalTime (wordWalk (n + 1)) y (n + 1) ε =
      edgeLocalTime (shiftWordWalk n) y n ε + if y = 0 then 1 else 0 := by
  rw [edgeLocalTime_eq_card_range, edgeLocalTime_eq_card_range]
  have h1 : wordWalk (n + 1) 1 ε = 1 := by
    simpa [hε0] using wordWalk_succ_of_lt (Nat.zero_lt_succ n) ε
  have hrng : Finset.range (n + 1) =
      insert 0 ((Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩) := by
    ext j; cases j <;> simp
  rw [hrng, filter_insert, filter_map]
  have hp0 : ((wordWalk (n + 1) 0 ε = y ∧ wordWalk (n + 1) (0 + 1) ε = y + 1) ∨
      (wordWalk (n + 1) 0 ε = y + 1 ∧ wordWalk (n + 1) (0 + 1) ε = y)) ↔ y = 0 := by
    rw [wordWalk_zero, zero_add, h1]; omega
  by_cases hy0 : y = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hp0.mpr hy0) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hy0 h, card_insert_of_notMem (by simp), card_map]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mt hp0.mp hy0),
      ite_eq_right_iff.mpr fun h ↦ absurd h hy0, card_map, add_zero]; rfl

private lemma count_sub_shift_of_true (n : ℕ) {ε : Fin (n + 1) → Bool} (hε0 : ε 0 = true) :
    (rarelyVisitedEdgeCount (wordWalk (n + 1)) (n + 1) ε : ℝ) -
      (rarelyVisitedEdgeCount (shiftWordWalk n) n ε : ℝ) =
      (if edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1 then 1 else 0) -
        (if edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2 then 1 else 0) := by
  rw [rarelyVisitedEdgeCount_eq_card_sites, rarelyVisitedEdgeCount_eq_card_sites]
  set S₁ := rarelyVisitedEdgeSites (wordWalk (n + 1)) (n + 1) ε
  set S₂ := rarelyVisitedEdgeSites (shiftWordWalk n) n ε
  have herase : S₁.erase 0 = S₂.erase 0 := by
    ext y
    simp only [S₁, S₂, mem_erase, mem_rarelyVisitedEdgeSites]
    refine and_congr_right fun hy0 ↦ ?_
    rw [edgeLocalTime_wordWalk_succ_of_true n hε0 y,
      ite_eq_right_iff.mpr fun h ↦ absurd h hy0, add_zero]
  have hL0 := edgeLocalTime_wordWalk_succ_of_true n hε0 0
  simp only [↓reduceIte] at hL0
  have hm1 : 0 ∈ S₁ ↔ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1 :=
    mem_rarelyVisitedEdgeSites _ 0 (n + 1) ε
  have hm2 : 0 ∈ S₂ ↔ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2 := by
    rw [mem_rarelyVisitedEdgeSites, hL0]; omega
  have hcard1 : S₁.card = (S₁.erase 0).card +
      if edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1 then 1 else 0 := by
    by_cases h0 : 0 ∈ S₁
    · simp only [hm1.mp h0, ↓reduceIte, card_erase_add_one h0]
    · simp only [mt hm1.mpr h0, ↓reduceIte, erase_eq_of_notMem h0, add_zero]
  have hcard2 : S₂.card = (S₂.erase 0).card +
      if edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2 then 1 else 0 := by
    by_cases h0 : 0 ∈ S₂
    · simp only [hm2.mp h0, ↓reduceIte, card_erase_add_one h0]
    · simp only [mt hm2.mpr h0, ↓reduceIte, erase_eq_of_notMem h0, add_zero]
  rw [hcard1, hcard2, herase]
  push_cast
  ring

private def negWord {m : ℕ} (ε : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ !ε j

private lemma negWord_involutive {m : ℕ} (ε : Fin m → Bool) : negWord (negWord ε) = ε := by
  ext j; simp [negWord]

private lemma wordWalk_negWord {m : ℕ} (k : ℕ) (ε : Fin m → Bool) :
    wordWalk m k (negWord ε) = -wordWalk m k ε := by
  change binaryWalkPos 0 (fun j ↦ !ε j) k = -binaryWalkPos 0 ε k
  simpa only [neg_zero] using binaryWalkPos_neg 0 ε k

private lemma sum_count_sub_shift (n : ℕ) :
    ∑ ε : Fin (n + 1) → Bool,
        ((rarelyVisitedEdgeCount (wordWalk (n + 1)) (n + 1) ε : ℝ) -
          (rarelyVisitedEdgeCount (shiftWordWalk n) n ε : ℝ)) =
      2 * ((#{ε : Fin (n + 1) → Bool |
            ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1} : ℝ) -
          (#{ε : Fin (n + 1) → Bool |
            ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2} : ℝ)) := by
  let d (ε : Fin (n + 1) → Bool) : ℝ :=
    (rarelyVisitedEdgeCount (wordWalk (n + 1)) (n + 1) ε : ℝ) -
      (rarelyVisitedEdgeCount (shiftWordWalk n) n ε : ℝ)
  have hd_neg (ε : Fin (n + 1) → Bool) : d (negWord ε) = d ε := by
    have h1 : rarelyVisitedEdgeCount (wordWalk (n + 1)) (n + 1) (negWord ε) =
        rarelyVisitedEdgeCount (wordWalk (n + 1)) (n + 1) ε :=
      (rarelyVisitedEdgeCount_congr (S₂ := fun k ω ↦ -wordWalk (n + 1) k ω) (ω₂ := ε)
        fun k _ ↦ wordWalk_negWord k ε).trans
        (rarelyVisitedEdgeCount_neg (wordWalk (n + 1)) (n + 1) ε)
    have h2 : rarelyVisitedEdgeCount (shiftWordWalk n) n (negWord ε) =
        rarelyVisitedEdgeCount (shiftWordWalk n) n ε :=
      (rarelyVisitedEdgeCount_congr (S₂ := fun k ω ↦ -shiftWordWalk n k ω) (ω₂ := ε)
        fun k _ ↦ wordWalk_negWord (k + 1) ε).trans
        (rarelyVisitedEdgeCount_neg (shiftWordWalk n) n ε)
    simp only [d, h1, h2]
  change ∑ ε : Fin (n + 1) → Bool, d ε = _
  rw [← sum_filter_add_sum_filter_not univ (fun ε : Fin (n + 1) → Bool ↦ ε 0 = true)]
  have hfalse : ∑ ε : Fin (n + 1) → Bool with ¬ ε 0 = true, d ε =
      ∑ ε : Fin (n + 1) → Bool with ε 0 = true, d ε := by
    refine sum_bij (fun ε _ ↦ negWord ε) ?_ ?_ ?_ fun ε _ ↦ (hd_neg ε).symm
    · intro ε hε; rcases mem_filter.mp hε with ⟨_, h0⟩
      exact mem_filter.mpr ⟨mem_univ _, by simp [negWord, Bool.eq_false_iff.mpr h0]⟩
    · intro ε₁ _ ε₂ _ h; simpa only [negWord_involutive] using congrArg negWord h
    · intro ε hε; rcases mem_filter.mp hε with ⟨_, h0⟩
      exact ⟨negWord ε, mem_filter.mpr ⟨mem_univ _, by simp [negWord, h0]⟩, negWord_involutive ε⟩
  rw [hfalse, ← two_mul]; congr 1
  have htrue : ∑ ε : Fin (n + 1) → Bool with ε 0 = true, d ε =
      ∑ ε : Fin (n + 1) → Bool with ε 0 = true,
        ((if edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1 then (1 : ℝ) else 0) -
          (if edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2 then (1 : ℝ) else 0)) :=
    sum_congr rfl fun ε hε ↦ count_sub_shift_of_true n (mem_filter.mp hε).2
  rw [htrue, sum_sub_distrib, sum_boole, sum_boole, filter_filter, filter_filter]

private def lastOne {n : ℕ} (ε : Fin (n + 1) → Bool) : ℕ :=
  ({k ∈ Finset.Icc 1 (n + 1) | wordWalk (n + 1) k ε = 1}).sup id

private lemma lastOne_le {n : ℕ} (ε : Fin (n + 1) → Bool) : lastOne ε ≤ n + 1 :=
  Finset.sup_le fun _ hk ↦ (mem_Icc.mp (mem_filter.mp hk).1).2

private lemma le_lastOne {n k : ℕ} {ε : Fin (n + 1) → Bool}
    (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) (hW : wordWalk (n + 1) k ε = 1) :
    k ≤ lastOne ε :=
  Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, hkn⟩, hW⟩)

private lemma mem_lastOne_of_true {n : ℕ} {ε : Fin (n + 1) → Bool} (hε0 : ε 0 = true) :
    1 ≤ lastOne ε ∧ lastOne ε ≤ n + 1 ∧ wordWalk (n + 1) (lastOne ε) ε = 1 := by
  have h1 : wordWalk (n + 1) 1 ε = 1 := by
    simpa [hε0] using wordWalk_succ_of_lt (Nat.zero_lt_succ n) ε
  have hmem1 : 1 ∈ ({k ∈ Finset.Icc 1 (n + 1) | wordWalk (n + 1) k ε = 1}) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, h1⟩
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨1, hmem1⟩ id
  have hm_mem : lastOne ε ∈ ({k ∈ Finset.Icc 1 (n + 1) | wordWalk (n + 1) k ε = 1}) := by
    simpa only [lastOne, id_eq, hsup] using hm
  rcases mem_filter.mp hm_mem with ⟨hIcc, hWm⟩
  exact ⟨(mem_Icc.mp hIcc).1, (mem_Icc.mp hIcc).2, hWm⟩

private lemma wordWalk_ne_one_of_gt_lastOne {n k : ℕ} {ε : Fin (n + 1) → Bool}
    (hk : lastOne ε < k) (hkn : k ≤ n + 1) : wordWalk (n + 1) k ε ≠ 1 := by
  intro hW
  exact not_le_of_gt hk (le_lastOne (by omega) hkn hW)

private lemma edgeLocalTime_zero_eq_one_iff_of_true {n : ℕ} {ε : Fin (n + 1) → Bool}
    (hε0 : ε 0 = true) :
    edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1 ↔
      ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ wordWalk (n + 1) k ε := by
  have hW1 : wordWalk (n + 1) 1 ε = 1 := by
    simpa [hε0] using wordWalk_succ_of_lt (Nat.zero_lt_succ n) ε
  rw [edgeLocalTime_eq_card_range]
  set C := {j ∈ Finset.range (n + 1) |
    (wordWalk (n + 1) j ε = 0 ∧ wordWalk (n + 1) (j + 1) ε = 0 + 1) ∨
      (wordWalk (n + 1) j ε = 0 + 1 ∧ wordWalk (n + 1) (j + 1) ε = 0)}
  have h0C : 0 ∈ C := mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ n),
    Or.inl ⟨wordWalk_zero (n + 1) ε, by simpa using hW1⟩⟩
  constructor
  · intro hcard k hk1 hkn
    have hCeq : C = {0} := by
      rcases card_eq_one.mp hcard with ⟨a, ha⟩
      have h0a : 0 = a := mem_singleton.mp (ha ▸ h0C)
      exact h0a ▸ ha
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp only [zero_add, hW1]; exact le_rfl
      · have hm1 : 1 ≤ wordWalk (n + 1) m ε := ih (by omega) (by omega)
        have hstep := abs_wordWalk_succ_sub_le_one (n + 1) m ε
        have hge : wordWalk (n + 1) (m + 1) ε - wordWalk (n + 1) m ε ≥ -1 :=
          neg_le_of_abs_le hstep
        by_contra hlt
        have hWm : wordWalk (n + 1) m ε = 1 := by omega
        have hWm1 : wordWalk (n + 1) (m + 1) ε = 0 := by omega
        have hmC : m ∈ C := mem_filter.mpr ⟨mem_range.mpr (by omega),
          Or.inr ⟨by simpa using hWm, hWm1⟩⟩
        exact hm0 (mem_singleton.mp (hCeq ▸ hmC))
  · intro hpos
    have hCeq : C = {0} := by
      ext j
      rw [mem_singleton]
      refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ h0C⟩
      by_contra hj0
      rcases mem_filter.mp hj with ⟨hjr, hcross⟩
      have hjlt : j < n + 1 := mem_range.mp hjr
      have h1 : 1 ≤ wordWalk (n + 1) j ε := hpos j (by omega) (by omega)
      have h2 : 1 ≤ wordWalk (n + 1) (j + 1) ε := hpos (j + 1) (by omega) hjlt
      omega
    rw [hCeq, card_singleton]

private def reflectAfterLastOne {n : ℕ} (ε : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun j ↦ if lastOne ε ≤ j.1 then !ε j else ε j

private lemma reflectAfterLastOne_zero_of_true {n : ℕ} {ε : Fin (n + 1) → Bool}
    (hε0 : ε 0 = true) : reflectAfterLastOne ε 0 = true := by
  have h1 := (mem_lastOne_of_true hε0).1
  simp only [reflectAfterLastOne]
  split_ifs with h
  · simp only [Fin.val_zero] at h; omega
  · exact hε0

private lemma wordWalk_reflectAfterLastOne_of_le {n k : ℕ} {ε : Fin (n + 1) → Bool}
    (hk : k ≤ lastOne ε) :
    wordWalk (n + 1) k (reflectAfterLastOne ε) = wordWalk (n + 1) k ε := by
  simp only [wordWalk, binaryWalkPos_def]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hjlt : j.1 < k := (mem_filter.mp hj).2
  rw [show reflectAfterLastOne ε j = ε j from
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma wordWalk_reflectAfterLastOne_of_ge {n k : ℕ} {ε : Fin (n + 1) → Bool}
    (hε0 : ε 0 = true) (hk : lastOne ε ≤ k) :
    wordWalk (n + 1) k (reflectAfterLastOne ε) = 2 - wordWalk (n + 1) k ε := by
  have hWσ : wordWalk (n + 1) (lastOne ε) ε = 1 := (mem_lastOne_of_true hε0).2.2
  have hsplit : ({j : Fin (n + 1) | j.1 < k} : Finset (Fin (n + 1))) =
      ({j : Fin (n + 1) | j.1 < lastOne ε} : Finset (Fin (n + 1))) ∪
        ({j : Fin (n + 1) | lastOne ε ≤ j.1 ∧ j.1 < k} : Finset (Fin (n + 1))) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  have hdisj : Disjoint ({j : Fin (n + 1) | j.1 < lastOne ε} : Finset (Fin (n + 1)))
      ({j : Fin (n + 1) | lastOne ε ≤ j.1 ∧ j.1 < k} : Finset (Fin (n + 1))) := by
    rw [disjoint_filter]; intro j _ h1 h2; omega
  have hpre : ∑ j : Fin (n + 1) with j.1 < lastOne ε, binaryStep (reflectAfterLastOne ε j) =
      ∑ j : Fin (n + 1) with j.1 < lastOne ε, binaryStep (ε j) :=
    sum_congr rfl fun j hj ↦ congrArg binaryStep <| by
      have hjlt := (mem_filter.mp hj).2
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hpost : ∑ j : Fin (n + 1) with lastOne ε ≤ j.1 ∧ j.1 < k,
        binaryStep (reflectAfterLastOne ε j) =
      -∑ j : Fin (n + 1) with lastOne ε ≤ j.1 ∧ j.1 < k, binaryStep (ε j) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjge := (mem_filter.mp hj).2.1
    rw [show reflectAfterLastOne ε j = !ε j from ite_eq_left_iff.mpr fun h ↦ absurd hjge h,
      binaryStep_not]
  simp only [wordWalk, binaryWalkPos_def, zero_add] at hWσ ⊢
  have hLHS : ∑ j : Fin (n + 1) with j.1 < k, binaryStep (reflectAfterLastOne ε j) =
      (∑ j : Fin (n + 1) with j.1 < lastOne ε, binaryStep (ε j)) -
        ∑ j : Fin (n + 1) with lastOne ε ≤ j.1 ∧ j.1 < k, binaryStep (ε j) := by
    rw [hsplit, sum_union hdisj, hpre, hpost, sub_eq_add_neg]
  have hWk : ∑ j : Fin (n + 1) with j.1 < k, binaryStep (ε j) =
      (∑ j : Fin (n + 1) with j.1 < lastOne ε, binaryStep (ε j)) +
        ∑ j : Fin (n + 1) with lastOne ε ≤ j.1 ∧ j.1 < k, binaryStep (ε j) := by
    rw [hsplit, sum_union hdisj]
  rw [hLHS, hWk, hWσ]
  ring

private lemma lastOne_reflectAfterLastOne_eq {n : ℕ} {ε : Fin (n + 1) → Bool}
    (hne' : ∀ k, lastOne ε + 1 ≤ k → k ≤ n + 1 →
      wordWalk (n + 1) k (reflectAfterLastOne ε) ≠ 1)
    (hne : ∀ k, lastOne ε + 1 ≤ k → k ≤ n + 1 → wordWalk (n + 1) k ε ≠ 1) :
    lastOne (reflectAfterLastOne ε) = lastOne ε := by
  have hset : ({k ∈ Finset.Icc 1 (n + 1) | wordWalk (n + 1) k (reflectAfterLastOne ε) = 1}) =
      ({k ∈ Finset.Icc 1 (n + 1) | wordWalk (n + 1) k ε = 1}) := by
    ext k; simp only [mem_filter, mem_Icc]; refine and_congr_right fun ⟨_, hkn⟩ ↦ ?_
    by_cases hkσ : k ≤ lastOne ε
    · rw [wordWalk_reflectAfterLastOne_of_le hkσ]
    · exact iff_of_false (hne' k (by omega) hkn) (hne k (by omega) hkn)
  simp only [lastOne, hset]

private lemma mem_L2_and_lastOne_of_mem_L1_lt {n : ℕ} {ε : Fin (n + 1) → Bool}
    (hε0 : ε 0 = true) (hL1 : edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1)
    (hσ : lastOne ε < n + 1) :
    edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) (reflectAfterLastOne ε) = 2 ∧
      lastOne (reflectAfterLastOne ε) = lastOne ε := by
  have hpos := (edgeLocalTime_zero_eq_one_iff_of_true hε0).mp hL1
  rcases mem_lastOne_of_true hε0 with ⟨hσ1, _, hWσ⟩
  have hge2 : ∀ k, lastOne ε + 1 ≤ k → k ≤ n + 1 → 2 ≤ wordWalk (n + 1) k ε := fun k hk1 hkn ↦ by
    have := hpos k (by omega) hkn
    have := wordWalk_ne_one_of_gt_lastOne (ε := ε) (by omega) hkn
    omega
  have hWσ1 : wordWalk (n + 1) (lastOne ε + 1) ε = 2 := by
    have := hge2 (lastOne ε + 1) le_rfl (by omega)
    have := (le_abs_self _).trans (abs_wordWalk_succ_sub_le_one (n + 1) (lastOne ε) ε)
    omega
  set ε' := reflectAfterLastOne ε
  have hle0' : ∀ k, lastOne ε + 1 ≤ k → k ≤ n + 1 → wordWalk (n + 1) k ε' ≤ 0 := fun k hk1 hkn ↦ by
    rw [wordWalk_reflectAfterLastOne_of_ge hε0 (by omega)]; have := hge2 k hk1 hkn; omega
  have hσ_eq : lastOne ε' = lastOne ε := lastOne_reflectAfterLastOne_eq
    (fun k hk1 hkn ↦ by change wordWalk (n + 1) k ε' ≠ 1; have := hle0' k hk1 hkn; omega)
    (fun k hk1 hkn ↦ wordWalk_ne_one_of_gt_lastOne (ε := ε) (by omega) hkn)
  refine ⟨?_, hσ_eq⟩
  rw [edgeLocalTime_eq_card_range]
  have hC : {j ∈ Finset.range (n + 1) |
      (wordWalk (n + 1) j ε' = 0 ∧ wordWalk (n + 1) (j + 1) ε' = 0 + 1) ∨
        (wordWalk (n + 1) j ε' = 0 + 1 ∧ wordWalk (n + 1) (j + 1) ε' = 0)} =
      {0, lastOne ε} := by
    ext j; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hjr, hcross⟩
      by_cases hj0 : j = 0; · exact Or.inl hj0
      by_cases hjσ : j = lastOne ε; · exact Or.inr hjσ
      by_cases hjlt : j < lastOne ε
      · have h1 : 1 ≤ wordWalk (n + 1) j ε' := by
          rw [wordWalk_reflectAfterLastOne_of_le (by omega)]; exact hpos j (by omega) (by omega)
        have h2 : 1 ≤ wordWalk (n + 1) (j + 1) ε' := by
          rw [wordWalk_reflectAfterLastOne_of_le (by omega)]
          exact hpos (j + 1) (by omega) (by omega)
        omega
      · have := hle0' j (by omega) (by omega); have := hle0' (j + 1) (by omega) hjr; omega
    · rintro (rfl | rfl)
      · refine ⟨Nat.zero_lt_succ n, Or.inl ⟨wordWalk_zero (n + 1) ε', ?_⟩⟩
        rw [zero_add, wordWalk_reflectAfterLastOne_of_le hσ1]
        simpa [hε0] using wordWalk_succ_of_lt (Nat.zero_lt_succ n) ε
      · refine ⟨hσ, Or.inr ⟨?_, ?_⟩⟩
        · rw [zero_add, wordWalk_reflectAfterLastOne_of_le le_rfl, hWσ]
        · rw [wordWalk_reflectAfterLastOne_of_ge hε0 (by omega), hWσ1]; ring
  rw [hC, card_pair (by omega)]

private lemma profile_of_edgeLocalTime_zero_eq_two {n : ℕ} {ε : Fin (n + 1) → Bool}
    (hε0 : ε 0 = true) (hL2 : edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2) :
    lastOne ε < n + 1 ∧
      (∀ k, 1 ≤ k → k ≤ lastOne ε → 1 ≤ wordWalk (n + 1) k ε) ∧
      (∀ k, lastOne ε + 1 ≤ k → k ≤ n + 1 → wordWalk (n + 1) k ε ≤ 0) := by
  have hW1 : wordWalk (n + 1) 1 ε = 1 := by
    simpa [hε0] using wordWalk_succ_of_lt (Nat.zero_lt_succ n) ε
  rw [edgeLocalTime_eq_card_range] at hL2
  set C := {j ∈ Finset.range (n + 1) |
    (wordWalk (n + 1) j ε = 0 ∧ wordWalk (n + 1) (j + 1) ε = 0 + 1) ∨
      (wordWalk (n + 1) j ε = 0 + 1 ∧ wordWalk (n + 1) (j + 1) ε = 0)}
  have h0C : 0 ∈ C := mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ n),
    Or.inl ⟨wordWalk_zero (n + 1) ε, by simpa using hW1⟩⟩
  have hcard_erase : (C.erase 0).card = 1 := by have := card_erase_add_one h0C; omega
  rcases card_eq_one.mp hcard_erase with ⟨m, hm_eq⟩
  rcases mem_erase.mp (hm_eq ▸ mem_singleton_self m) with ⟨hm0, hmC⟩
  have hmn : m < n + 1 := mem_range.mp (mem_filter.mp hmC).1
  have hnotC : ∀ j, j ∈ C → j = 0 ∨ j = m := fun j hj ↦ by
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · exact Or.inr (mem_singleton.mp (hm_eq ▸ mem_erase.mpr ⟨hj0, hj⟩))
  have hpos_m : ∀ k, 1 ≤ k → k ≤ m → 1 ≤ wordWalk (n + 1) k ε := fun k hk1 hkm ↦ by
    induction k with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; simp only [zero_add, hW1]; exact le_rfl
      · have hr1 := ih (by omega) (by omega)
        have hge := neg_le_of_abs_le (abs_wordWalk_succ_sub_le_one (n + 1) r ε)
        by_contra hlt
        have hrC : r ∈ C := mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr ⟨by omega, by omega⟩⟩
        rcases hnotC r hrC with rfl | rfl <;> omega
  have hWm : wordWalk (n + 1) m ε = 1 ∧ wordWalk (n + 1) (m + 1) ε = 0 := by
    have := hpos_m m (by omega) le_rfl; have := (mem_filter.mp hmC).2; omega
  have hnonpos_m : ∀ k, m + 1 ≤ k → k ≤ n + 1 → wordWalk (n + 1) k ε ≤ 0 := fun k hmk hkn ↦ by
    induction k with
    | zero => omega
    | succ r ih =>
      by_cases hrm : r = m
      · subst hrm; simp only [hWm.2, le_refl]
      · have hr0 := ih (by omega) (by omega)
        have hle := (le_abs_self _).trans (abs_wordWalk_succ_sub_le_one (n + 1) r ε)
        by_contra hgt
        have hrC : r ∈ C := mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl ⟨by omega, by omega⟩⟩
        rcases hnotC r hrC with rfl | rfl <;> omega
  have hσ_eq : lastOne ε = m := by
    refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) (le_lastOne (by omega) (by omega) hWm.1)
    simp only [id_eq]
    rcases mem_filter.mp hk with ⟨hkIcc, hWk⟩
    have hkn := (mem_Icc.mp hkIcc).2
    by_contra hgt; have := hnonpos_m k (by omega) hkn; omega
  rw [hσ_eq]; exact ⟨hmn, hpos_m, hnonpos_m⟩

private lemma mem_L1_lt_and_lastOne_of_mem_L2 {n : ℕ} {ε : Fin (n + 1) → Bool}
    (hε0 : ε 0 = true) (hL2 : edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2) :
    (edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) (reflectAfterLastOne ε) = 1 ∧
      lastOne (reflectAfterLastOne ε) < n + 1) ∧
      lastOne (reflectAfterLastOne ε) = lastOne ε := by
  rcases profile_of_edgeLocalTime_zero_eq_two hε0 hL2 with ⟨hσn, hpos, hnonpos⟩
  have hε'0 : reflectAfterLastOne ε 0 = true := reflectAfterLastOne_zero_of_true hε0
  set ε' := reflectAfterLastOne ε
  have hge2' : ∀ k, lastOne ε + 1 ≤ k → k ≤ n + 1 → 2 ≤ wordWalk (n + 1) k ε' := fun k hk1 hkn ↦ by
    rw [wordWalk_reflectAfterLastOne_of_ge hε0 (by omega)]; have := hnonpos k hk1 hkn; omega
  have hL1' : edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε' = 1 := by
    rw [edgeLocalTime_zero_eq_one_iff_of_true hε'0]; intro k hk1 hkn
    by_cases hkσ : k ≤ lastOne ε
    · rw [wordWalk_reflectAfterLastOne_of_le hkσ]; exact hpos k hk1 hkσ
    · have := hge2' k (by omega) hkn; omega
  have hσ_eq : lastOne ε' = lastOne ε := lastOne_reflectAfterLastOne_eq
    (fun k hk1 hkn ↦ by change wordWalk (n + 1) k ε' ≠ 1; have := hge2' k hk1 hkn; omega)
    (fun k hk1 hkn ↦ by have := hnonpos k hk1 hkn; omega)
  exact ⟨⟨hL1', hσ_eq ▸ hσn⟩, hσ_eq⟩

private lemma reflectAfterLastOne_cancel {n : ℕ} {ε : Fin (n + 1) → Bool}
    (hσ : lastOne (reflectAfterLastOne ε) = lastOne ε) :
    reflectAfterLastOne (reflectAfterLastOne ε) = ε := by
  ext j; simp only [reflectAfterLastOne, hσ]; split_ifs <;> simp

private lemma card_L1_lt_eq_card_L2 (n : ℕ) :
    #{ε : Fin (n + 1) → Bool |
        ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1 ∧ lastOne ε < n + 1} =
      #{ε : Fin (n + 1) → Bool |
        ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2} := by
  refine card_bij (fun ε _ ↦ reflectAfterLastOne ε) ?_ ?_ ?_
  · intro ε hε
    rcases mem_filter.mp hε with ⟨_, h0, hL1, hσ⟩
    exact mem_filter.mpr ⟨mem_univ _, reflectAfterLastOne_zero_of_true h0,
      (mem_L2_and_lastOne_of_mem_L1_lt h0 hL1 hσ).1⟩
  · intro ε₁ hε₁ ε₂ hε₂ heq
    rcases mem_filter.mp hε₁ with ⟨_, h0₁, hL1₁, hσ₁⟩
    rcases mem_filter.mp hε₂ with ⟨_, h0₂, hL1₂, hσ₂⟩
    have hc₁ := reflectAfterLastOne_cancel (mem_L2_and_lastOne_of_mem_L1_lt h0₁ hL1₁ hσ₁).2
    have hc₂ := reflectAfterLastOne_cancel (mem_L2_and_lastOne_of_mem_L1_lt h0₂ hL1₂ hσ₂).2
    simpa only [hc₁, hc₂] using congrArg reflectAfterLastOne heq
  · intro ε hε
    rcases mem_filter.mp hε with ⟨_, h0, hL2⟩
    rcases mem_L1_lt_and_lastOne_of_mem_L2 h0 hL2 with ⟨⟨hL1', hσ'⟩, hσ_eq⟩
    exact ⟨reflectAfterLastOne ε,
      mem_filter.mpr ⟨mem_univ _, reflectAfterLastOne_zero_of_true h0, hL1', hσ'⟩,
      reflectAfterLastOne_cancel hσ_eq⟩

private lemma card_L1_eq_last_eq_card_nonneg (n : ℕ) :
    #{ε : Fin (n + 1) → Bool |
        ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1 ∧ lastOne ε = n + 1} =
      #{η : Fin n → Bool | (∀ j ≤ n, 0 ≤ wordWalk n j η) ∧ wordWalk n n η = 0} := by
  refine (card_bij (fun (η : Fin n → Bool) _ ↦ Fin.cons true η) ?_ ?_ ?_).symm
  · intro η hη
    rcases mem_filter.mp hη with ⟨_, hnn, hend⟩
    have h0 : (Fin.cons true η : Fin (n + 1) → Bool) 0 = true := rfl
    have hstep (k : ℕ) : wordWalk (n + 1) (k + 1) (Fin.cons true η) = wordWalk n k η + 1 := by
      simpa using wordWalk_succ_eq_tail n k (Fin.cons true η)
    have hL1 : edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) (Fin.cons true η) = 1 := by
      rw [edgeLocalTime_zero_eq_one_iff_of_true h0]; intro k hk1 hkn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [hstep j]; have := hnn j (by omega); omega
    have hWn1 : wordWalk (n + 1) (n + 1) (Fin.cons true η) = 1 := by rw [hstep n, hend, zero_add]
    have hσ : lastOne (Fin.cons true η) = n + 1 :=
      le_antisymm (lastOne_le _) (le_lastOne (by omega) le_rfl hWn1)
    exact mem_filter.mpr ⟨mem_univ _, h0, hL1, hσ⟩
  · intro η₁ _ η₂ _ h; simpa only [Fin.tail_cons] using congrArg Fin.tail h
  · intro ε hε
    rcases mem_filter.mp hε with ⟨_, h0, hL1, hσ⟩
    have hpos := (edgeLocalTime_zero_eq_one_iff_of_true h0).mp hL1
    have hWn1 : wordWalk (n + 1) (n + 1) ε = 1 := by
      have hW := (mem_lastOne_of_true h0).2.2; rwa [hσ] at hW
    refine ⟨Fin.tail ε, mem_filter.mpr ⟨mem_univ _, ⟨fun j hjn ↦ ?_, ?_⟩⟩, ?_⟩
    · have := hpos (j + 1) (by omega) (by omega)
      have hstep := wordWalk_succ_eq_tail n j ε; simp only [h0, binaryStep_true] at hstep; omega
    · have hstep := wordWalk_succ_eq_tail n n ε
      simp only [h0, binaryStep_true, hWn1] at hstep; omega
    · ext i; exact Fin.cases h0.symm (fun _ ↦ rfl) i

private lemma card_L1_sub_card_L2 (n : ℕ) :
    (#{ε : Fin (n + 1) → Bool |
        ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1} : ℝ) -
      (#{ε : Fin (n + 1) → Bool |
        ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2} : ℝ) =
      (#{η : Fin n → Bool | (∀ j ≤ n, 0 ≤ wordWalk n j η) ∧ wordWalk n n η = 0} : ℝ) := by
  have hpart := card_filter_add_card_filter_not
    (s := {ε : Fin (n + 1) → Bool |
      ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1})
    (p := fun ε ↦ lastOne ε < n + 1)
  simp only [filter_filter] at hpart
  have h1 : #{ε : Fin (n + 1) → Bool |
      (ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1) ∧ lastOne ε < n + 1} =
      #{ε : Fin (n + 1) → Bool |
        ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1 ∧ lastOne ε < n + 1} :=
    congrArg card (filter_congr fun _ _ ↦ and_assoc)
  have h2 : #{ε : Fin (n + 1) → Bool |
      (ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1) ∧ ¬ lastOne ε < n + 1} =
      #{ε : Fin (n + 1) → Bool |
        ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1 ∧ lastOne ε = n + 1} :=
    congrArg card (filter_congr fun ε _ ↦
      ⟨fun ⟨⟨h0, hL⟩, hge⟩ ↦ ⟨h0, hL, le_antisymm (lastOne_le ε) (not_lt.mp hge)⟩,
        fun ⟨h0, hL, heq⟩ ↦ ⟨⟨h0, hL⟩, by omega⟩⟩)
  rw [h1, h2, card_L1_lt_eq_card_L2 n, card_L1_eq_last_eq_card_nonneg n] at hpart
  have hpartR : (#{ε : Fin (n + 1) → Bool |
        ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 2} : ℝ) +
      (#{η : Fin n → Bool | (∀ j ≤ n, 0 ≤ wordWalk n j η) ∧ wordWalk n n η = 0} : ℝ) =
      (#{ε : Fin (n + 1) → Bool |
        ε 0 = true ∧ edgeLocalTime (wordWalk (n + 1)) 0 (n + 1) ε = 1} : ℝ) := by
    exact_mod_cast hpart
  linarith

end OneStepCombinatorics

/-! ### Combinatorial and double-factorial helpers for nonnegative excursions -/

section ExcursionCombinatorics

private lemma card_words_true_eq_choose (N m : ℕ) :
    #{ε : Fin N → Bool | #{j : Fin N | ε j = true} = m} = N.choose m := by
  have hbij : #{ε : Fin N → Bool | #{j : Fin N | ε j = true} = m} =
      ((univ : Finset (Fin N)).powersetCard m).card := by
    refine card_bij (fun ε _ ↦ ({j : Fin N | ε j = true} : Finset (Fin N))) ?_ ?_ ?_
    · intro ε hε; exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hε).2⟩
    · intro ε₁ _ ε₂ _ h; ext j; exact Bool.eq_iff_iff.mpr (by simpa using Finset.ext_iff.mp h j)
    · intro s hs; rcases mem_powersetCard.mp hs with ⟨_, hcard⟩
      refine ⟨fun j ↦ decide (j ∈ s), mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext j; simp⟩
      convert hcard using 2; ext j; simp
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

private lemma card_nonneg_and_eq_zero_even (k : ℕ) :
    (#{ε : Fin (2 * k) → Bool |
        (∀ j ≤ 2 * k, 0 ≤ wordWalk (2 * k) j ε) ∧ wordWalk (2 * k) (2 * k) ε = 0} : ℝ) =
      ((2 * k).choose k : ℝ) - ((2 * k).choose (k + 1) : ℝ) := by
  classical
  have hneg : #{ε : Fin (2 * k) → Bool |
        (∀ j ≤ 2 * k, 0 ≤ wordWalk (2 * k) j ε) ∧ wordWalk (2 * k) (2 * k) ε = 0} =
      #{ε : Fin (2 * k) → Bool |
        (∀ j ≤ 2 * k, wordWalk (2 * k) j ε ≤ 0) ∧ wordWalk (2 * k) (2 * k) ε = 0} := by
    refine card_bij (fun ε _ ↦ negWord ε) ?_ ?_ ?_
    · intro ε hε; rcases mem_filter.mp hε with ⟨_, hnn, hend⟩
      refine mem_filter.mpr ⟨mem_univ _, ⟨fun j hj ↦ ?_, by rw [wordWalk_negWord, hend, neg_zero]⟩⟩
      rw [wordWalk_negWord]; linarith [hnn j hj]
    · intro ε₁ _ ε₂ _ h; simpa only [negWord_involutive] using congrArg negWord h
    · intro ε hε; rcases mem_filter.mp hε with ⟨_, hnp, hend⟩
      refine ⟨negWord ε, mem_filter.mpr ⟨mem_univ _, ⟨fun j hj ↦ ?_, ?_⟩⟩, negWord_involutive ε⟩
      · rw [wordWalk_negWord]; linarith [hnp j hj]
      · rw [wordWalk_negWord, hend, neg_zero]
  have hpart := card_filter_add_card_filter_not
    (s := {ε : Fin (2 * k) → Bool | wordWalk (2 * k) (2 * k) ε = 0})
    (p := fun ε ↦ ∃ j ≤ 2 * k, (1 : ℤ) ≤ wordWalk (2 * k) j ε)
  simp only [filter_filter] at hpart
  have hhit : #{ε : Fin (2 * k) → Bool |
        wordWalk (2 * k) (2 * k) ε = 0 ∧ ∃ j ≤ 2 * k, (1 : ℤ) ≤ wordWalk (2 * k) j ε} =
      #{ε : Fin (2 * k) → Bool | wordWalk (2 * k) (2 * k) ε = 2} := by
    have hswap : #{ε : Fin (2 * k) → Bool |
        wordWalk (2 * k) (2 * k) ε = 0 ∧ ∃ j ≤ 2 * k, (1 : ℤ) ≤ wordWalk (2 * k) j ε} =
        #{ε : Fin (2 * k) → Bool |
          (∃ j ≤ 2 * k, (1 : ℤ) ≤ binaryWalkPos 0 ε j) ∧ binaryWalkPos 0 ε (2 * k) = 0} :=
      congrArg card (filter_congr fun _ _ ↦ and_comm)
    exact hswap.trans <| (Fintype.card_subtype _).symm.trans <|
      (Fintype.card_congr (reflectMaxEndpointEquiv (n := 2 * k) (x := 0) (a := 1) (y := 0)
        zero_le_one zero_le_one)).trans (Fintype.card_subtype _)
  have hstay : #{ε : Fin (2 * k) → Bool |
      wordWalk (2 * k) (2 * k) ε = 0 ∧ ¬ ∃ j ≤ 2 * k, (1 : ℤ) ≤ wordWalk (2 * k) j ε} =
      #{ε : Fin (2 * k) → Bool |
        (∀ j ≤ 2 * k, wordWalk (2 * k) j ε ≤ 0) ∧ wordWalk (2 * k) (2 * k) ε = 0} :=
    congrArg card (filter_congr fun ε _ ↦ by
      simp only [not_exists, not_and]
      exact ⟨fun ⟨h0, hall⟩ ↦ ⟨fun j hj ↦ by have := hall j hj; omega, h0⟩,
        fun ⟨hall, h0⟩ ↦ ⟨h0, fun j hj ↦ by have := hall j hj; omega⟩⟩)
  have hc0 : #{ε : Fin (2 * k) → Bool | wordWalk (2 * k) (2 * k) ε = 0} = (2 * k).choose k := by
    rw [← card_words_true_eq_choose (2 * k) k]
    exact congrArg card (filter_congr fun ε _ ↦ by rw [wordWalk, binaryWalkPos_end 0 ε]; omega)
  have hc2 : #{ε : Fin (2 * k) → Bool | wordWalk (2 * k) (2 * k) ε = 2} =
      (2 * k).choose (k + 1) := by
    rw [← card_words_true_eq_choose (2 * k) (k + 1)]
    exact congrArg card (filter_congr fun ε _ ↦ by rw [wordWalk, binaryWalkPos_end 0 ε]; omega)
  rw [hhit, hstay, ← hneg, hc2, hc0] at hpart
  have hpartR : ((2 * k).choose (k + 1) : ℝ) +
      (#{ε : Fin (2 * k) → Bool |
        (∀ j ≤ 2 * k, 0 ≤ wordWalk (2 * k) j ε) ∧ wordWalk (2 * k) (2 * k) ε = 0} : ℝ) =
      ((2 * k).choose k : ℝ) := by exact_mod_cast hpart
  linarith

private lemma catalan_diff_eq_doubleFactorial (m : ℕ) :
    (1 / 2 : ℝ) ^ (2 * m + 2) *
      (((2 * m + 2).choose (m + 1) : ℝ) - ((2 * m + 2).choose (m + 2) : ℝ)) =
      2 * ((2 * m + 1)‼ : ℝ) / ((2 * m + 4)‼ : ℝ) := by
  have hfac : (2 * m + 2)! = 2 ^ (m + 1) * (m + 1)! * (2 * m + 1)‼ := by
    have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    have h2 : (2 * m + 2)‼ = 2 ^ (m + 1) * (m + 1)! := by
      simpa only [show 2 * (m + 1) = 2 * m + 2 by ring] using Nat.doubleFactorial_two_mul (m + 1)
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring] at h1; rw [h1, h2]
  have hdf4 : (2 * m + 4)‼ = 2 ^ (m + 2) * (m + 2)! := by
    simpa only [show 2 * (m + 2) = 2 * m + 4 by ring] using Nat.doubleFactorial_two_mul (m + 2)
  have hc1 : (2 * m + 2).choose (m + 1) * (2 * m + 4)‼ =
      2 ^ (2 * m + 3) * (m + 2) * (2 * m + 1)‼ := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m + 1)) ?_
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m + 2)
    rw [show 2 * m + 2 - (m + 1) = m + 1 by omega] at hch
    calc (2 * m + 2).choose (m + 1) * (2 * m + 4)‼ * (m + 1)!
        = 2 ^ (m + 2) * (m + 2) * ((2 * m + 2).choose (m + 1) * (m + 1)! * (m + 1)!) := by
          rw [hdf4, Nat.factorial_succ (m + 1)]; ring
      _ = 2 ^ (m + 2) * (m + 2) * (2 * m + 2)! := by rw [hch]
      _ = 2 ^ (2 * m + 3) * (m + 2) * (2 * m + 1)‼ * (m + 1)! := by
          rw [hfac, show 2 * m + 3 = (m + 2) + (m + 1) by ring, pow_add]; ring
  have hc2 : (2 * m + 2).choose (m + 2) * (2 * m + 4)‼ =
      2 ^ (2 * m + 3) * (m + 1) * (2 * m + 1)‼ := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) ?_
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m + 2 ≤ 2 * m + 2)
    rw [show 2 * m + 2 - (m + 2) = m by omega] at hch
    calc (2 * m + 2).choose (m + 2) * (2 * m + 4)‼ * m !
        = 2 ^ (m + 2) * ((2 * m + 2).choose (m + 2) * (m + 2)! * m !) := by rw [hdf4]; ring
      _ = 2 ^ (m + 2) * (2 * m + 2)! := by rw [hch]
      _ = 2 ^ (2 * m + 3) * (m + 1) * (2 * m + 1)‼ * m ! := by
          rw [hfac, Nat.factorial_succ m, show 2 * m + 3 = (m + 2) + (m + 1) by ring, pow_add]; ring
  have hc1R : ((2 * m + 2).choose (m + 1) : ℝ) * ((2 * m + 4)‼ : ℝ) =
      (2 : ℝ) ^ (2 * m + 3) * ((m : ℝ) + 2) * ((2 * m + 1)‼ : ℝ) := by exact_mod_cast hc1
  have hc2R : ((2 * m + 2).choose (m + 2) : ℝ) * ((2 * m + 4)‼ : ℝ) =
      (2 : ℝ) ^ (2 * m + 3) * ((m : ℝ) + 1) * ((2 * m + 1)‼ : ℝ) := by exact_mod_cast hc2
  have hpos : (0 : ℝ) < ((2 * m + 4)‼ : ℝ) := by positivity
  rw [eq_div_iff hpos.ne']
  calc (1 / 2 : ℝ) ^ (2 * m + 2) *
        (((2 * m + 2).choose (m + 1) : ℝ) - ((2 * m + 2).choose (m + 2) : ℝ)) *
        ((2 * m + 4)‼ : ℝ)
      = (1 / 2 : ℝ) ^ (2 * m + 2) *
          (((2 * m + 2).choose (m + 1) : ℝ) * ((2 * m + 4)‼ : ℝ) -
            ((2 * m + 2).choose (m + 2) : ℝ) * ((2 * m + 4)‼ : ℝ)) := by ring
    _ = (1 / 2 : ℝ) ^ (2 * m + 2) * ((2 : ℝ) ^ (2 * m + 2) * (2 * ((2 * m + 1)‼ : ℝ))) := by
        rw [hc1R, hc2R, pow_succ (2 : ℝ) (2 * m + 2)]; ring
    _ = ((1 / 2 : ℝ) * 2) ^ (2 * m + 2) * (2 * ((2 * m + 1)‼ : ℝ)) := by rw [mul_pow]; ring
    _ = 2 * ((2 * m + 1)‼ : ℝ) := by norm_num

private lemma doubleFactorial_ratio_sq_le (k : ℕ) :
    (((2 * k + 1)‼ : ℝ) / ((2 * k + 2)‼ : ℝ)) ^ 2 ≤ 1 / (2 * (k : ℝ) + 3) := by
  induction k with
  | zero =>
    have h1 : ((1)‼ : ℝ) = 1 := by norm_cast
    have h2 : ((2)‼ : ℝ) = 2 := by exact_mod_cast (rfl : (2)‼ = 2)
    norm_num [h1, h2]
  | succ k ih =>
    have hnum : (2 * (k + 1) + 1)‼ = (2 * k + 3) * (2 * k + 1)‼ := by
      simpa only [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring] using
        Nat.doubleFactorial_add_two (2 * k + 1)
    have hden : (2 * (k + 1) + 2)‼ = (2 * k + 4) * (2 * k + 2)‼ := by
      simpa only [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring] using
        Nat.doubleFactorial_add_two (2 * k + 2)
    have hratio : ((2 * (k + 1) + 1)‼ : ℝ) / ((2 * (k + 1) + 2)‼ : ℝ) =
        ((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 4)) *
          (((2 * k + 1)‼ : ℝ) / ((2 * k + 2)‼ : ℝ)) := by
      rw [hnum, hden]; push_cast; rw [mul_div_mul_comm]
    rw [hratio, mul_pow]
    refine (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans ?_
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith

end ExcursionCombinatorics

/-! ### Public expectation formulas, recurrence, monotonicity, and limit -/

section MainResults

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]

/-- At time `1`, the expected number of rarely visited edges of a simple symmetric random walk
started at `0` equals `1`. -/
theorem integral_rarelyVisitedEdgeCount_one :
    ∫ ω, (rarelyVisitedEdgeCount S 1 ω : ℝ) ∂P = 1 := by
  rw [integral_rarelyVisitedEdgeCount_eq_sum 1]
  simp_rw [rarelyVisitedEdgeCount_wordWalk_one, Nat.cast_one]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

private lemma prob_nonneg_and_eq_zero_eq_card (m : ℕ) :
    P.real {ω | (∀ j ≤ m, 0 ≤ S j ω) ∧ S m ω = 0} =
      (1 / 2 : ℝ) ^ m *
        (#{ε : Fin m → Bool |
          (∀ j ≤ m, 0 ≤ wordWalk m j ε) ∧ wordWalk m m ε = 0} : ℝ) := by
  classical
  have hset : {ω : Ω | (∀ j ≤ m, 0 ≤ S j ω) ∧ S m ω = 0} =
      {ω : Ω | (∀ i : Fin (m + 1), 0 ≤ S i.1 ω) ∧ S (Fin.last m).1 ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fin.val_last]
    exact and_congr ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2),
      fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩⟩ Iff.rfl
  rw [hset, prob_prefix_eq_card m (fun u ↦ (∀ i : Fin (m + 1), 0 ≤ u i) ∧ u (Fin.last m) = 0)]
  exact congrArg ((1 / 2 : ℝ) ^ m * ·) (congrArg Nat.cast (congrArg card (filter_congr fun ε _ ↦ by
    simp only [Fin.val_last]
    exact and_congr ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩,
      fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩ Iff.rfl)))

/-- One-step difference identity for the expected number of rarely visited edges: for every `n ≥ 1`,
`𝔼[α(n + 1)] - 𝔼[α(n)]` equals the probability `ℙ(S_j ≥ 0 for all j ≤ n, S_n = 0)`. -/
theorem integral_rarelyVisitedEdgeCount_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (rarelyVisitedEdgeCount S (n + 1) ω : ℝ) ∂P -
      ∫ ω, (rarelyVisitedEdgeCount S n ω : ℝ) ∂P =
      P.real {ω | (∀ j ≤ n, 0 ≤ S j ω) ∧ S n ω = 0} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [integral_rarelyVisitedEdgeCount_eq_sum (m + 1 + 1),
    integral_rarelyVisitedEdgeCount_eq_sum (m + 1), prob_nonneg_and_eq_zero_eq_card (m + 1)]
  have hshift : (1 / 2 : ℝ) ^ (m + 1) *
      ∑ η : Fin (m + 1) → Bool, (rarelyVisitedEdgeCount (wordWalk (m + 1)) (m + 1) η : ℝ) =
      (1 / 2 : ℝ) ^ (m + 1 + 1) *
        ∑ ε : Fin (m + 1 + 1) → Bool,
          (rarelyVisitedEdgeCount (shiftWordWalk (m + 1)) (m + 1) ε : ℝ) := by
    rw [sum_rarelyVisitedEdgeCount_shiftWordWalk (m + 1), pow_succ (1 / 2 : ℝ) (m + 1)]; ring
  rw [hshift, ← mul_sub, ← sum_sub_distrib, sum_count_sub_shift (m + 1),
    card_L1_sub_card_L2 (m + 1), pow_succ (1 / 2 : ℝ) (m + 1)]; ring

/-- At any odd horizon `n`, a simple symmetric random walk started at `0` returns to `0` at time `n`
while staying nonnegative with probability `0`. -/
theorem prob_nonneg_and_eq_zero_of_odd {n : ℕ} (hn : Odd n) :
    P.real {ω | (∀ j ≤ n, 0 ≤ S j ω) ∧ S n ω = 0} = 0 := by
  rcases hn with ⟨k, rfl⟩
  rw [prob_nonneg_and_eq_zero_eq_card (2 * k + 1)]
  have hempty : ({ε : Fin (2 * k + 1) → Bool |
      (∀ j ≤ 2 * k + 1, 0 ≤ wordWalk (2 * k + 1) j ε) ∧
        wordWalk (2 * k + 1) (2 * k + 1) ε = 0} : Finset (Fin (2 * k + 1) → Bool)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro ε hε
    have hend := (mem_filter.mp hε).2.2; rw [wordWalk, binaryWalkPos_end 0 ε] at hend; omega
  rw [hempty, card_empty, Nat.cast_zero, mul_zero]

/-- At any positive even horizon `n`, the probability that a simple symmetric random walk started at
`0` remains nonnegative through time `n` and satisfies `S n = 0` equals
`2 * (n - 1)‼ / (n + 2)‼`. -/
theorem prob_nonneg_and_eq_zero_of_even {n : ℕ} (hn1 : 1 ≤ n) (hn : Even n) :
    P.real {ω | (∀ j ≤ n, 0 ≤ S j ω) ∧ S n ω = 0} =
      2 * ((n - 1)‼ : ℝ) / ((n + 2)‼ : ℝ) := by
  rcases hn with ⟨k, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have h2m : m + 1 + (m + 1) = 2 * (m + 1) := by ring
  rw [h2m, prob_nonneg_and_eq_zero_eq_card (2 * (m + 1)), card_nonneg_and_eq_zero_even (m + 1)]
  simpa only [show 2 * (m + 1) = 2 * m + 2 by ring,
    show 2 * m + 2 - 1 = 2 * m + 1 by omega] using catalan_diff_eq_doubleFactorial m

/-- For every odd `n ≥ 1`, the expected number of rarely visited edges satisfies
`𝔼[α(n + 1)] = 𝔼[α(n)]`. -/
theorem integral_rarelyVisitedEdgeCount_succ_of_odd {n : ℕ} (hn1 : 1 ≤ n) (hn : Odd n) :
    ∫ ω, (rarelyVisitedEdgeCount S (n + 1) ω : ℝ) ∂P =
      ∫ ω, (rarelyVisitedEdgeCount S n ω : ℝ) ∂P := by
  have hsub := integral_rarelyVisitedEdgeCount_succ_sub (P := P) (S := S) hn1
  rw [prob_nonneg_and_eq_zero_of_odd (P := P) (S := S) hn] at hsub
  linarith

/-- For every even `n ≥ 1`, the expected number of rarely visited edges satisfies
`𝔼[α(n + 1)] = 𝔼[α(n)] + 2 * (n - 1)‼ / (n + 2)‼`. -/
theorem integral_rarelyVisitedEdgeCount_succ_of_even {n : ℕ} (hn1 : 1 ≤ n) (hn : Even n) :
    ∫ ω, (rarelyVisitedEdgeCount S (n + 1) ω : ℝ) ∂P =
      ∫ ω, (rarelyVisitedEdgeCount S n ω : ℝ) ∂P +
        2 * ((n - 1)‼ : ℝ) / ((n + 2)‼ : ℝ) := by
  have hsub := integral_rarelyVisitedEdgeCount_succ_sub (P := P) (S := S) hn1
  rw [prob_nonneg_and_eq_zero_of_even (P := P) (S := S) hn1 hn] at hsub
  linarith

/-- The expected number `n ↦ 𝔼[α(n)]` of rarely visited edges is nondecreasing in `n`. -/
theorem monotone_integral_rarelyVisitedEdgeCount :
    Monotone (fun n : ℕ ↦ ∫ ω, (rarelyVisitedEdgeCount S n ω : ℝ) ∂P) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases n with
  | zero =>
    simp only [rarelyVisitedEdgeCount_zero, Nat.cast_zero, integral_zero,
      integral_rarelyVisitedEdgeCount_one]
    norm_num
  | succ m =>
    have hsub := integral_rarelyVisitedEdgeCount_succ_sub (P := P) (S := S) (Nat.succ_pos m)
    have hnn : 0 ≤ P.real {ω | (∀ j ≤ m + 1, 0 ≤ S j ω) ∧ S (m + 1) ω = 0} := measureReal_nonneg
    linarith

private lemma integral_rarelyVisitedEdgeCount_two_mul_add_one (k : ℕ) :
    ∫ ω, (rarelyVisitedEdgeCount S (2 * k + 1) ω : ℝ) ∂P =
      2 - 2 * ((2 * k + 1)‼ : ℝ) / ((2 * k + 2)‼ : ℝ) := by
  induction k with
  | zero =>
    have h1 : ((1)‼ : ℝ) = 1 := by norm_cast
    have h2 : ((2)‼ : ℝ) = 2 := by exact_mod_cast (rfl : (2)‼ = 2)
    simp only [mul_zero, zero_add, integral_rarelyVisitedEdgeCount_one, h1, h2]; norm_num
  | succ k ih =>
    have hodd : ∫ ω, (rarelyVisitedEdgeCount S (2 * k + 2) ω : ℝ) ∂P =
        ∫ ω, (rarelyVisitedEdgeCount S (2 * k + 1) ω : ℝ) ∂P :=
      integral_rarelyVisitedEdgeCount_succ_of_odd (by omega) ⟨k, rfl⟩
    have heven : ∫ ω, (rarelyVisitedEdgeCount S (2 * (k + 1) + 1) ω : ℝ) ∂P =
        ∫ ω, (rarelyVisitedEdgeCount S (2 * k + 2) ω : ℝ) ∂P +
          2 * ((2 * k + 1)‼ : ℝ) / ((2 * k + 4)‼ : ℝ) := by
      simpa only [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring,
        show 2 * k + 2 - 1 = 2 * k + 1 by omega] using
        integral_rarelyVisitedEdgeCount_succ_of_even (P := P) (S := S)
          (n := 2 * k + 2) (by omega) ⟨k + 1, by ring⟩
    have hnum : (2 * (k + 1) + 1)‼ = (2 * k + 3) * (2 * k + 1)‼ := by
      simpa only [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring] using
        Nat.doubleFactorial_add_two (2 * k + 1)
    have hden : (2 * k + 4)‼ = (2 * k + 4) * (2 * k + 2)‼ :=
      Nat.doubleFactorial_add_two (2 * k + 2)
    have hden' : (2 * (k + 1) + 2)‼ = (2 * k + 4) * (2 * k + 2)‼ := by
      simpa only [show 2 * (k + 1) + 2 = 2 * k + 4 by ring] using hden
    rw [heven, hodd, ih, hnum, hden, hden']; push_cast
    have hp1 : (0 : ℝ) < ((2 * k + 2)‼ : ℝ) := by positivity
    have hp2 : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
    field_simp; ring

/-- As `n → ∞`, the expected number `𝔼[α(n)]` of rarely visited edges converges to `2`. -/
theorem tendsto_integral_rarelyVisitedEdgeCount :
    Filter.Tendsto (fun n : ℕ ↦ ∫ ω, (rarelyVisitedEdgeCount S n ω : ℝ) ∂P)
      Filter.atTop (nhds 2) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
  refine ⟨2 * N + 1, fun n hn ↦ ?_⟩
  let k := (n - 1) / 2
  have hkN : N ≤ k := by omega
  have hEk : ∫ ω, (rarelyVisitedEdgeCount S n ω : ℝ) ∂P =
      2 - 2 * ((2 * k + 1)‼ : ℝ) / ((2 * k + 2)‼ : ℝ) := by
    rcases (by omega : n = 2 * k + 1 ∨ n = (2 * k + 1) + 1) with hnk | hnk
    · rw [hnk]; exact integral_rarelyVisitedEdgeCount_two_mul_add_one (P := P) (S := S) k
    · rw [hnk, integral_rarelyVisitedEdgeCount_succ_of_odd (P := P) (S := S) (by omega) ⟨k, rfl⟩]
      exact integral_rarelyVisitedEdgeCount_two_mul_add_one (P := P) (S := S) k
  set r : ℝ := ((2 * k + 1)‼ : ℝ) / ((2 * k + 2)‼ : ℝ)
  have hr_nonneg : 0 ≤ r := by positivity
  have hdist : dist (∫ ω, (rarelyVisitedEdgeCount S n ω : ℝ) ∂P) 2 = 2 * r := by
    rw [Real.dist_eq, hEk, mul_div_assoc, show 2 - 2 * r - 2 = -(2 * r) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  rw [hdist]
  have hden_gt : 4 / ε ^ 2 < 2 * (k : ℝ) + 3 := by
    have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN; linarith
  have hr_sq : r ^ 2 ≤ 1 / (2 * (k : ℝ) + 3) := doubleFactorial_ratio_sq_le k
  have hbound : 1 / (2 * (k : ℝ) + 3) < ε ^ 2 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := (div_lt_iff₀ (by positivity)).mp hden_gt; linarith
  have hlt_sq : (2 * r) ^ 2 < ε ^ 2 := by have := hr_sq.trans_lt hbound; linarith
  nlinarith

end MainResults

end Papers.arxiv_2310_16657
