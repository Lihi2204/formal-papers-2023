module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Durrett, "Triple birthday matches in
   the Senate: Lies, damned lies and chatGPT", arXiv:2302.09643 (v1),
   https://arxiv.org/abs/2302.09643. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2302_09643.Defs
import Papers.arxiv_2302_09643.DoubleBirthdays
import Papers.arxiv_2302_09643.Independence
import Papers.arxiv_2302_09643.TripleBonferroni
import TauCeti.Probability.UniformSampling

/-!
# Concrete Birthday Witnesses and Exact Rational Evaluations

This module provides concrete birthday-configuration witnesses and counterexamples on
`Fin 100 → Fin 365`, `Fin 4 → Fin 2`, and `Fin 4 → Fin 6`, small-parameter exact rational
evaluations (`(n = 6, d = 3)` and `(n = 4, d = 6)`), and Senate `(n = 100, d = 365)` monotonicity,
underdispersion, non-Poisson, and zero-triple enclosure bounds for Rick Durrett,
*Triple birthday matches in the Senate: Lies, damned lies and chatGPT* (`arXiv:2302.09643v1`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_09643.witness_senate_triple_and_double`: explicit Senate birthday assignment
  `f : Fin 100 → Fin 365` with `exactMatchCount 3 f = 1` and `exactMatchCount 2 f = 10` (and
  hence `1 ≤ exactMatchCount 3 f`), matching the 2018 Senate configuration in Section 1.
- `Papers.arxiv_2302_09643.witness_pairwise_vs_three_way_pairMatch`: concrete instantiation on
  `Fin 100 → Fin 365` showing pairwise independence (`IndepSet`) of distinct pair-coincidence
  events alongside failure of mutual independence (`¬ iIndepSet`) on a 3-cycle.
- `Papers.arxiv_2302_09643.witness_senate_no_collision`: exact Senate no-collision probability
  `365.descFactorial 100 / 365 ^ 100` and strict positivity on `Fin 100 → Fin 365`.
- `Papers.arxiv_2302_09643.witness_tripleMatch_positive_correlation`: overlapping triple
  coincidence probability `1 / 365 ^ 3 > 1 / 365 ^ 4` on `Fin 100 → Fin 365`.
- `Papers.arxiv_2302_09643.witness_senate_day_multiplicity_dependence`: exact rational formulas
  and strict conditional decreases `P(B^r_{b₂} | B^r_{b₁}) < P(B^r_{b₁})` for `r = 2, 3` on
  distinct days `b₁ ≠ b₂` in `Fin 365`.
- `Papers.arxiv_2302_09643.exact_tripleIncExc_fin6_fin3`: exact rational checks of
  `tripleIncExcTerm 6 3 1 = 160 / 243`, `tripleIncExcTerm 6 3 2 = 20 / 243`,
  `bonferroniLower 6 3 1 = 140 / 243`, and `ℙ(T ≥ 1) = 140 / 243` on `Fin 6 → Fin 3`.
- `Papers.arxiv_2302_09643.exact_hockingSchwetman_fin4_fin6`: exact rational checks of
  `hockingSchwetmanProb 4 6 0 = 5 / 18`, `hockingSchwetmanProb 4 6 1 = 5 / 9`,
  `hockingSchwetmanProb 4 6 2 = 5 / 72`, and their partition sum `65 / 72` on `Fin 4 → Fin 6`.
- `Papers.arxiv_2302_09643.exact_mckinney_fin4_fin6`: exact rational verification that
  `mckinneyProfileProb 4 6 3` on `(c 1 = 2, c 2 = 1)` equals `5 / 9 = hockingSchwetmanProb 4 6 1`.
- `Papers.arxiv_2302_09643.exact_tripleProb_zero_checks`: exact rational evaluations
  `τ_0(6, 3) = 103 / 243` and `τ_0(4, 6) = 49 / 54` (contrasting with
  `∑_{k=0}^2 p_k(4, 6) = 65 / 72`).
- `Papers.arxiv_2302_09643.senate_bonferroni_first_bounds_pos`,
  `Papers.arxiv_2302_09643.senate_bonferroni_bracket`: positivity and full monotone bracketing
  `v_1(100, 365) ≤ v_m(100, 365) ≤ ℙ(T ≥ 1) ≤ u_m(100, 365) ≤ u_1(100, 365)` for every `m ≥ 1`.
- `Papers.arxiv_2302_09643.senate_double_underdispersion`: strict underdispersion
  `Var(D) < 𝔼[D]` for the Senate double-birthday count on `Fin 100 → Fin 365`.
- `Papers.arxiv_2302_09643.counterexample_double_underdispersion_fin4_fin2`: boundary
  counterexample at `(n = 4, d = 2)` where `(𝔼[D])^2 = 9 / 16 < 3 / 4 = 𝔼[D(D - 1)]`, showing
  sharpness of the `(d, n) ≠ (2, 4)` side condition.
- `Papers.arxiv_2302_09643.witness_senate_hockingSchwetman_non_poisson`: proof that the Senate
  Hocking–Schwetman sequence `hockingSchwetmanProb 100 365 k` is not proportional to any Poisson
  distribution.
- `Papers.arxiv_2302_09643.witness_quadruple_match_no_triple_fin4_fin6`,
  `Papers.arxiv_2302_09643.sum_hockingSchwetmanProb_le_exactTripleProb_zero`,
  `Papers.arxiv_2302_09643.sum_hockingSchwetmanProb_eq_exactTripleProb_zero_of_le_three`,
  `Papers.arxiv_2302_09643.sum_hockingSchwetmanProb_lt_exactTripleProb_zero`: sharp comparison
  showing `∑_k p_k(n, d) = τ_0(n, d)` when `n ≤ 3` and `∑_k p_k(n, d) < τ_0(n, d)` for all
  `4 ≤ n` and `0 < d`.
- `Papers.arxiv_2302_09643.senate_exactTripleProb_zero_enclosure`: Senate (`n = 100, d = 365`)
  Bonferroni enclosure `1 - u_m(100 - 3k, 365 - k) ≤ τ_0(100 - 3k, 365 - k) ≤
  1 - v_m(100 - 3k, 365 - k)` for all `k ≤ 33` and `m ≥ 1`.

## Source correspondence

- `SenateBD.tex` (`arXiv:2302.09643v1`):
  - Section 1 (lines 89–92): `witness_senate_triple_and_double`.
  - Section 1 (lines 114–128, Equation `(1)`): `witness_pairwise_vs_three_way_pairMatch`,
    `witness_senate_no_collision`.
  - Section 1 (lines 138–153): `witness_tripleMatch_positive_correlation`,
    `witness_senate_day_multiplicity_dependence`.
  - Section 2.1 (lines 174–233): `exact_tripleIncExc_fin6_fin3`,
    `senate_bonferroni_first_bounds_pos`, `senate_bonferroni_bracket`.
  - Section 2.2 (lines 251–295): `senate_double_underdispersion`,
    `counterexample_double_underdispersion_fin4_fin2`, `exact_hockingSchwetman_fin4_fin6`,
    `witness_senate_hockingSchwetman_non_poisson`, `witness_quadruple_match_no_triple_fin4_fin6`,
    `sum_hockingSchwetmanProb_le_exactTripleProb_zero`,
    `sum_hockingSchwetmanProb_eq_exactTripleProb_zero_of_le_three`,
    `sum_hockingSchwetmanProb_lt_exactTripleProb_zero`.
  - Section 2.3 (lines 307–370): `exact_mckinney_fin4_fin6`,
    `exact_tripleProb_zero_checks`, `senate_exactTripleProb_zero_enclosure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09643

/-! ### Concrete Senate Witnesses on `Fin 100 → Fin 365` -/

section Witnesses

/-- Explicit birthday configuration on `Fin 100 → Fin 365` with one triple birthday (day `0`
shared by senators `0, 1, 2`), ten double birthdays (days `1..10` shared by pairs `{3, 4}`, ...,
`{21, 22}`), and `77` singleton birthdays (days `11..87` for senators `23..99`). -/
private def senateWitness (i : Fin 100) : Fin 365 :=
  if i.1 < 3 then ⟨0, by decide⟩
  else if i.1 < 23 then ⟨(i.1 - 1) / 2, by omega⟩
  else ⟨i.1 - 12, by omega⟩

private lemma senateWitness_fiber_zero :
    {i : Fin 100 | senateWitness i = ⟨0, by decide⟩} =
      ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} : Set (Fin 100)) := by
  ext i
  have hi := i.2
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
    senateWitness]
  split_ifs <;> dsimp only <;> omega

private lemma senateWitness_fiber_double {b : Fin 365} (hb1 : 1 ≤ b.1) (hb10 : b.1 ≤ 10) :
    {i : Fin 100 | senateWitness i = b} =
      ({⟨2 * b.1 + 1, by omega⟩, ⟨2 * b.1 + 2, by omega⟩} : Set (Fin 100)) := by
  ext i
  have hi := i.2
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
    senateWitness]
  split_ifs <;> dsimp only <;> omega

private lemma senateWitness_fiber_single {b : Fin 365} (hb11 : 11 ≤ b.1) (hb87 : b.1 ≤ 87) :
    {i : Fin 100 | senateWitness i = b} = ({⟨b.1 + 12, by omega⟩} : Set (Fin 100)) := by
  ext i
  have hi := i.2
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, senateWitness]
  split_ifs <;> dsimp only <;> omega

private lemma senateWitness_fiber_empty {b : Fin 365} (hb88 : 88 ≤ b.1) :
    {i : Fin 100 | senateWitness i = b} = ∅ := by
  ext i
  have hi := i.2
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Fin.ext_iff, senateWitness]
  split_ifs <;> dsimp only <;> omega

private lemma senateWitness_fiber_ncard (b : Fin 365) :
    {i : Fin 100 | senateWitness i = b}.ncard =
      if b.1 = 0 then 3 else if b.1 ≤ 10 then 2 else if b.1 ≤ 87 then 1 else 0 := by
  by_cases hb0 : b.1 = 0
  · have hb : b = ⟨0, by decide⟩ := Fin.ext hb0
    rw [hb, senateWitness_fiber_zero]
    simp only [↓reduceIte]
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  · by_cases hb10 : b.1 ≤ 10
    · rw [senateWitness_fiber_double (by omega) hb10,
        Set.ncard_pair (by simp [Fin.ext_iff])]
      simp [hb0, hb10]
    · by_cases hb87 : b.1 ≤ 87
      · rw [senateWitness_fiber_single (by omega) hb87]
        simp only [hb0, hb10, hb87, ↓reduceIte, Set.ncard_singleton]
      · rw [senateWitness_fiber_empty (by omega)]
        simp only [hb0, hb10, hb87, ↓reduceIte, Set.ncard_empty]

/-- Explicit birthday configuration on `Fin 100 → Fin 365` with `exactMatchCount 3 f = 1` and
`exactMatchCount 2 f = 10` (mirroring the 2018 Senate configuration in Section 1 of Durrett). -/
theorem witness_senate_triple_and_double :
    ∃ f : Fin 100 → Fin 365,
      exactMatchCount 3 f = 1 ∧ exactMatchCount 2 f = 10 ∧ 1 ≤ exactMatchCount 3 f := by
  refine ⟨senateWitness, ?_, ?_, ?_⟩
  · have h3 : exactMatchCount 3 senateWitness = 1 := by
      rw [exactMatchCount_def]
      have hset : {b : Fin 365 | {i : Fin 100 | senateWitness i = b}.ncard = 3} =
          ({⟨0, by decide⟩} : Set (Fin 365)) := by
        ext b
        rw [Set.mem_ofPred_eq, senateWitness_fiber_ncard, Set.mem_singleton_iff, Fin.ext_iff]
        split_ifs <;> simp <;> omega
      rw [hset, Set.ncard_singleton]
    exact h3
  · rw [exactMatchCount_def]
    let φ : Fin 10 → Fin 365 := fun k ↦ ⟨k.1 + 1, by omega⟩
    have hinj : Function.Injective φ := by
      intro a b hEq
      exact Fin.ext (by have := congrArg Fin.val hEq; dsimp [φ] at this; omega)
    have hset : {b : Fin 365 | {i : Fin 100 | senateWitness i = b}.ncard = 2} =
        Set.range φ := by
      ext b
      rw [Set.mem_ofPred_eq, senateWitness_fiber_ncard, Set.mem_range]
      constructor
      · intro h
        split_ifs at h with hb0 hb10 hb87 <;> simp at h
        refine ⟨⟨b.1 - 1, by omega⟩, Fin.ext ?_⟩
        dsimp [φ]; omega
      · rintro ⟨k, rfl⟩
        have hk0 : (φ k).1 ≠ 0 := by dsimp [φ]; omega
        have hk10 : (φ k).1 ≤ 10 := by dsimp [φ]; omega
        simp [hk0, hk10]
    rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have h3 : exactMatchCount 3 senateWitness = 1 := by
      rw [exactMatchCount_def]
      have hset : {b : Fin 365 | {i : Fin 100 | senateWitness i = b}.ncard = 3} =
          ({⟨0, by decide⟩} : Set (Fin 365)) := by
        ext b
        rw [Set.mem_ofPred_eq, senateWitness_fiber_ncard, Set.mem_singleton_iff, Fin.ext_iff]
        split_ifs <;> simp <;> omega
      rw [hset, Set.ncard_singleton]
    omega

/-- Concrete Senate witness (`n = 100, d = 365`) illustrating pairwise independence of distinct
pair-coincidence events together with failure of three-way mutual independence (`iIndepSet`). -/
theorem witness_pairwise_vs_three_way_pairMatch :
    IndepSet
        (pairMatchEvent (ι := Fin 100) (κ := Fin 365) ⟨0, by decide⟩ ⟨1, by decide⟩)
        (pairMatchEvent ⟨2, by decide⟩ ⟨3, by decide⟩)
        (uniformOn Set.univ) ∧
      ¬ iIndepSet
        (fun m : Fin 3 ↦
          pairMatchEvent (ι := Fin 100) (κ := Fin 365)
            (![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] m)
            (![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] (m + 1)))
        (uniformOn Set.univ) :=
  ⟨indepSet_pairMatchEvent_fin (by decide) (by decide) (by decide),
    not_iIndepSet_pairMatchEvent_triangle (by decide) (by decide) (by decide) (by simp)⟩

/-- Exact Senate no-collision probability (`SenateBD.tex`, Equation `(1)`):
`ℙ(∀ b, |f⁻¹(b)| ≤ 1) = P_{365, 100} / 365^{100} > 0` on `Fin 100 → Fin 365`. -/
theorem witness_senate_no_collision :
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} =
      ((365 : ℕ).descFactorial 100 : ℝ) / (365 : ℝ) ^ 100 ∧
    0 < (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} := by
  have heq :
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
          {f | ∀ b : Fin 365, {i : Fin 100 | f i = b}.ncard ≤ 1} =
        ((365 : ℕ).descFactorial 100 : ℝ) / (365 : ℝ) ^ 100 :=
    prob_all_fibers_le_one_fin 100 365
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < (365 : ℕ).descFactorial 100 :=
    Nat.descFactorial_pos.mpr (by decide : 100 ≤ 365)
  positivity

/-- Concrete Senate witness (`n = 100, d = 365`) showing positive correlation of overlapping
triple-coincidence events: `ℙ(A_{0,1,2} ∩ A_{1,2,3}) = 1 / 365^3 > 1 / 365^4`. -/
theorem witness_tripleMatch_positive_correlation :
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real
        (tripleMatchEvent ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ∩
          tripleMatchEvent ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) =
      1 / 365 ^ 3 ∧
    1 / (365 : ℝ) ^ 4 < 1 / 365 ^ 3 := by
  have hprob := prob_inter_tripleMatchEvent (ι := Fin 100) (κ := Fin 365)
    (i₁ := ⟨0, by decide⟩) (i₂ := ⟨1, by decide⟩) (i₃ := ⟨2, by decide⟩) (i₄ := ⟨3, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hgt := (prob_inter_tripleMatchEvent_gt_mul (ι := Fin 100) (κ := Fin 365)
    (i₁ := ⟨0, by decide⟩) (i₂ := ⟨1, by decide⟩) (i₃ := ⟨2, by decide⟩) (i₄ := ⟨3, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)).1
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hprob hgt
  exact ⟨hprob, hgt⟩

/-- Exact Senate (`n = 100, d = 365`) single-day multiplicity probabilities `P(B^r_{b₁})` and
conditional probabilities `P(B^r_{b₂} | B^r_{b₁})` for distinct days `b₁ ≠ b₂` and `r = 2, 3`,
showing strict conditional decreases `P(B^r_{b₂} | B^r_{b₁}) < P(B^r_{b₁})`. -/
theorem witness_senate_day_multiplicity_dependence {b₁ b₂ : Fin 365} (hb : b₁ ≠ b₂) :
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 2 b₁) =
      4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 100 ∧
    ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
        exactDayMatchEvent 2 b₂ | exactDayMatchEvent 2 b₁]).toReal =
      4753 * (363 : ℝ) ^ 96 / (364 : ℝ) ^ 98 ∧
    ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
        exactDayMatchEvent 2 b₂ | exactDayMatchEvent 2 b₁]).toReal <
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 2 b₁) ∧
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 3 b₁) =
      161700 * (364 : ℝ) ^ 97 / (365 : ℝ) ^ 100 ∧
    ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
        exactDayMatchEvent 3 b₂ | exactDayMatchEvent 3 b₁]).toReal =
      147440 * (363 : ℝ) ^ 94 / (364 : ℝ) ^ 97 ∧
    ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
        exactDayMatchEvent 3 b₂ | exactDayMatchEvent 3 b₁]).toReal <
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 3 b₁) := by
  have hc100_2 : ((100 : ℕ).choose 2 : ℝ) = 4950 := by
    exact_mod_cast (by decide : (100 : ℕ).choose 2 = 4950)
  have hc98_2 : ((98 : ℕ).choose 2 : ℝ) = 4753 := by
    exact_mod_cast (by decide : (98 : ℕ).choose 2 = 4753)
  have hc100_3 : ((100 : ℕ).choose 3 : ℝ) = 161700 := by
    exact_mod_cast (by decide : (100 : ℕ).choose 3 = 161700)
  have hc97_3 : ((97 : ℕ).choose 3 : ℝ) = 147440 := by
    exact_mod_cast (by decide : (97 : ℕ).choose 3 = 147440)
  have hp2 :
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 2 b₁) =
        4950 * (364 : ℝ) ^ 98 / (365 : ℝ) ^ 100 := by
    rw [prob_exactDayMatchEvent_fin b₁]
    simp only [Nat.reduceSub, Nat.cast_ofNat, hc100_2]
  have hcond2 :
      ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
          exactDayMatchEvent 2 b₂ | exactDayMatchEvent 2 b₁]).toReal =
        4753 * (363 : ℝ) ^ 96 / (364 : ℝ) ^ 98 := by
    rw [cond_prob_exactDayMatchEvent_fin (by decide) (by decide) hb]
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat, hc98_2]
  have hlt2 :
      ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
          exactDayMatchEvent 2 b₂ | exactDayMatchEvent 2 b₁]).toReal <
        (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 2 b₁) := by
    rw [hcond2, hp2]
    have hpow : ((363 : ℝ) / 364) ^ 98 ≤ ((364 : ℝ) / 365) ^ 98 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 98
    have hcoeff : (4753 : ℝ) / 363 ^ 2 < 4950 / 365 ^ 2 := by norm_num
    have h1 : (4753 : ℝ) * 363 ^ 96 / 364 ^ 98 =
        ((4753 : ℝ) / 363 ^ 2) * ((363 : ℝ) / 364) ^ 98 := by ring
    have h2 : (4950 : ℝ) * 364 ^ 98 / 365 ^ 100 =
        ((4950 : ℝ) / 365 ^ 2) * ((364 : ℝ) / 365) ^ 98 := by ring
    rw [h1, h2]
    calc
      ((4753 : ℝ) / 363 ^ 2) * ((363 : ℝ) / 364) ^ 98
        ≤ ((4753 : ℝ) / 363 ^ 2) * ((364 : ℝ) / 365) ^ 98 :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ < ((4950 : ℝ) / 365 ^ 2) * ((364 : ℝ) / 365) ^ 98 :=
          mul_lt_mul_of_pos_right hcoeff (by positivity)
  have hp3 :
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 3 b₁) =
        161700 * (364 : ℝ) ^ 97 / (365 : ℝ) ^ 100 := by
    rw [prob_exactDayMatchEvent_fin b₁]
    simp only [Nat.reduceSub, Nat.cast_ofNat, hc100_3]
  have hcond3 :
      ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
          exactDayMatchEvent 3 b₂ | exactDayMatchEvent 3 b₁]).toReal =
        147440 * (363 : ℝ) ^ 94 / (364 : ℝ) ^ 97 := by
    rw [cond_prob_exactDayMatchEvent_fin (by decide) (by decide) hb]
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat, hc97_3]
  have hlt3 :
      ((uniformOn (Set.univ : Set (Fin 100 → Fin 365)))[
          exactDayMatchEvent 3 b₂ | exactDayMatchEvent 3 b₁]).toReal <
        (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real (exactDayMatchEvent 3 b₁) := by
    rw [hcond3, hp3]
    have hpow : ((363 : ℝ) / 364) ^ 97 ≤ ((364 : ℝ) / 365) ^ 97 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 97
    have hcoeff : (147440 : ℝ) / 363 ^ 3 < 161700 / 365 ^ 3 := by norm_num
    have h1 : (147440 : ℝ) * 363 ^ 94 / 364 ^ 97 =
        ((147440 : ℝ) / 363 ^ 3) * ((363 : ℝ) / 364) ^ 97 := by ring
    have h2 : (161700 : ℝ) * 364 ^ 97 / 365 ^ 100 =
        ((161700 : ℝ) / 365 ^ 3) * ((364 : ℝ) / 365) ^ 97 := by ring
    rw [h1, h2]
    calc
      ((147440 : ℝ) / 363 ^ 3) * ((363 : ℝ) / 364) ^ 97
        ≤ ((147440 : ℝ) / 363 ^ 3) * ((364 : ℝ) / 365) ^ 97 :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ < ((161700 : ℝ) / 365 ^ 3) * ((364 : ℝ) / 365) ^ 97 :=
          mul_lt_mul_of_pos_right hcoeff (by positivity)
  exact ⟨hp2, hcond2, hlt2, hp3, hcond3, hlt3⟩

end Witnesses

/-! ### Small-Parameter Exact Rational Evaluations and Boundary Counterexamples -/

section SmallParameters

/-- Exact rational evaluation of the inclusion-exclusion terms `q_1(6, 3) = 160 / 243`,
`q_2(6, 3) = 20 / 243`, the first Bonferroni lower bound `v_1(6, 3) = 140 / 243`, and the exact
triple-birthday probability `ℙ(T ≥ 1) = 140 / 243` on `Fin 6 → Fin 3`. -/
theorem exact_tripleIncExc_fin6_fin3 :
    tripleIncExcTerm 6 3 1 = 160 / 243 ∧
    tripleIncExcTerm 6 3 2 = 20 / 243 ∧
    bonferroniLower 6 3 1 = 140 / 243 ∧
    (uniformOn (Set.univ : Set (Fin 6 → Fin 3))).real
        {f | 1 ≤ exactMatchCount 3 f} = 140 / 243 := by
  have hc63 : ((6 : ℕ).choose 3 : ℝ) = 20 := by
    exact_mod_cast (by decide : (6 : ℕ).choose 3 = 20)
  have hq1 : tripleIncExcTerm 6 3 1 = 160 / 243 := by
    rw [tripleIncExcTerm_def, Finset.prod_range_one, hc63]
    norm_num
  have hq2 : tripleIncExcTerm 6 3 2 = 20 / 243 := by
    rw [tripleIncExcTerm_def, Finset.prod_range_succ, Finset.prod_range_one, hc63]
    norm_num
  have hv1 : bonferroniLower 6 3 1 = 140 / 243 := by
    rw [bonferroniLower_def]
    have hIcc : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), hq1, hq2]
    norm_num
  have hprob :
      (uniformOn (Set.univ : Set (Fin 6 → Fin 3))).real {f | 1 ≤ exactMatchCount 3 f} =
        140 / 243 := by
    rw [prob_pos_exactMatchCount_three_eq_alternating_sum (by decide : 0 < 3)]
    simpa [bonferroniLower_def] using hv1
  exact ⟨hq1, hq2, hv1, hprob⟩

/-- Exact rational evaluation of the Hocking–Schwetman probabilities `p_0(4, 6) = 5 / 18`,
`p_1(4, 6) = 5 / 9`, `p_2(4, 6) = 5 / 72`, and their sum `65 / 72` equal to the probability
that no day has three or more people on `Fin 4 → Fin 6`. -/
theorem exact_hockingSchwetman_fin4_fin6 :
    hockingSchwetmanProb 4 6 0 = 5 / 18 ∧
    hockingSchwetmanProb 4 6 1 = 5 / 9 ∧
    hockingSchwetmanProb 4 6 2 = 5 / 72 ∧
    (uniformOn (Set.univ : Set (Fin 4 → Fin 6))).real
        {f | ∀ b : Fin 6, {i : Fin 4 | f i = b}.ncard ≤ 2} = 65 / 72 := by
  have hc42 : ((4 : ℕ).choose 2 : ℝ) = 6 := by
    exact_mod_cast (by decide : (4 : ℕ).choose 2 = 6)
  have hp0 : hockingSchwetmanProb 4 6 0 = 5 / 18 := by
    rw [hockingSchwetmanProb_zero]
    norm_num
  have hp1 : hockingSchwetmanProb 4 6 1 = 5 / 9 := by
    rw [hockingSchwetmanProb_def, Finset.prod_range_one, hc42]
    norm_num
  have hp2 : hockingSchwetmanProb 4 6 2 = 5 / 72 := by
    rw [hockingSchwetmanProb_def, Finset.prod_range_succ, Finset.prod_range_one, hc42]
    norm_num
  have hsum :
      (uniformOn (Set.univ : Set (Fin 4 → Fin 6))).real
          {f | ∀ b : Fin 6, {i : Fin 4 | f i = b}.ncard ≤ 2} = 65 / 72 := by
    rw [← sum_hockingSchwetmanProb_eq_prob_max_mult_le_two (by decide : 0 < 6)]
    rw [show 4 / 2 + 1 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hp0, hp1, hp2]
    norm_num
  exact ⟨hp0, hp1, hp2, hsum⟩

/-- Exact rational check that McKinney's occupancy-profile formula `mckinneyProfileProb 4 6 3`
evaluated at `(c 1 = 2, c 2 = 1)` equals `5 / 9 = hockingSchwetmanProb 4 6 1`. -/
theorem exact_mckinney_fin4_fin6 :
    mckinneyProfileProb 4 6 3 (fun i ↦ if i = 1 then 2 else if i = 2 then 1 else 0) = 5 / 9 ∧
    mckinneyProfileProb 4 6 3 (fun i ↦ if i = 1 then 2 else if i = 2 then 1 else 0) =
      hockingSchwetmanProb 4 6 1 := by
  have hmck :
      mckinneyProfileProb 4 6 3 (fun i ↦ if i = 1 then 2 else if i = 2 then 1 else 0) = 5 / 9 := by
    rw [mckinneyProfileProb_def]
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco, Finset.prod_pair (by decide), Finset.sum_pair (by decide)]
    norm_num
  exact ⟨hmck, hmck.trans exact_hockingSchwetman_fin4_fin6.2.1.symm⟩

/-- Exact rational evaluations of `τ_0(6, 3) = 103 / 243` and `τ_0(4, 6) = 49 / 54`, showing
explicitly that `τ_0(4, 6) ≠ ∑_{k=0}^2 p_k(4, 6) = 65 / 72`. -/
theorem exact_tripleProb_zero_checks :
    exactTripleProb 6 3 0 = 103 / 243 ∧
    exactTripleProb 4 6 0 = 49 / 54 ∧
    exactTripleProb 4 6 0 ≠ ∑ k ∈ Finset.range 3, hockingSchwetmanProb 4 6 k := by
  have h63 : exactTripleProb 6 3 0 = 103 / 243 := by
    rw [exactTripleProb_zero_eq_one_sub_prob_pos (by decide : 0 < 3),
      exact_tripleIncExc_fin6_fin3.2.2.2]
    norm_num
  have h46 : exactTripleProb 4 6 0 = 49 / 54 := by
    rw [exactTripleProb_zero_eq_one_sub_prob_pos (by decide : 0 < 6),
      prob_pos_exactMatchCount_three_eq_alternating_sum (by decide : 0 < 6)]
    simp [tripleIncExcTerm_def]
    norm_num
  have hne : exactTripleProb 4 6 0 ≠ ∑ k ∈ Finset.range 3, hockingSchwetmanProb 4 6 k := by
    rw [h46, show (3 : ℕ) = 4 / 2 + 1 by decide,
      sum_hockingSchwetmanProb_eq_prob_max_mult_le_two (by decide : 0 < 6),
      exact_hockingSchwetman_fin4_fin6.2.2.2]
    norm_num
  exact ⟨h63, h46, hne⟩

/-- Boundary counterexample at `(n = 4, d = 2)`:
`(𝔼[D])^2 = (3 / 4)^2 < 3 / 4 = 𝔼[D(D - 1)]`, demonstrating sharpness of `(d, n) ≠ (2, 4)` in
`integral_exactMatchCount_two_mul_sub_one_lt_sq`. -/
theorem counterexample_double_underdispersion_fin4_fin2 :
    (∫ f : Fin 4 → Fin 2, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ)) ^ 2 <
      ∫ f : Fin 4 → Fin 2,
        (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ) := by
  have hc42 : ((4 : ℕ).choose 2 : ℝ) = 6 := by
    exact_mod_cast (by decide : (4 : ℕ).choose 2 = 6)
  have hc22 : ((2 : ℕ).choose 2 : ℝ) = 1 := by
    exact_mod_cast (by decide : (2 : ℕ).choose 2 = 1)
  have hED :
      ∫ f : Fin 4 → Fin 2, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ) = 3 / 4 := by
    rw [integral_exactMatchCount_two (by decide : 0 < 2)]
    simp only [Nat.reduceSub, Nat.cast_ofNat, hc42]
    norm_num
  have hED2 :
      ∫ f : Fin 4 → Fin 2,
          (exactMatchCount 2 f : ℝ) * ((exactMatchCount 2 f : ℝ) - 1) ∂(uniformOn Set.univ) =
        3 / 4 := by
    rw [integral_exactMatchCount_two_mul_sub_one (by decide : 0 < 2)]
    simp only [Nat.reduceSub, Nat.cast_ofNat, hc42, hc22]
    norm_num
  rw [hED, hED2]
  norm_num

/-- Concrete witness `fun _ ↦ 0` on `Fin 4 → Fin 6` with `exactMatchCount 3 f = 0` and a quadruple
match, showing why `∑_k p_k = P(∀ b, |f⁻¹(b)| ≤ 2)` differs from `P(T = 0)` for `n ≥ 4`
(`SenateBD.tex`, lines 289–292). -/
theorem witness_quadruple_match_no_triple_fin4_fin6 :
    ∃ f : Fin 4 → Fin 6,
      exactMatchCount 3 f = 0 ∧ ¬ (∀ b : Fin 6, {i : Fin 4 | f i = b}.ncard ≤ 2) := by
  refine ⟨fun _ ↦ 0, ?_, ?_⟩
  · rw [exactMatchCount_eq_filter_card]
    decide
  · intro h
    have h0 := h 0
    have huniv : {i : Fin 4 | (fun _ : Fin 4 ↦ (0 : Fin 6)) i = 0} = Set.univ := by
      ext i; simp
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h0
    omega

end SmallParameters

/-! ### Senate `(n = 100, d = 365)` Structural Guarantees -/

section SenateGuarantees

private lemma senate_choose_step_le {k : ℕ} (hk : 2 ≤ k) :
    (100 - 3 * k).choose 3 ≤ (k + 1) * (365 - k) ^ 2 := by
  by_cases hk34 : 34 ≤ k
  · have hzero : 100 - 3 * k = 0 := by omega
    rw [hzero]
    simp
  · have h1 : (100 - 3 * k).choose 3 ≤ (94 : ℕ).choose 3 :=
      Nat.choose_le_choose 3 (by omega)
    have h2 : (94 : ℕ).choose 3 ≤ 3 * 332 ^ 2 := by decide
    have h3 : 3 * 332 ^ 2 ≤ (k + 1) * (365 - k) ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    exact h1.trans (h2.trans h3)

/-- Positivity and strict separation `0 < v_1(100, 365) < u_1(100, 365)` of the first Bonferroni
lower and upper bounds for the Senate (`n = 100, d = 365`). -/
theorem senate_bonferroni_first_bounds_pos :
    0 < bonferroniLower 100 365 1 ∧
    bonferroniLower 100 365 1 < bonferroniUpper 100 365 1 := by
  have hq1_def : tripleIncExcTerm 100 365 1 =
      ((100 : ℕ).choose 3 : ℝ) * ((365 : ℝ) * (364 : ℝ) ^ 97 / (365 : ℝ) ^ 100) := by
    rw [tripleIncExcTerm_def, Finset.prod_range_one]
    norm_num
  have hq2_def : tripleIncExcTerm 100 365 2 =
      (1 / 2 : ℝ) * ((100 : ℕ).choose 3 : ℝ) * ((97 : ℕ).choose 3 : ℝ) *
        ((365 : ℝ) * (364 : ℝ) * (363 : ℝ) ^ 94 / (365 : ℝ) ^ 100) := by
    rw [tripleIncExcTerm_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
    ring
  have hq2_pos : 0 < tripleIncExcTerm 100 365 2 := by
    rw [hq2_def]
    have hc1 : (0 : ℝ) < ((100 : ℕ).choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by decide)
    have hc2 : (0 : ℝ) < ((97 : ℕ).choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by decide)
    positivity
  have hq2_lt_q1 : tripleIncExcTerm 100 365 2 < tripleIncExcTerm 100 365 1 := by
    rw [hq1_def, hq2_def]
    have hc1 : (0 : ℝ) < ((100 : ℕ).choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by decide)
    have hpow94 : (363 : ℝ) ^ 94 ≤ (364 : ℝ) ^ 94 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 94
    have hpow97 : (364 : ℝ) ^ 97 = (364 : ℝ) ^ 3 * (364 : ℝ) ^ 94 := by
      rw [← pow_add]
    have hcoeff : (1 / 2 : ℝ) * ((97 : ℕ).choose 3 : ℝ) * (364 : ℝ) < (364 : ℝ) ^ 3 := by
      have hnat : (97 : ℕ).choose 3 < 2 * 364 ^ 2 := by decide
      have hreal : ((97 : ℕ).choose 3 : ℝ) < 2 * (364 : ℝ) ^ 2 := by exact_mod_cast hnat
      nlinarith
    have hnum :
        (1 / 2 : ℝ) * ((100 : ℕ).choose 3 : ℝ) * ((97 : ℕ).choose 3 : ℝ) *
            ((365 : ℝ) * (364 : ℝ) * (363 : ℝ) ^ 94) <
          ((100 : ℕ).choose 3 : ℝ) * ((365 : ℝ) * (364 : ℝ) ^ 97) := by
      calc
        (1 / 2 : ℝ) * ((100 : ℕ).choose 3 : ℝ) * ((97 : ℕ).choose 3 : ℝ) *
            ((365 : ℝ) * (364 : ℝ) * (363 : ℝ) ^ 94)
          ≤ (1 / 2 : ℝ) * ((100 : ℕ).choose 3 : ℝ) * ((97 : ℕ).choose 3 : ℝ) *
              ((365 : ℝ) * (364 : ℝ) * (364 : ℝ) ^ 94) := by gcongr
        _ = ((100 : ℕ).choose 3 : ℝ) * (365 : ℝ) * (364 : ℝ) ^ 94 *
              ((1 / 2 : ℝ) * ((97 : ℕ).choose 3 : ℝ) * (364 : ℝ)) := by ring
        _ < ((100 : ℕ).choose 3 : ℝ) * (365 : ℝ) * (364 : ℝ) ^ 94 * ((364 : ℝ) ^ 3) := by
              gcongr
        _ = ((100 : ℕ).choose 3 : ℝ) * ((365 : ℝ) * (364 : ℝ) ^ 97) := by
              rw [hpow97]; ring
    have hden : (0 : ℝ) < (365 : ℝ) ^ 100 := by positivity
    have hdiv :
        ((1 / 2 : ℝ) * ((100 : ℕ).choose 3 : ℝ) * ((97 : ℕ).choose 3 : ℝ) *
            ((365 : ℝ) * (364 : ℝ) * (363 : ℝ) ^ 94)) / (365 : ℝ) ^ 100 <
          (((100 : ℕ).choose 3 : ℝ) * ((365 : ℝ) * (364 : ℝ) ^ 97)) / (365 : ℝ) ^ 100 :=
      div_lt_div_of_pos_right hnum hden
    convert hdiv using 1 <;> ring
  have hv1 : bonferroniLower 100 365 1 =
      tripleIncExcTerm 100 365 1 - tripleIncExcTerm 100 365 2 := by
    rw [bonferroniLower_def]
    have hIcc : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    ring
  rw [hv1, bonferroniUpper_one]
  exact ⟨sub_pos.mpr hq2_lt_q1, sub_lt_self _ hq2_pos⟩

/-- Full monotone Bonferroni bracketing for the Senate (`n = 100, d = 365`) at every order `m ≥ 1`:
`v_1(100, 365) ≤ v_m(100, 365) ≤ ℙ(T ≥ 1) ≤ u_m(100, 365) ≤ u_1(100, 365)`. -/
theorem senate_bonferroni_bracket {m : ℕ} (hm : 1 ≤ m) :
    bonferroniLower 100 365 1 ≤ bonferroniLower 100 365 m ∧
    bonferroniLower 100 365 m ≤
      (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real {f | 1 ≤ exactMatchCount 3 f} ∧
    (uniformOn (Set.univ : Set (Fin 100 → Fin 365))).real {f | 1 ≤ exactMatchCount 3 f} ≤
      bonferroniUpper 100 365 m ∧
    bonferroniUpper 100 365 m ≤ bonferroniUpper 100 365 1 := by
  have hlow_mono : ∀ k : ℕ, 1 ≤ k → bonferroniLower 100 365 1 ≤ bonferroniLower 100 365 k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact ih.trans (bonferroniLower_mono (senate_choose_step_le (by omega)))
  have hupp_anti : ∀ k : ℕ, 1 ≤ k → bonferroniUpper 100 365 k ≤ bonferroniUpper 100 365 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact (bonferroniUpper_anti hk (senate_choose_step_le (by omega))).trans ih
  exact ⟨hlow_mono m hm,
    bonferroniLower_le_prob_pos_exactMatchCount_three (by decide : 0 < 365) m,
    prob_pos_exactMatchCount_three_le_bonferroniUpper (by decide : 0 < 365) hm,
    hupp_anti m hm⟩

/-- Strict underdispersion of the Senate (`n = 100, d = 365`) double-birthday count:
`Var(D) < 𝔼[D]` on `Fin 100 → Fin 365`. -/
theorem senate_double_underdispersion :
    variance (fun f : Fin 100 → Fin 365 ↦ (exactMatchCount 2 f : ℝ)) (uniformOn Set.univ) <
      ∫ f : Fin 100 → Fin 365, (exactMatchCount 2 f : ℝ) ∂(uniformOn Set.univ) :=
  variance_exactMatchCount_two_lt_integral (by decide : 2 ≤ 365) (by decide : 4 ≤ 100)
    (Or.inl (by decide))

/-- Non-Poissonianity of the Senate (`n = 100, d = 365`) Hocking–Schwetman distribution:
`hockingSchwetmanProb 100 365` is not proportional to any Poisson distribution. -/
theorem witness_senate_hockingSchwetman_non_poisson :
    ¬ ∃ (α lam : ℝ), 0 < α ∧
      ∀ k ≤ 2,
        hockingSchwetmanProb 100 365 k = α * Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) :=
  not_proportional_poisson_hockingSchwetmanProb (by decide : 4 ≤ 100) (by decide : 100 ≤ 365)

/-- Senate (`n = 100, d = 365`) Bonferroni enclosure for the zero-triple residual probability:
for every `k ≤ 33` and `m ≥ 1`,
`1 - u_m(100 - 3k, 365 - k) ≤ τ_0(100 - 3k, 365 - k) ≤ 1 - v_m(100 - 3k, 365 - k)`. -/
theorem senate_exactTripleProb_zero_enclosure :
    ∀ k ≤ 33, ∀ m ≥ 1,
      1 - bonferroniUpper (100 - 3 * k) (365 - k) m ≤
        exactTripleProb (100 - 3 * k) (365 - k) 0 ∧
      exactTripleProb (100 - 3 * k) (365 - k) 0 ≤
        1 - bonferroniLower (100 - 3 * k) (365 - k) m := by
  intro k hk m hm
  have hdk : 0 < 365 - k := by omega
  have hτ0 : exactTripleProb (100 - 3 * k) (365 - k) 0 =
      1 - (uniformOn (Set.univ : Set (Fin (100 - 3 * k) → Fin (365 - k)))).real
        {f | 1 ≤ exactMatchCount 3 f} :=
    exactTripleProb_zero_eq_one_sub_prob_pos hdk
  have hlow : bonferroniLower (100 - 3 * k) (365 - k) m ≤
      (uniformOn (Set.univ : Set (Fin (100 - 3 * k) → Fin (365 - k)))).real
        {f | 1 ≤ exactMatchCount 3 f} :=
    bonferroniLower_le_prob_pos_exactMatchCount_three hdk m
  have hupp : (uniformOn (Set.univ : Set (Fin (100 - 3 * k) → Fin (365 - k)))).real
        {f | 1 ≤ exactMatchCount 3 f} ≤
      bonferroniUpper (100 - 3 * k) (365 - k) m :=
    prob_pos_exactMatchCount_three_le_bonferroniUpper hdk hm
  rw [hτ0]
  exact ⟨by linarith, by linarith⟩

end SenateGuarantees

/-! ### Sharp Comparison Between `∑ p_k(n, d)` and `τ_0(n, d)` -/

section HockingSchwetmanVsNoTriple

private lemma exactMatchCount_three_eq_zero_of_le_two {n d : ℕ} {f : Fin n → Fin d}
    (hf : ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2) :
    exactMatchCount 3 f = 0 := by
  rw [exactMatchCount_def]
  have hempty : {b : Fin d | {i : Fin n | f i = b}.ncard = 3} = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hle := hf b
    omega
  rw [hempty, Set.ncard_empty]

/-- Every configuration with all birthday fiber sizes at most `2` has zero exact triple
birthdays, so `∑_{k=0}^{⌊n/2⌋} p_k(n, d) ≤ τ_0(n, d)` for all `0 < d`. -/
theorem sum_hockingSchwetmanProb_le_exactTripleProb_zero {n d : ℕ} (hd : 0 < d) :
    ∑ k ∈ Finset.range (n / 2 + 1), hockingSchwetmanProb n d k ≤ exactTripleProb n d 0 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [sum_hockingSchwetmanProb_eq_prob_max_mult_le_two hd, exactTripleProb_def]
  refine measureReal_mono ?_
  intro f hf
  simp only [Set.mem_ofPred_eq] at hf ⊢
  exact exactMatchCount_three_eq_zero_of_le_two hf

/-- For `n ≤ 3` and `0 < d`, no day can have multiplicity `≥ 4`, so `∑_{k=0}^{⌊n/2⌋} p_k(n, d)`
equals `τ_0(n, d)`. -/
theorem sum_hockingSchwetmanProb_eq_exactTripleProb_zero_of_le_three {n d : ℕ}
    (hd : 0 < d) (hn : n ≤ 3) :
    ∑ k ∈ Finset.range (n / 2 + 1), hockingSchwetmanProb n d k = exactTripleProb n d 0 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [sum_hockingSchwetmanProb_eq_prob_max_mult_le_two hd, exactTripleProb_def]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hf
    exact exactMatchCount_three_eq_zero_of_le_two hf
  · intro hf b
    have hle3 : {i : Fin n | f i = b}.ncard ≤ 3 := by
      calc
        {i : Fin n | f i = b}.ncard ≤ (Set.univ : Set (Fin n)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        _ ≤ 3 := hn
    have hne3 : {i : Fin n | f i = b}.ncard ≠ 3 := by
      intro h3
      have hpos : 0 < exactMatchCount 3 f := by
        rw [exactMatchCount_def]
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, h3⟩
      omega
    omega

/-- For all `4 ≤ n` and `0 < d`, quadruple (or higher) coincidences have zero exact triple
birthdays, making `∑_{k=0}^{⌊n/2⌋} p_k(n, d) < τ_0(n, d)` strictly smaller than `P(T = 0)`
(`SenateBD.tex`, Section 2.2, lines 289–295). -/
theorem sum_hockingSchwetmanProb_lt_exactTripleProb_zero {n d : ℕ} (hd : 0 < d) (hn : 4 ≤ n) :
    ∑ k ∈ Finset.range (n / 2 + 1), hockingSchwetmanProb n d k < exactTripleProb n d 0 := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [sum_hockingSchwetmanProb_eq_prob_max_mult_le_two hd, exactTripleProb_def]
  let A : Set (Fin n → Fin d) := {f | ∀ b : Fin d, {i : Fin n | f i = b}.ncard ≤ 2}
  let B : Set (Fin n → Fin d) := {f | exactMatchCount 3 f = 0}
  have hsub : A ⊆ B := by
    intro f hf
    simp only [A, B, Set.mem_ofPred_eq] at hf ⊢
    exact exactMatchCount_three_eq_zero_of_le_two hf
  let f₀ : Fin n → Fin d := fun _ ↦ ⟨0, hd⟩
  have hf₀_mem : f₀ ∈ B := by
    simp only [B, Set.mem_ofPred_eq, exactMatchCount_def]
    have hempty : {b : Fin d | {i : Fin n | f₀ i = b}.ncard = 3} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      by_cases hb : b = ⟨0, hd⟩
      · subst hb
        have huniv : {i : Fin n | f₀ i = ⟨0, hd⟩} = Set.univ := by ext i; simp [f₀]
        rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        omega
      · have hnone : {i : Fin n | f₀ i = b} = ∅ := by
          ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, f₀]
          exact fun h ↦ hb h.symm
        rw [hnone, Set.ncard_empty]
        omega
    rw [hempty, Set.ncard_empty]
  have hf₀_not : f₀ ∉ A := by
    intro hmem
    have hle := hmem ⟨0, hd⟩
    have huniv : {i : Fin n | f₀ i = ⟨0, hd⟩} = Set.univ := by ext i; simp [f₀]
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    omega
  have hssub : A ⊂ B := Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hf₀_not (hEq ▸ hf₀_mem)⟩
  have hncard_lt : A.ncard < B.ncard := Set.ncard_lt_ncard hssub (Set.toFinite B)
  have hreal_eq : ∀ S : Set (Fin n → Fin d),
      (uniformOn (Set.univ : Set (Fin n → Fin d))).real S =
        (S.ncard : ℝ) / ((d ^ n : ℕ) : ℝ) := by
    intro S
    rw [measureReal_def, TauCeti.Probability.uniformOn_toReal]
    have hinter : {f : Fin n → Fin d // f ∈ Set.univ ∩ S} ≃ {f : Fin n → Fin d // f ∈ S} :=
      Equiv.subtypeEquivRight (fun f ↦ by simp)
    have huniv : Nat.card {f : Fin n → Fin d // f ∈ (Set.univ : Set (Fin n → Fin d))} = d ^ n := by
      rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_fun,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
    rw [Nat.card_congr hinter, Nat.card_coe_set_eq, huniv]
  rw [hreal_eq A, hreal_eq B]
  have hden : (0 : ℝ) < ((d ^ n : ℕ) : ℝ) := by positivity
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hncard_lt) hden

end HockingSchwetmanVsNoTriple

end Papers.arxiv_2302_09643
