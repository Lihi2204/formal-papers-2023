module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Kolumbus, Menahem Levy, Noam Nisan,
   "Asynchronous Proportional Response Dynamics in Markets with Adversarial Scheduling",
   arXiv:2307.04108 (v2), https://arxiv.org/abs/2307.04108. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04108.GenericConvergence

import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples and Non-Degenerate Generic Market Witnesses

This module provides two verification components for Kolumbus, Levy, and Nisan
(`arXiv:2307.04108v2`) under standard Lean axioms:

1. **Counterexamples to the equality clause and multi-player proof step of
   `\label{lemma:kl_div_bids}`**:
   - In a normalized `2 × 3` linear Fisher market (`klCounterexampleMarket`) with strictly positive
     valuations (`a_{ij} > 0` for all `i, j`), `totalBudget = 1`, singleton subset `v = {0}`, and
     two distinct feasible interior-supported profiles `klCounterexampleBid₁`,
     `klCounterexampleBid₂` (`b_0 ≠ b'_0`, `0 < b_{0j}`, `0 < b'_{0j}` for all `j`), we prove
     `InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') = bidKLDiv {0} b b'`
     (`klCounterexample_singleton_disproof`), refuting the unconditional equality claim ("with
     equality only when $b_v = b'_v$") of `\label{lemma:kl_div_bids}`.
   - On the `2 × 2` market `genericWitnessMarket` (`v = univ`, `|v| = 2`), two strictly positive
     column-proportional profiles (`klMultiPlayerBid₁`, `klMultiPlayerBid₂`) satisfy
     `0 < bidKLDiv univ b b' = InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') <`
     `2 * InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b')`
     (`klCounterexample_multiPlayer_ineq_disproof`), refuting both the `|v| = 2` equality clause and
     the intermediate step `|v| D(p ‖ p') ≤ ∑_{i ∈ v} D(b_i ‖ b'_i)` in Appendix C (`L849`).
2. **Concrete non-degenerate generic `2 × 2` market joint non-vacuity witness
   (`genericWitnessMarket`)**:
   - Budgets `(1/2, 1/2)` (`totalBudget = 1`) and strictly positive valuations `[[2/13, 11/13],
     [3/10, 7/10]]`, proved generic (`isGeneric_genericWitnessMarket`) with explicit closed-form
     unique equilibrium (`![![0, 1/2], ![15/44, 7/44]]`) and prices (`![15/44, 29/44]`).
   - Jointly inhabits all hypotheses of the paper's headline convergence theorems (`IsGeneric`,
     strictly positive normalized valuations, `totalBudget = 1`, interior initial bids, and
     adversarial `2`-live round-robin schedule) and specializes asynchronous PRD, sequential
     best-response, and single-player PRD convergence on this concrete market.

## Source correspondence

- `\label{lemma:kl_div_bids}` (counterexamples): `klCounterexampleMarket`, `klCounterexampleBid₁`,
  `klCounterexampleBid₂`, `klCounterexample_singleton_disproof`, `klMultiPlayerBid₁`,
  `klMultiPlayerBid₂`, `klCounterexample_multiPlayer_ineq_disproof`.
- `\label{def:generic}`, `\label{prop:prd_to_br}` (joint non-vacuity witnesses):
  `genericWitnessMarket`, `isGeneric_genericWitnessMarket`, `genericWitnessEqBid`,
  `uniqueEquilibriumBid_genericWitnessMarket`, `equilibriumPrice_genericWitnessMarket`,
  `genericWitnessSchedule`, `isTLive_genericWitnessSchedule`, `genericWitnessInitBid`,
  `genericWitness_prd_converges`, `genericWitness_br_converges`,
  `genericWitness_singlePlayer_prd_converges`.

## Formalization Notes

Documents and proves the compiling counterexamples referenced in `README.md#formalization-notes`
for `\label{lemma:kl_div_bids}`.
-/

public section

namespace Papers.arxiv_2307_04108

open Finset Filter
open scoped Topology

/-! ### 1. Counterexamples for `\label{lemma:kl_div_bids}` (`README.md#formalization-notes`) -/

section KLCounterexamples

/-- Normalized `2 × 3` linear Fisher market with budgets `(1/2, 1/2)` and uniform strictly positive
valuations `a_{ij} = 1/3`. -/
noncomputable def klCounterexampleMarket : LinearFisherMarket (Fin 2) (Fin 3) where
  budget := fun _ ↦ 1 / 2
  val := fun _ _ ↦ 1 / 3
  budget_pos := fun _ ↦ by norm_num
  val_nonneg := fun _ _ ↦ by norm_num
  val_sum_eq_one := fun _ ↦ by norm_num [Fin.sum_univ_three]
  good_desired := fun _ ↦ ⟨0, by norm_num⟩

/-- First interior-supported feasible bid profile in `klCounterexampleMarket`: player `0` bids
`(1/8, 1/8, 1/4)` (strictly positive on all 3 goods) and player `1` bids `(0, 0, 1/2)`. -/
noncomputable def klCounterexampleBid₁ : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 1 / 8
  | 0, 1 => 1 / 8
  | 0, 2 => 1 / 4
  | 1, 0 => 0
  | 1, 1 => 0
  | 1, 2 => 1 / 2

/-- Second interior-supported feasible bid profile in `klCounterexampleMarket`: player `0` bids
`(1/16, 3/16, 1/4)` (strictly positive on all 3 goods) and player `1` bids `(0, 0, 1/2)`. -/
noncomputable def klCounterexampleBid₂ : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 1 / 16
  | 0, 1 => 3 / 16
  | 0, 2 => 1 / 4
  | 1, 0 => 0
  | 1, 1 => 0
  | 1, 2 => 1 / 2

/-- Singleton counterexample to unconditional strictness of price-to-bid KL contraction: in the
normalized (`totalBudget = 1`), strictly positive valuation (`∀ i j, 0 < val i j`) market
`klCounterexampleMarket`, for `v = {0}`, `klCounterexampleBid₁` and `klCounterexampleBid₂` lie in
`effectiveBidProfileSet` (and `bidProfileSet`), agree outside `v`, have strictly positive bids for
every buyer in `v` on every good, satisfy `b 0 ≠ b' 0`, and yet satisfy
`InformationTheory.discreteKLDiv (marketPrice b) (marketPrice b') = bidKLDiv {0} b b'`. -/
theorem klCounterexample_singleton_disproof :
    totalBudget klCounterexampleMarket = 1 ∧
    (∀ i j, 0 < klCounterexampleMarket.val i j) ∧
    klCounterexampleBid₁ ∈ effectiveBidProfileSet klCounterexampleMarket ∧
    klCounterexampleBid₂ ∈ effectiveBidProfileSet klCounterexampleMarket ∧
    (∀ i ∉ ({0} : Finset (Fin 2)), klCounterexampleBid₁ i = klCounterexampleBid₂ i) ∧
    (∀ j, 0 < klCounterexampleBid₁ 0 j ∧ 0 < klCounterexampleBid₂ 0 j) ∧
    klCounterexampleBid₁ 0 ≠ klCounterexampleBid₂ 0 ∧
    InformationTheory.discreteKLDiv (marketPrice klCounterexampleBid₁)
        (marketPrice klCounterexampleBid₂) =
      bidKLDiv {0} klCounterexampleBid₁ klCounterexampleBid₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [totalBudget_def, klCounterexampleMarket, Fin.sum_univ_two]
  · intro _ _; norm_num [klCounterexampleMarket]
  · rw [mem_effectiveBidProfileSet_iff]; intro i; fin_cases i
    · rw [mem_effectiveBidSet_iff]
      refine ⟨fun j ↦ by fin_cases j <;> norm_num [klCounterexampleBid₁],
        by norm_num [Fin.sum_univ_three, klCounterexampleBid₁, klCounterexampleMarket],
        fun j hj ↦ by exfalso; norm_num [klCounterexampleMarket] at hj⟩
    · rw [mem_effectiveBidSet_iff]
      refine ⟨fun j ↦ by fin_cases j <;> norm_num [klCounterexampleBid₁],
        by norm_num [Fin.sum_univ_three, klCounterexampleBid₁, klCounterexampleMarket],
        fun j hj ↦ by exfalso; norm_num [klCounterexampleMarket] at hj⟩
  · rw [mem_effectiveBidProfileSet_iff]; intro i; fin_cases i
    · rw [mem_effectiveBidSet_iff]
      refine ⟨fun j ↦ by fin_cases j <;> norm_num [klCounterexampleBid₂],
        by norm_num [Fin.sum_univ_three, klCounterexampleBid₂, klCounterexampleMarket],
        fun j hj ↦ by exfalso; norm_num [klCounterexampleMarket] at hj⟩
    · rw [mem_effectiveBidSet_iff]
      refine ⟨fun j ↦ by fin_cases j <;> norm_num [klCounterexampleBid₂],
        by norm_num [Fin.sum_univ_three, klCounterexampleBid₂, klCounterexampleMarket],
        fun j hj ↦ by exfalso; norm_num [klCounterexampleMarket] at hj⟩
  · intro i hi; fin_cases i
    · exact absurd (Finset.mem_singleton_self 0) hi
    · ext j; fin_cases j <;> rfl
  · intro j; fin_cases j <;> norm_num [klCounterexampleBid₁, klCounterexampleBid₂]
  · intro heq
    have h0 := congrFun heq 0
    norm_num [klCounterexampleBid₁, klCounterexampleBid₂] at h0
  · simp [InformationTheory.discreteKLDiv_eq_sum, bidKLDiv_def, marketPrice_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, klCounterexampleBid₁, klCounterexampleBid₂]

/-! ### 2. Concrete Generic `2 × 2` Market and Joint Non-Vacuity Witnesses -/

/-- Non-degenerate generic `2 × 2` linear Fisher market with budgets `(1/2, 1/2)` and strictly
positive valuations `[[2/13, 11/13], [3/10, 7/10]]`. -/
noncomputable def genericWitnessMarket : LinearFisherMarket (Fin 2) (Fin 2) where
  budget := fun _ ↦ 1 / 2
  val
    | 0, 0 => 2 / 13
    | 0, 1 => 11 / 13
    | 1, 0 => 3 / 10
    | 1, 1 => 7 / 10
  budget_pos := fun _ ↦ by norm_num
  val_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  val_sum_eq_one := fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two]
  good_desired := fun j ↦ ⟨0, by fin_cases j <;> norm_num⟩

/-- `genericWitnessMarket` has normalized total budget `totalBudget = 1` and strictly positive
valuations on all buyer-good pairs. -/
theorem genericWitnessMarket_normalized_and_pos :
    totalBudget genericWitnessMarket = 1 ∧ ∀ i j, 0 < genericWitnessMarket.val i j := by
  refine ⟨by norm_num [totalBudget_def, genericWitnessMarket, Fin.sum_univ_two], ?_⟩
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [genericWitnessMarket]

private def prodFin2EquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
  right_inv := fun k ↦ by fin_cases k <;> rfl

private def witnessNum : Fin 4 → ℕ
  | 0 => 2
  | 1 => 11
  | 2 => 3
  | 3 => 7

private def witnessDen : Fin 4 → ℕ
  | 0 => 13
  | 1 => 13
  | 2 => 10
  | 3 => 10

private lemma genericWitnessMarket_val_eq_div (p : Fin 2 × Fin 2) :
    genericWitnessMarket.val p.1 p.2 =
      (witnessNum (prodFin2EquivFin4 p) : ℝ) / (witnessDen (prodFin2EquivFin4 p) : ℝ) := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [genericWitnessMarket, prodFin2EquivFin4, witnessNum, witnessDen]

private lemma witnessDen_pos (k : Fin 4) : 0 < witnessDen k := by
  fin_cases k <;> decide

private lemma witness_cross_prod_inj :
    ∀ b₁ b₂ : Fin 4 → Bool,
      (∏ k : Fin 4, if b₁ k then witnessNum k else 1) *
          (∏ k : Fin 4, if b₂ k then witnessDen k else 1) =
        (∏ k : Fin 4, if b₂ k then witnessNum k else 1) *
          (∏ k : Fin 4, if b₁ k then witnessDen k else 1) →
      b₁ = b₂ := by
  decide

/-- `genericWitnessMarket` satisfies `IsGeneric` (none of the 15 nonempty subsets of its four
valuations have equal products). -/
theorem isGeneric_genericWitnessMarket : IsGeneric genericWitnessMarket := by
  classical
  rw [isGeneric_def]
  intro K K' _ _ hne _ _ hprod
  let s₁ : Finset (Fin 4) := K.map prodFin2EquivFin4.toEmbedding
  let s₂ : Finset (Fin 4) := K'.map prodFin2EquivFin4.toEmbedding
  have hmap_prod : ∀ S : Finset (Fin 2 × Fin 2),
      ∏ p ∈ S, genericWitnessMarket.val p.1 p.2 =
        ((∏ k : Fin 4, if k ∈ S.map prodFin2EquivFin4.toEmbedding then witnessNum k else 1 : ℕ) :
          ℝ) /
          ((∏ k : Fin 4,
            if k ∈ S.map prodFin2EquivFin4.toEmbedding then witnessDen k else 1 : ℕ) : ℝ) := by
    intro S
    have h1 : ∏ p ∈ S, genericWitnessMarket.val p.1 p.2 =
        ∏ k ∈ S.map prodFin2EquivFin4.toEmbedding, ((witnessNum k : ℝ) / (witnessDen k : ℝ)) := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun p _ ↦ genericWitnessMarket_val_eq_div p
    rw [h1, Finset.prod_div_distrib, ← Finset.prod_filter (p := (· ∈ S.map _)),
      ← Finset.prod_filter (p := (· ∈ S.map _))]
    have hsub : Finset.univ.filter (· ∈ S.map prodFin2EquivFin4.toEmbedding) =
        S.map prodFin2EquivFin4.toEmbedding := by ext k; simp
    rw [hsub]; norm_cast
  have hd₁ : ((∏ k : Fin 4, if k ∈ s₁ then witnessDen k else 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun k _ ↦ by split_ifs <;> [exact witnessDen_pos k; decide]).ne'
  have hd₂ : ((∏ k : Fin 4, if k ∈ s₂ then witnessDen k else 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun k _ ↦ by split_ifs <;> [exact witnessDen_pos k; decide]).ne'
  rw [hmap_prod K, hmap_prod K', div_eq_div_iff hd₁ hd₂] at hprod
  have hnat : (∏ k : Fin 4, if decide (k ∈ s₁) then witnessNum k else 1) *
        (∏ k : Fin 4, if decide (k ∈ s₂) then witnessDen k else 1) =
      (∏ k : Fin 4, if decide (k ∈ s₂) then witnessNum k else 1) *
        (∏ k : Fin 4, if decide (k ∈ s₁) then witnessDen k else 1) := by
    simp only [decide_eq_true_eq]
    exact_mod_cast hprod
  have hb_eq := witness_cross_prod_inj (fun k ↦ decide (k ∈ s₁)) (fun k ↦ decide (k ∈ s₂)) hnat
  apply hne
  ext p
  have hk := congrFun hb_eq (prodFin2EquivFin4 p)
  simpa [s₁, s₂] using hk

/-- Closed-form unique market equilibrium bid profile of `genericWitnessMarket`:
buyer `0` spends all `1/2` on good `1`, and buyer `1` bids `(3/10, 1/5)`. -/
noncomputable def genericWitnessEqBid : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 0
  | 0, 1 => 1 / 2
  | 1, 0 => 3 / 10
  | 1, 1 => 1 / 5

/-- `genericWitnessEqBid` is a market equilibrium bid profile of `genericWitnessMarket`. -/
theorem isMarketEquilibriumBid_genericWitnessEqBid :
    IsMarketEquilibriumBid genericWitnessMarket genericWitnessEqBid := by
  have hb_nn : ∀ i j, 0 ≤ genericWitnessEqBid i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [genericWitnessEqBid]
  have hbid : genericWitnessEqBid ∈ bidProfileSet genericWitnessMarket := by
    rw [mem_bidProfileSet_iff]; intro i; fin_cases i
    · exact mem_bidSet_iff.mpr ⟨hb_nn 0,
        by norm_num [Fin.sum_univ_two, genericWitnessEqBid, genericWitnessMarket]⟩
    · exact mem_bidSet_iff.mpr ⟨hb_nn 1,
        by norm_num [Fin.sum_univ_two, genericWitnessEqBid, genericWitnessMarket]⟩
  have hp_pos : ∀ j, 0 < marketPrice genericWitnessEqBid j := fun j ↦ by
    fin_cases j <;> norm_num [marketPrice_apply, Fin.sum_univ_two, genericWitnessEqBid]
  refine ⟨hbid, isMarketEquilibrium_of_bangPerBuck
    (fun i j ↦ tradingPostAlloc_nonneg hb_nn i j) hp_pos
    (fun j ↦ sum_tradingPostAlloc_eq_one_of_pos hb_nn (hp_pos j))
    (fun i ↦ (sum_tradingPostAlloc_mul_marketPrice hb_nn i).trans
      (mem_bidSet_iff.mp (mem_bidProfileSet_iff.mp hbid i)).2)
    fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [bundleUtility_def, tradingPostAlloc_def, marketPrice_apply, Fin.sum_univ_two,
      genericWitnessMarket, genericWitnessEqBid]

/-- The unique equilibrium bid profile `uniqueEquilibriumBid` of `genericWitnessMarket` equals
`genericWitnessEqBid`. -/
theorem uniqueEquilibriumBid_genericWitnessMarket :
    uniqueEquilibriumBid genericWitnessMarket isGeneric_genericWitnessMarket =
      genericWitnessEqBid :=
  ((eq_uniqueEquilibriumBid_iff isGeneric_genericWitnessMarket).mp
    isMarketEquilibriumBid_genericWitnessEqBid).symm

/-- Closed-form equilibrium prices `(3/10, 7/10)` of `genericWitnessMarket`. -/
theorem equilibriumPrice_genericWitnessMarket :
    equilibriumPrice genericWitnessMarket 0 = 3 / 10 ∧
      equilibriumPrice genericWitnessMarket 1 = 7 / 10 := by
  rw [← isMarketEquilibriumBid_genericWitnessEqBid.marketPrice_eq_equilibriumPrice]
  norm_num [marketPrice_apply, Fin.sum_univ_two, genericWitnessEqBid]

/-- First strictly positive column-proportional feasible bid profile on `genericWitnessMarket`
witnessing equality `D(p ‖ p') = D(b_v ‖ b'_v)` for `|v| = 2`. -/
noncomputable def klMultiPlayerBid₁ : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1 / 8, 3 / 8]

/-- Second strictly positive column-proportional feasible bid profile on `genericWitnessMarket`. -/
noncomputable def klMultiPlayerBid₂ : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![3 / 8, 1 / 8]

/-- Refutation of both `D(p ‖ p') = D(b_v ‖ b'_v) → b_v = b'_v` and
`|v| D(p ‖ p') ≤ ∑_{i ∈ v} D(b_i ‖ b'_i)` on `genericWitnessMarket` for `v = univ` (`|v| = 2`) with
strictly positive interior bids `klMultiPlayerBid₁ ≠ klMultiPlayerBid₂`. -/
theorem klCounterexample_multiPlayer_ineq_disproof :
    klMultiPlayerBid₁ ∈ effectiveBidProfileSet genericWitnessMarket ∧
    klMultiPlayerBid₂ ∈ effectiveBidProfileSet genericWitnessMarket ∧
    (∀ i j, 0 < klMultiPlayerBid₁ i j ∧ 0 < klMultiPlayerBid₂ i j) ∧
    klMultiPlayerBid₁ ≠ klMultiPlayerBid₂ ∧
    InformationTheory.discreteKLDiv (marketPrice klMultiPlayerBid₁)
        (marketPrice klMultiPlayerBid₂) =
      bidKLDiv Finset.univ klMultiPlayerBid₁ klMultiPlayerBid₂ ∧
    ¬ ((Finset.univ : Finset (Fin 2)).card : ℝ) *
        InformationTheory.discreteKLDiv (marketPrice klMultiPlayerBid₁)
          (marketPrice klMultiPlayerBid₂) ≤
      bidKLDiv Finset.univ klMultiPlayerBid₁ klMultiPlayerBid₂ := by
  have hb₁ : klMultiPlayerBid₁ ∈ effectiveBidProfileSet genericWitnessMarket := by
    rw [mem_effectiveBidProfileSet_iff]; intro i
    refine mem_effectiveBidSet_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num [klMultiPlayerBid₁],
        by norm_num [Fin.sum_univ_two, klMultiPlayerBid₁, genericWitnessMarket],
        fun j hj ↦ absurd hj (genericWitnessMarket_normalized_and_pos.2 i j).ne'⟩
  have hb₂ : klMultiPlayerBid₂ ∈ effectiveBidProfileSet genericWitnessMarket := by
    rw [mem_effectiveBidProfileSet_iff]; intro i
    refine mem_effectiveBidSet_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num [klMultiPlayerBid₂],
        by norm_num [Fin.sum_univ_two, klMultiPlayerBid₂, genericWitnessMarket],
        fun j hj ↦ absurd hj (genericWitnessMarket_normalized_and_pos.2 i j).ne'⟩
  have hne : klMultiPlayerBid₁ ≠ klMultiPlayerBid₂ := by
    intro h; have h00 := congrFun (congrFun h 0) 0
    norm_num [klMultiPlayerBid₁, klMultiPlayerBid₂] at h00
  have heq : InformationTheory.discreteKLDiv (marketPrice klMultiPlayerBid₁)
        (marketPrice klMultiPlayerBid₂) =
      bidKLDiv Finset.univ klMultiPlayerBid₁ klMultiPlayerBid₂ := by
    simp [InformationTheory.discreteKLDiv_eq_sum, bidKLDiv_def, marketPrice_apply,
      Fin.sum_univ_two, klMultiPlayerBid₁, klMultiPlayerBid₂]
    ring
  have hkl_pos :
      0 < InformationTheory.discreteKLDiv (marketPrice klMultiPlayerBid₁)
        (marketPrice klMultiPlayerBid₂) := by
    refine discreteKLDiv_pos_of_ne
      (fun j ↦ Finset.sum_nonneg fun i _ ↦ (mem_effectiveBidProfileSet_iff.mp hb₁ i).1 j)
      (fun j ↦ Finset.sum_nonneg fun i _ ↦ (mem_effectiveBidProfileSet_iff.mp hb₂ i).1 j)
      (fun j _ ↦ by
        fin_cases j <;> norm_num [marketPrice_apply, Fin.sum_univ_two, klMultiPlayerBid₂])
      (by norm_num [marketPrice_apply, Fin.sum_univ_two, klMultiPlayerBid₁, klMultiPlayerBid₂])
      fun hp ↦ ?_
    have hp0 := congrFun hp 0
    norm_num [marketPrice_apply, Fin.sum_univ_two, klMultiPlayerBid₁, klMultiPlayerBid₂] at hp0
  refine ⟨hb₁, hb₂, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [klMultiPlayerBid₁, klMultiPlayerBid₂],
    hne, heq, ?_⟩
  rw [← heq]
  have hcard : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by simp
  rw [hcard]; linarith

/-- Alternating round-robin player schedule `t ↦ ⟨t % 2, ...⟩` on `Fin 2`. -/
def genericWitnessSchedule (t : ℕ) : Fin 2 := ⟨t % 2, Nat.mod_lt t (by decide)⟩

/-- `genericWitnessSchedule` is `2`-live (`IsTLive 2`). -/
theorem isTLive_genericWitnessSchedule :
    IsTLive 2 (fun t ↦ {genericWitnessSchedule t}) := by
  refine ⟨by decide, fun i t ↦ ?_⟩
  by_cases hmod : t % 2 = i.1
  · refine ⟨t, le_rfl, by omega, Finset.mem_singleton.mpr (Fin.ext hmod.symm)⟩
  · refine ⟨t + 1, by omega, by omega, Finset.mem_singleton.mpr (Fin.ext ?_)⟩
    have hi := i.2
    simp only [genericWitnessSchedule]
    omega

/-- Uniform interior initial bid profile `b₀ i j = 1 / 4` on `genericWitnessMarket` (distinct from
`genericWitnessEqBid`). -/
noncomputable def genericWitnessInitBid : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4

/-- Concrete generic-market trajectory witness for asynchronous PRD: from the non-equilibrium
uniform bid `genericWitnessInitBid` under the alternating `2`-live schedule
`genericWitnessSchedule`, asynchronous PRD converges to `genericWitnessEqBid` and market prices
converge to `(3/10, 7/10)`. -/
theorem genericWitness_prd_converges :
    genericWitnessInitBid ∈ effectiveBidProfileSet genericWitnessMarket ∧
    genericWitnessInitBid ≠ genericWitnessEqBid ∧
    Tendsto (prdTrajectory genericWitnessMarket (fun t ↦ {genericWitnessSchedule t})
        genericWitnessInitBid)
      atTop (𝓝 genericWitnessEqBid) ∧
    Tendsto (fun t ↦ marketPrice (prdTrajectory genericWitnessMarket
        (fun t ↦ {genericWitnessSchedule t}) genericWitnessInitBid t))
      atTop (𝓝 (equilibriumPrice genericWitnessMarket)) := by
  have hb₀ : genericWitnessInitBid ∈ effectiveBidProfileSet genericWitnessMarket := by
    rw [mem_effectiveBidProfileSet_iff]; intro i
    exact mem_effectiveBidSet_iff.mpr ⟨fun _ ↦ by norm_num [genericWitnessInitBid],
      by norm_num [Fin.sum_univ_two, genericWitnessInitBid, genericWitnessMarket],
      fun j hj ↦ absurd hj (genericWitnessMarket_normalized_and_pos.2 i j).ne'⟩
  have hb₀_pos : ∀ i j, 0 < genericWitnessMarket.val i j → 0 < genericWitnessInitBid i j :=
    fun _ _ _ ↦ by norm_num [genericWitnessInitBid]
  have hne : genericWitnessInitBid ≠ genericWitnessEqBid := by
    intro h; have h00 := congrFun (congrFun h 0) 0
    norm_num [genericWitnessInitBid, genericWitnessEqBid] at h00
  refine ⟨hb₀, hne, ?_,
    tendsto_marketPrice_prdTrajectory genericWitnessMarket isTLive_genericWitnessSchedule hb₀
      hb₀_pos⟩
  rw [← uniqueEquilibriumBid_genericWitnessMarket]
  exact tendsto_prdTrajectory_of_isGeneric isGeneric_genericWitnessMarket
    isTLive_genericWitnessSchedule hb₀ hb₀_pos

/-- Concrete generic-market trajectory witness for sequential best-response dynamics on
`genericWitnessMarket`. -/
theorem genericWitness_br_converges :
    Tendsto (brTrajectory genericWitnessMarket genericWitnessSchedule genericWitnessInitBid)
      atTop (𝓝 genericWitnessEqBid) := by
  rw [← uniqueEquilibriumBid_genericWitnessMarket]
  exact tendsto_brTrajectory_of_isGeneric_bidProfileSet isGeneric_genericWitnessMarket
    isTLive_genericWitnessSchedule genericWitnessInitBid

/-- Concrete trajectory witness for single-player PRD convergence to `assocBestResponse` on
`genericWitnessMarket`. -/
theorem genericWitness_singlePlayer_prd_converges (i : Fin 2) :
    Tendsto (fun t ↦ prdTrajectory genericWitnessMarket (fun _ ↦ {i}) genericWitnessInitBid t i)
      atTop (𝓝 (assocBestResponse genericWitnessMarket i genericWitnessInitBid)) :=
  tendsto_singlePlayer_prd_assocBestResponse genericWitnessMarket
    genericWitness_prd_converges.1 (fun _ _ ↦ by norm_num [genericWitnessInitBid])

end KLCounterexamples

end Papers.arxiv_2307_04108
