module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "A Remark on
   Continued Fractions for Permutations and D-Permutations with a Weight -1 per Cycle",
   arXiv:2306.11500, https://arxiv.org/abs/2306.11500, DOI: https://doi.org/10.37236/12149.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.CycleStatistics
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Papers.arxiv_2306_11500.Defs

import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Cycle Parity Lemma (Lemma 1.1 and Section 3) for `arXiv:2306.11500`

This module formalizes Section 1 and Section 3 (`\label{lemma1.1}`, and the explicit `Fin 11`
permutation from Figure 1 `\label{fig.pictorial}`):

1. `add_totalCycleCount_modEq_inversionCount`: `n + σ.totalCycleCount ≡ σ.inversionCount [MOD 2]`,
   derived combinatorially from `Perm.sign σ = (-1) ^ (σ.cycleType.sum + σ.cycleType.card)` and
   `Perm.sign σ = (-1) ^ σ.inversionCount`.
2. `totalCycleCount_modEq_peak` and `totalCycleCount_modEq_valley` (Lemma 1.1):
   `cyc ≡ fix + cpeak + ucross + lcross ≡ fix + cval + ucross + lcross [MOD 2]`,
   together with multiplicative `(-1 : R) ^ σ.totalCycleCount` identities in any `Ring R`.
3. `fig1Perm` (`Perm (Fin 11)`): explicit verification of the permutation
   `(1,9,10)(2,3,7)(4)(5,6,11)(8)` from Figure 1 and its exact
   statistics.
-/

@[expose] public section

namespace Papers.arxiv_2306_11500

open Equiv
open Equiv.Perm

section Lemma1_1

variable {n : ℕ}

private lemma neg_one_pow_eq_iff_modEq {a b : ℕ}
    (h : (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b) : a ≡ b [MOD 2] := by
  have hZ : (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
    have hv := congrArg (fun u : ℤˣ ↦ (u : ℤ)) h
    simpa using hv
  rw [Nat.ModEq]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · omega
  · have h1 : (-1 : ℤ) ^ a = 1 := by
      rw [← Nat.div_add_mod a 2, ha, add_zero, pow_mul, neg_one_sq, one_pow]
    have h2 : (-1 : ℤ) ^ b = -1 := by
      rw [← Nat.div_add_mod b 2, hb, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [h1, h2] at hZ; contradiction
  · have h1 : (-1 : ℤ) ^ a = -1 := by
      rw [← Nat.div_add_mod a 2, ha, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have h2 : (-1 : ℤ) ^ b = 1 := by
      rw [← Nat.div_add_mod b 2, hb, add_zero, pow_mul, neg_one_sq, one_pow]
    rw [h1, h2] at hZ; contradiction
  · omega

private lemma neg_one_pow_eq_of_modEq {R : Type*} [Ring R] {a b : ℕ} (h : a ≡ b [MOD 2]) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  have hmod : ∀ m : ℕ, (-1 : R) ^ m = (-1 : R) ^ (m % 2) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m 2]
    rw [pow_add, pow_mul]
    simp
  rw [hmod a, hmod b, h]

/-- Equation `(eq.inv.nplusk)` of Section 3:
for any `σ : Perm (Fin n)`, `n + σ.totalCycleCount ≡ σ.inversionCount [MOD 2]`. -/
theorem add_totalCycleCount_modEq_inversionCount (σ : Perm (Fin n)) :
    n + σ.totalCycleCount ≡ σ.inversionCount [MOD 2] := by
  have hsign : (-1 : ℤˣ) ^ (σ.cycleType.sum + σ.cycleType.card) =
      (-1 : ℤˣ) ^ σ.inversionCount := by
    rw [← sign_of_cycleType σ, sign_eq_neg_one_pow_inversionCount σ]
  have hmod := neg_one_pow_eq_iff_modEq hsign
  have hsupp : σ.fixedPointCount + σ.support.card = n := by
    simpa [Fintype.card_fin] using σ.fixedPointCount_add_card_support
  have hcyc : σ.totalCycleCount = σ.cycleType.card + σ.fixedPointCount :=
    σ.totalCycleCount_eq_card_cycleType_add_fixedPointCount
  have hsum : σ.cycleType.sum = σ.support.card := σ.sum_cycleType
  have heq : n + σ.totalCycleCount =
      (σ.cycleType.sum + σ.cycleType.card) + 2 * σ.fixedPointCount := by omega
  rw [Nat.ModEq] at hmod ⊢
  omega

/-- **Lemma 1.1 (`eq.cyc.formula.a`)**: for every `σ : Perm (Fin n)`,
`cyc(σ) ≡ fix(σ) + cpeak(σ) + ucross(σ) + lcross(σ) [MOD 2]`. -/
theorem totalCycleCount_modEq_peak (σ : Perm (Fin n)) :
    σ.totalCycleCount ≡
      σ.fixedPointCount + σ.cyclePeakCount + σ.upperCrossings + σ.lowerCrossings [MOD 2] := by
  have hnk := add_totalCycleCount_modEq_inversionCount σ
  have hinv := σ.inversionCount_eq_cycle_cross_nest
  have hpart := σ.cycleClassification_card_sum
  rw [Nat.ModEq] at hnk ⊢
  omega

/-- **Lemma 1.1 (`eq.cyc.formula.b`)**: for every `σ : Perm (Fin n)`,
`cyc(σ) ≡ fix(σ) + cval(σ) + ucross(σ) + lcross(σ) [MOD 2]`. -/
theorem totalCycleCount_modEq_valley (σ : Perm (Fin n)) :
    σ.totalCycleCount ≡
      σ.fixedPointCount + σ.cycleValleyCount + σ.upperCrossings + σ.lowerCrossings [MOD 2] := by
  rw [← σ.cyclePeakCount_eq_cycleValleyCount]
  exact totalCycleCount_modEq_peak σ

/-- Multiplicative form of Lemma 1.1 (cycle-peak version) in any ring `R`:
`(-1) ^ cyc(σ) = (-1) ^ (fix(σ) + cpeak(σ) + ucross(σ) + lcross(σ))`. -/
theorem neg_one_pow_totalCycleCount_eq_peak {R : Type*} [Ring R] (σ : Perm (Fin n)) :
    (-1 : R) ^ σ.totalCycleCount =
      (-1 : R) ^ (σ.fixedPointCount + σ.cyclePeakCount + σ.upperCrossings + σ.lowerCrossings) :=
  neg_one_pow_eq_of_modEq (totalCycleCount_modEq_peak σ)

/-- Multiplicative form of Lemma 1.1 (cycle-valley version) in any ring `R`:
`(-1) ^ cyc(σ) = (-1) ^ (fix(σ) + cval(σ) + ucross(σ) + lcross(σ))`. -/
theorem neg_one_pow_totalCycleCount_eq_valley {R : Type*} [Ring R] (σ : Perm (Fin n)) :
    (-1 : R) ^ σ.totalCycleCount =
      (-1 : R) ^
        (σ.fixedPointCount + σ.cycleValleyCount + σ.upperCrossings + σ.lowerCrossings) :=
  neg_one_pow_eq_of_modEq (totalCycleCount_modEq_valley σ)

/-- Split multiplicative form of Lemma 1.1 (cycle-valley version) for weight substitutions in
Section 4 and Section 5. -/
theorem neg_one_pow_totalCycleCount_split {R : Type*} [CommRing R] (σ : Perm (Fin n)) :
    (-1 : R) ^ σ.totalCycleCount =
      (-1 : R) ^ σ.fixedPointCount * (-1 : R) ^ σ.cycleValleyCount *
        (-1 : R) ^ σ.upperCrossings * (-1 : R) ^ σ.lowerCrossings := by
  rw [neg_one_pow_totalCycleCount_eq_valley, pow_add, pow_add, pow_add]

/-- Split multiplicative form of Lemma 1.1 (cycle-peak version). -/
theorem neg_one_pow_totalCycleCount_split_peak {R : Type*} [CommRing R] (σ : Perm (Fin n)) :
    (-1 : R) ^ σ.totalCycleCount =
      (-1 : R) ^ σ.fixedPointCount * (-1 : R) ^ σ.cyclePeakCount *
        (-1 : R) ^ σ.upperCrossings * (-1 : R) ^ σ.lowerCrossings := by
  rw [neg_one_pow_totalCycleCount_eq_peak, pow_add, pow_add, pow_add]

end Lemma1_1

section Figure1Witness

/-- The permutation `9 3 7 4 6 11 2 8 10 1 5 = (1,9,10)(2,3,7)(4)(5,6,11)(8) ∈ 𝔖_{11}` from
Figure 1, encoded in 0-based `Fin 11` as
`[8, 2, 6, 3, 5, 10, 1, 7, 9, 0, 4]`. -/
def fig1Perm : Perm (Fin 11) where
  toFun := ![8, 2, 6, 3, 5, 10, 1, 7, 9, 0, 4]
  invFun := ![9, 6, 1, 3, 10, 4, 2, 7, 0, 8, 5]
  left_inv := by decide
  right_inv := by decide

/-- Cycle-type computation for `fig1Perm`: it decomposes into three disjoint `3`-cycles
`(0, 8, 9)`, `(1, 2, 6)`, `(4, 5, 10)` and fixes `3` and `7`, giving `totalCycleCount = 5`. -/
theorem fig1Perm_cycle_stats :
    fig1Perm.totalCycleCount = 5 ∧
      fig1Perm.fixedPointCount = 2 ∧
      fig1Perm.cyclePeakCount = 3 ∧
      fig1Perm.cycleValleyCount = 3 ∧
      fig1Perm.cycleDoubleRiseCount = 3 ∧
      fig1Perm.cycleDoubleFallCount = 0 ∧
      fig1Perm.upperCrossings = 2 ∧
      fig1Perm.lowerCrossings = 2 := by
  have hdec : fig1Perm =
      ([0, 8, 9] : List (Fin 11)).formPerm *
        ([1, 2, 6] : List (Fin 11)).formPerm *
        ([4, 5, 10] : List (Fin 11)).formPerm := by
    ext i
    fin_cases i <;> decide
  let l : List (Perm (Fin 11)) :=
    [([0, 8, 9] : List (Fin 11)).formPerm,
      ([1, 2, 6] : List (Fin 11)).formPerm,
      ([4, 5, 10] : List (Fin 11)).formPerm]
  have hc1 : ([0, 8, 9] : List (Fin 11)).formPerm.IsCycle :=
    List.isCycle_formPerm (by decide) (by decide)
  have hc2 : ([1, 2, 6] : List (Fin 11)).formPerm.IsCycle :=
    List.isCycle_formPerm (by decide) (by decide)
  have hc3 : ([4, 5, 10] : List (Fin 11)).formPerm.IsCycle :=
    List.isCycle_formPerm (by decide) (by decide)
  have hcyc_mem : ∀ c ∈ l, c.IsCycle := by
    intro c hc
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  have hd12 : Equiv.Perm.Disjoint ([0, 8, 9] : List (Fin 11)).formPerm
      ([1, 2, 6] : List (Fin 11)).formPerm := by
    intro x; fin_cases x <;> decide
  have hd13 : Equiv.Perm.Disjoint ([0, 8, 9] : List (Fin 11)).formPerm
      ([4, 5, 10] : List (Fin 11)).formPerm := by
    intro x; fin_cases x <;> decide
  have hd23 : Equiv.Perm.Disjoint ([1, 2, 6] : List (Fin 11)).formPerm
      ([4, 5, 10] : List (Fin 11)).formPerm := by
    intro x; fin_cases x <;> decide
  have hpair : l.Pairwise Equiv.Perm.Disjoint := by
    refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, by simp⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl; exact hd23
  have hprod : l.prod = fig1Perm := by
    simp [l, hdec, mul_assoc]
  have htype : fig1Perm.cycleType = {3, 3, 3} := by
    rw [cycleType_eq l hprod hcyc_mem hpair]
    have hs1 : (([0, 8, 9] : List (Fin 11)).formPerm).support.card = 3 := by decide
    have hs2 : (([1, 2, 6] : List (Fin 11)).formPerm).support.card = 3 := by decide
    have hs3 : (([4, 5, 10] : List (Fin 11)).formPerm).support.card = 3 := by decide
    have hcards : (l.map (Finset.card ∘ support)) = [3, 3, 3] := by
      simp only [l, List.map_cons, List.map_nil, Function.comp_apply]
      rw [hs1, hs2, hs3]
    rw [hcards]
    rfl
  have hfix : fig1Perm.fixedPointCount = 2 := by decide
  have hcyc_tot : fig1Perm.totalCycleCount = 5 := by
    rw [fig1Perm.totalCycleCount_eq_card_cycleType_add_fixedPointCount, htype, hfix]
    decide
  have hcp : fig1Perm.cyclePeakCount = 3 := by decide
  have hcv : fig1Perm.cycleValleyCount = 3 := by decide
  have hcr : fig1Perm.cycleDoubleRiseCount = 3 := by decide
  have hcf : fig1Perm.cycleDoubleFallCount = 0 := by decide
  have huc : fig1Perm.upperCrossings = 2 := by decide
  have hlc : fig1Perm.lowerCrossings = 2 := by decide
  exact ⟨hcyc_tot, hfix, hcp, hcv, hcr, hcf, huc, hlc⟩

end Figure1Witness

end Papers.arxiv_2306_11500
