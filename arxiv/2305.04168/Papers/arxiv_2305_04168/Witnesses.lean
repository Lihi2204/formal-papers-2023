module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, Ryoga Mahara, Souta
   Sakamoto, "EFX Allocations for Indivisible Chores: Matching-Based Approach",
   arXiv:2305.04168, https://arxiv.org/abs/2305.04168. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Papers.arxiv_2305_04168.AtMostTwoN
public import Papers.arxiv_2305_04168.Basic
public import Papers.arxiv_2305_04168.Bivalued
public import Papers.arxiv_2305_04168.IdenticalOrdering
public import Papers.arxiv_2305_04168.RoundRobin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses (`arXiv:2305.04168`)

This module supplies unconditional, concrete, non-degenerate intended-domain instantiations of all
headline theorems in Kobayashi, Mahara, and Sakamoto, *EFX Allocations for Indivisible Chores:
Matching-Based Approach* (`arXiv:2305.04168`):

* Theorem 3.1 (`\label{thm:2n}`, `m ≤ 2n`) instantiated on a 3-agent, 6-chore Table 1 profile
  (`atMostTwoNProfile`).
* Theorem 4.1 (`\label{thm:ordering}`, `n - 1` identical-ordering agents) instantiated both for
  additive agents with distinct non-proportional scales and for a genuinely non-additive
  supermodular monotone remaining agent `i₀` (Section 4 remark).
* Theorem 5.1 (`\label{thm:bivalued}`, 3 agents with personalized bi-valued costs) instantiated
  over `ℚ` with three distinct `(a_i, b_i)` pairs exercising all four normalized chore types
  simultaneously (`IsConsistentlyLarge`, `IsConsistentlySmall`, `IsLargeOnlyFor`,
  `IsSmallOnlyFor`).
* Lemma 5.2 (`\label{lem:ef1}`, Round-Robin chores) instantiated on 3 agents and 5 chores.
-/

public section

namespace Papers.arxiv_2305_04168

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### 1. Theorem 3.1: `n = 3, m = 6 ≤ 2 * 3` -/

/-- Additive cost profile for `n = 3, m = 6 ≤ 2 * 3` matching Table 1 of `arXiv:2305.04168`. -/
def atMostTwoNProfile : AdditiveValuation 3 6 ℕ where
  weight i e :=
    match i.val, e.val with
    | 0, 0 => 2
    | 0, 1 => 3
    | 0, 2 => 5
    | 0, 3 => 2
    | 0, 4 => 1
    | 0, _ => 3
    | 1, 0 => 4
    | 1, 1 => 2
    | 1, 2 => 4
    | 1, 3 => 5
    | 1, 4 => 3
    | 1, _ => 2
    | _, 0 => 2
    | _, 1 => 2
    | _, 2 => 5
    | _, 3 => 2
    | _, 4 => 2
    | _, _ => 1
  weight_nonneg _ _ := Nat.zero_le _

/-- Non-degenerate instantiation of Theorem 3.1 (`\label{thm:2n}` / Result 1.1 `\label{res:1}`) on
a 3-agent, 6-chore additive profile (`m = 6 ≤ 2 * 3`): agents `0` and `1` have distinct cost
profiles and `alg1` computes a complete EFX allocation. -/
theorem atMostTwoN_example :
    atMostTwoNProfile.weight 0 ≠ atMostTwoNProfile.weight 1 ∧
      (alg1 atMostTwoNProfile (by decide)).IsComplete ∧
      IsChoreEFX atMostTwoNProfile.toMonotoneValuation (alg1 atMostTwoNProfile (by decide)) := by
  refine ⟨?_, alg1_isComplete_and_isChoreEFX atMostTwoNProfile (by decide)⟩
  intro h
  have h0 := congrFun h 0
  simp [atMostTwoNProfile] at h0

/-! ### 2. Theorem 4.1: additive and non-additive remaining agent -/

/-- Additive cost profile for `n = 3, m = 5` in which agents `0` and `1` share an identical
ordering with distinct non-proportional weights (`[10, 8, 5, 3, 1]` vs. `[20, 11, 9, 4, 2]`),
while agent `2` has a genuinely incompatible ordering (`[1, 7, 2, 9, 4]`). -/
def ioAdditiveProfile : AdditiveValuation 3 5 ℕ where
  weight i e :=
    match i.val, e.val with
    | 0, 0 => 10
    | 0, 1 => 8
    | 0, 2 => 5
    | 0, 3 => 3
    | 0, _ => 1
    | 1, 0 => 20
    | 1, 1 => 11
    | 1, 2 => 9
    | 1, 3 => 4
    | 1, _ => 2
    | _, 0 => 1
    | _, 1 => 7
    | _, 2 => 2
    | _, 3 => 9
    | _, _ => 4
  weight_nonneg _ _ := Nat.zero_le _

/-- Non-degenerate instantiation of Theorem 4.1 (`\label{thm:ordering}` / Result 1.2
`\label{res:2}`): agents `0` and `1` have identical ordering, agent `2` violates identical
ordering with agent `0`, and `exists_isChoreEFX_of_identicalOrdering` yields a complete EFX
allocation. -/
theorem identicalOrdering_additive_example :
    HasIdenticalOrderingExcept ioAdditiveProfile 2 ∧
      ¬ IdenticalOrderingPair (ioAdditiveProfile.weight 0) (ioAdditiveProfile.weight 2) ∧
      ∃ A : BundleAllocation 3 5,
        A.IsComplete ∧ IsChoreEFX ioAdditiveProfile.toMonotoneValuation A := by
  have hio : HasIdenticalOrderingExcept ioAdditiveProfile 2 := by
    intro i j hi hj e₁ e₂
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hi
      | exact absurd rfl hj
      | (fin_cases e₁ <;> fin_cases e₂ <;> simp [ioAdditiveProfile])
  have hnot_io :
      ¬ IdenticalOrderingPair (ioAdditiveProfile.weight 0) (ioAdditiveProfile.weight 2) := by
    intro h
    have hlt : ioAdditiveProfile.weight 0 1 < ioAdditiveProfile.weight 0 0 := by
      simp [ioAdditiveProfile]
    have hlt2 : ioAdditiveProfile.weight 2 1 < ioAdditiveProfile.weight 2 0 := (h 1 0).mp hlt
    simp [ioAdditiveProfile] at hlt2
  exact ⟨hio, hnot_io, exists_isChoreEFX_of_identicalOrdering ioAdditiveProfile ⟨2, hio⟩⟩

/-- Monotone cost profile for `n = 3, m = 5` where agents `0` and `1` are additive with identical
ordering (`ioAdditiveProfile`), while agent `2` has the genuinely non-additive supermodular cost
`c_2(S) = (∑ e ∈ S, w_2(e)) + |S|^2`. -/
def ioNonAdditiveProfile : MonotoneValuation 3 5 ℕ where
  val i S :=
    if i = 2 then
      (∑ e ∈ S, ioAdditiveProfile.weight 2 e) + S.card * S.card
    else
      ∑ e ∈ S, ioAdditiveProfile.weight i e
  mono i S T hST := by
    split_ifs
    · exact Nat.add_le_add
        (Finset.sum_le_sum_of_subset hST)
        (Nat.mul_le_mul (Finset.card_le_card hST) (Finset.card_le_card hST))
    · exact Finset.sum_le_sum_of_subset hST

/-- Non-degenerate instantiation of the Section 4 remark
(`exists_isChoreEFX_of_identicalOrdering_generalLast`): agent `2` is strictly non-additive
(`c_2({0, 1}) ≠ c_2({0}) + c_2({1})`), agents `0, 1` are additive with identical ordering, and a
complete EFX allocation exists. -/
theorem identicalOrdering_nonAdditive_example :
    ioNonAdditiveProfile.val 2 ({0, 1} : Finset (Fin 5)) ≠
        ioNonAdditiveProfile.val 2 {0} + ioNonAdditiveProfile.val 2 {1} ∧
      ∃ A : BundleAllocation 3 5, A.IsComplete ∧ IsChoreEFX ioNonAdditiveProfile A := by
  have hnonadd :
      ioNonAdditiveProfile.val 2 ({0, 1} : Finset (Fin 5)) ≠
        ioNonAdditiveProfile.val 2 {0} + ioNonAdditiveProfile.val 2 {1} := by
    decide
  have hadd : ∀ i : Fin 3, i ≠ 2 → ∀ S : Finset (Fin 5),
      ioNonAdditiveProfile.val i S = ∑ f ∈ S, ioAdditiveProfile.weight i f := by
    intro i hi S
    simp [ioNonAdditiveProfile, hi]
  have hio : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 →
      IdenticalOrderingPair (ioAdditiveProfile.weight i) (ioAdditiveProfile.weight j) :=
    identicalOrdering_additive_example.1
  exact ⟨hnonadd,
    exists_isChoreEFX_of_identicalOrdering_generalLast
      ioNonAdditiveProfile 2 ioAdditiveProfile.weight hadd hio⟩

/-! ### 3. Theorem 5.1: 3 agents, 6 chores over `ℚ`, all 4 chore types -/

/-- Personalized bi-valued 3-agent, 6-chore profile over `ℚ` with distinct pairs
`(a_0, b_0) = (1, 4)`, `(a_1, b_1) = (2, 7)`, and `(a_2, b_2) = (0, 5)`.
The six chores exercise all four normalized categories:
* `e_0`: consistently large `(4, 7, 5)`
* `e_1`: consistently small `(1, 2, 0)`
* `e_2`: large only for agent `0` `(4, 2, 0)`
* `e_3`: small only for agent `0` `(1, 7, 5)`
* `e_4`: small only for agent `1` `(4, 2, 5)`
* `e_5`: small only for agent `2` `(4, 7, 0)`. -/
def bivaluedProfile : AdditiveValuation 3 6 ℚ where
  weight i e :=
    match i.val, e.val with
    | 0, 0 => 4
    | 0, 1 => 1
    | 0, 2 => 4
    | 0, 3 => 1
    | 0, 4 => 4
    | 0, _ => 4
    | 1, 0 => 7
    | 1, 1 => 2
    | 1, 2 => 2
    | 1, 3 => 7
    | 1, 4 => 2
    | 1, _ => 7
    | _, 0 => 5
    | _, 1 => 0
    | _, 2 => 0
    | _, 3 => 5
    | _, 4 => 5
    | _, _ => 0
  weight_nonneg i e := by
    fin_cases i <;> fin_cases e <;> norm_num

private theorem bivaluedProfile_isPersonalizedBivalued :
    IsPersonalizedBivalued bivaluedProfile := by
  intro i
  fin_cases i
  · refine ⟨1, 4, by norm_num, by norm_num, by norm_num, fun e => ?_⟩
    fin_cases e <;> simp [bivaluedProfile]
  · refine ⟨2, 7, by norm_num, by norm_num, by norm_num, fun e => ?_⟩
    fin_cases e <;> simp [bivaluedProfile]
  · refine ⟨0, 5, by norm_num, by norm_num, by norm_num, fun e => ?_⟩
    fin_cases e <;> simp [bivaluedProfile]

private theorem bivaluedProfile_scale :
    bivaluedScale bivaluedProfile 0 = 4 ∧
      bivaluedScale bivaluedProfile 1 = 7 ∧
      bivaluedScale bivaluedProfile 2 = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · exact bivaluedScale_eq_of_isMax bivaluedProfile 0 (by norm_num)
      (fun e => by fin_cases e <;> norm_num [bivaluedProfile]) ⟨0, rfl⟩
  · exact bivaluedScale_eq_of_isMax bivaluedProfile 1 (by norm_num)
      (fun e => by fin_cases e <;> norm_num [bivaluedProfile]) ⟨0, rfl⟩
  · exact bivaluedScale_eq_of_isMax bivaluedProfile 2 (by norm_num)
      (fun e => by fin_cases e <;> norm_num [bivaluedProfile]) ⟨0, rfl⟩

private theorem bivaluedProfile_eps :
    bivaluedEps bivaluedProfile 0 = 1 / 4 ∧
      bivaluedEps bivaluedProfile 1 = 2 / 7 ∧
      bivaluedEps bivaluedProfile 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact bivaluedEps_eq_div bivaluedProfile 0 (by norm_num) (by norm_num)
      (fun e => by fin_cases e <;> norm_num [bivaluedProfile])
      (fun e => by fin_cases e <;> norm_num [bivaluedProfile])
      ⟨1, rfl⟩ ⟨0, rfl⟩
  · exact bivaluedEps_eq_div bivaluedProfile 1 (by norm_num) (by norm_num)
      (fun e => by fin_cases e <;> norm_num [bivaluedProfile])
      (fun e => by fin_cases e <;> norm_num [bivaluedProfile])
      ⟨1, rfl⟩ ⟨0, rfl⟩
  · rw [bivaluedEps_eq_div bivaluedProfile 2 (a := 0) (b := 5) (by norm_num) (by norm_num)
      (fun e => by fin_cases e <;> norm_num [bivaluedProfile])
      (fun e => by fin_cases e <;> norm_num [bivaluedProfile])
      ⟨1, rfl⟩ ⟨0, rfl⟩]
    norm_num

/-- Non-degenerate instantiation of Theorem 5.1 (`\label{thm:bivalued}` / Result 1.3
`\label{res:3}`): `bivaluedProfile` is personalized bi-valued over `ℚ`, its normalization
simultaneously exhibits all four chore types (`e_0` consistently large, `e_1` consistently small,
`e_2` large only for agent `0`, `e_3` small only for agent `0`), and `alg3` computes a complete
EFX allocation. -/
theorem bivalued_example :
    IsPersonalizedBivalued bivaluedProfile ∧
      IsConsistentlyLarge (normalizeBivalued bivaluedProfile) 0 ∧
      IsConsistentlySmall (normalizeBivalued bivaluedProfile) (bivaluedEps bivaluedProfile) 1 ∧
      IsLargeOnlyFor (normalizeBivalued bivaluedProfile) (bivaluedEps bivaluedProfile) 0 2 ∧
      IsSmallOnlyFor (normalizeBivalued bivaluedProfile) (bivaluedEps bivaluedProfile) 0 3 ∧
      (alg3 bivaluedProfile).IsComplete ∧
      IsChoreEFX bivaluedProfile.toMonotoneValuation (alg3 bivaluedProfile) := by
  obtain ⟨hs0, hs1, hs2⟩ := bivaluedProfile_scale
  obtain ⟨he0, he1, he2⟩ := bivaluedProfile_eps
  have hbv := bivaluedProfile_isPersonalizedBivalued
  refine ⟨hbv, ?_, ?_, ?_, ?_, alg3_isComplete_and_isChoreEFX hbv⟩
  · intro i
    fin_cases i
    · change (normalizeBivalued bivaluedProfile).weight 0 0 = 1
      rw [normalizeBivalued_weight, hs0]; norm_num [bivaluedProfile]
    · change (normalizeBivalued bivaluedProfile).weight 1 0 = 1
      rw [normalizeBivalued_weight, hs1]; norm_num [bivaluedProfile]
    · change (normalizeBivalued bivaluedProfile).weight 2 0 = 1
      rw [normalizeBivalued_weight, hs2]; norm_num [bivaluedProfile]
  · intro i
    fin_cases i
    · change (normalizeBivalued bivaluedProfile).weight 0 1 = bivaluedEps bivaluedProfile 0
      rw [normalizeBivalued_weight, hs0, he0]; norm_num [bivaluedProfile]
    · change (normalizeBivalued bivaluedProfile).weight 1 1 = bivaluedEps bivaluedProfile 1
      rw [normalizeBivalued_weight, hs1, he1]; norm_num [bivaluedProfile]
    · change (normalizeBivalued bivaluedProfile).weight 2 1 = bivaluedEps bivaluedProfile 2
      rw [normalizeBivalued_weight, hs2, he2]; norm_num [bivaluedProfile]
  · refine ⟨by rw [normalizeBivalued_weight, hs0]; norm_num [bivaluedProfile], fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · change (normalizeBivalued bivaluedProfile).weight 1 2 = bivaluedEps bivaluedProfile 1
      rw [normalizeBivalued_weight, hs1, he1]; norm_num [bivaluedProfile]
    · change (normalizeBivalued bivaluedProfile).weight 2 2 = bivaluedEps bivaluedProfile 2
      rw [normalizeBivalued_weight, hs2, he2]; norm_num [bivaluedProfile]
  · refine ⟨by rw [normalizeBivalued_weight, hs0, he0]; norm_num [bivaluedProfile], fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · change (normalizeBivalued bivaluedProfile).weight 1 3 = 1
      rw [normalizeBivalued_weight, hs1]; norm_num [bivaluedProfile]
    · change (normalizeBivalued bivaluedProfile).weight 2 3 = 1
      rw [normalizeBivalued_weight, hs2]; norm_num [bivaluedProfile]

/-! ### 4. Lemma 5.2: Round-Robin chores on `n = 3, |S| = 5` -/

/-- Non-degenerate instantiation of Lemma 5.2: running `roundRobinChores` on
`ioAdditiveProfile` with `k = 5` chores and the identity permutation gives `lastRound 3 1 5 2 = 3
< 4 = lastRound 3 1 5 0`, so agent `2` does not envy agent `0` and agent `0` is EF1 towards
agent `2`. -/
theorem roundRobinChores_example :
    let A := roundRobinChores ioAdditiveProfile (by decide) (Equiv.refl (Fin 3)) Finset.univ
    ioAdditiveProfile.bundleVal 2 (A.bundle 2) ≤ ioAdditiveProfile.bundleVal 2 (A.bundle 0) ∧
      ∃ e ∈ A.bundle 0,
        ioAdditiveProfile.bundleVal 0 (A.bundle 0 \ {e}) ≤
          ioAdditiveProfile.bundleVal 0 (A.bundle 2) := by
  have hlt : lastRound 3 (Equiv.refl (Fin 3)) (Finset.univ : Finset (Fin 5)).card 2 <
      lastRound 3 (Equiv.refl (Fin 3)) (Finset.univ : Finset (Fin 5)).card 0 := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h2 : lastRound 3 (Equiv.refl (Fin 3)) 5 2 = 3 := by
      rw [lastRound_eq 3 (by decide) (Equiv.refl (Fin 3)) 5 2]
      decide
    have h0 : lastRound 3 (Equiv.refl (Fin 3)) 5 0 = 4 := by
      rw [lastRound_eq 3 (by decide) (Equiv.refl (Fin 3)) 5 0]
      decide
    omega
  exact lemma_ef1 ioAdditiveProfile (by decide) (Equiv.refl (Fin 3)) Finset.univ (by decide) hlt

end Papers.arxiv_2305_04168
