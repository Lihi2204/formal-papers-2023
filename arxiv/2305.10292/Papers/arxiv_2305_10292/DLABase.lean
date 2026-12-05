module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, Tan D. Tran, Dung T. K. Ha,
   My T. Thai, "Linear Query Approximation Algorithms for Non-monotone Submodular Maximization
   under Knapsack Constraint", arXiv:2305.10292, https://arxiv.org/abs/2305.10292. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10292.LA
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 3 (`DLA`): Definitions, Parameters, Phase 2 Utilities, and Query Complexity

This module provides the shared threshold-bracket utilities, pure specification (`dlaAlg`),
and value-oracle query program (`dlaQuery`) for Algorithm 3 (`alg:dla`, `main.tex:344-384`) of
Pham, Tran, Ha, and Thai (`arXiv:2305.10292`), together with query-tree equivalence and the
`O(n log(1 / ε) / ε)` query complexity bound of Theorem 3 (`theo:dla`, `main.tex:401-409`).

## Main definitions

* `Papers.arxiv_2305_10292.dlaEps'`, `Papers.arxiv_2305_10292.dlaDelta`,
  `Papers.arxiv_2305_10292.dlaTheta`, `Papers.arxiv_2305_10292.dlaNumIters`:
  Algorithm 3 threshold schedule and Phase 2 bracket count `Δ = ⌈log₂(1 / ε') / ε'⌉`.
* `Papers.arxiv_2305_10292.bestPrefix`, `Papers.arxiv_2305_10292.bestAdd`,
  `Papers.arxiv_2305_10292.bestAddM`: Phase 2 prefix truncation and single-element augmentation
  (shared with Algorithm 4 `RLA`).
* `Papers.arxiv_2305_10292.dlaPhase1Loop`, `Papers.arxiv_2305_10292.dlaAlg`,
  `Papers.arxiv_2305_10292.dlaQuery`: pure and value-oracle implementations of Algorithm 3.

## Main results

* `Papers.arxiv_2305_10292.one_le_mul_pow_dlaDelta`,
  `Papers.arxiv_2305_10292.exists_dlaDelta_bracket`: exact Phase 2 cost-bracket coverage.
* `Papers.arxiv_2305_10292.eval_dlaQuery_oracleOf`: exact agreement of `dlaQuery` with `dlaAlg`.
* `Papers.arxiv_2305_10292.dla_theorem_3_queries`,
  `Papers.arxiv_2305_10292.dla_theorem_3_queries_asymp`,
  `Papers.arxiv_2305_10292.dlaQuery_upperBound`: Theorem 3 (`theo:dla`) `O(n log(1 / ε) / ε)`
  value-oracle query complexity.
-/

public section

open Cslib (FreeM)
open Cslib.Algorithms.Lean.Submodular
open Cslib.Query
open scoped BigOperators

namespace Papers.arxiv_2305_10292

/-! ## Algorithm 3 parameters and threshold bounds -/

/-- Rescaled precision parameter `ε' = ε / 14` used in Algorithm 3 (`DLA`). -/
noncomputable def dlaEps' (ε : ℝ) : ℝ := ε / 14

/-- Phase 2 threshold count `Δ = ⌈log₂(1 / ε') / ε'⌉` (base-2 logarithm). -/
noncomputable def dlaDelta (ε' : ℝ) : ℕ :=
  ⌈Real.logb 2 (1 / ε') / ε'⌉₊

/-- Initial threshold `θ₀ = 19 Γ / (6 ε' B)` of Phase 1 in Algorithm 3 (`DLA`). -/
noncomputable def dlaThetaInit (Γ ε' B : ℝ) : ℝ :=
  19 * Γ / (6 * ε' * B)

/-- Threshold `θ_k = (1 - ε')^k * θ₀` at 0-based iteration `k` of Phase 1 in Algorithm 3 (`DLA`). -/
noncomputable def dlaTheta (Γ ε' B : ℝ) (k : ℕ) : ℝ :=
  (1 - ε') ^ k * dlaThetaInit Γ ε' B

/-- Exact number of Phase 1 threshold iterations satisfying `θ_k ≥ Γ (1 - ε') / (6 B)` for
`Γ > 0` (independent of `Γ` and `B`, ensuring clean termination even when `Γ = 0`). -/
noncomputable def dlaNumIters (ε' : ℝ) : ℕ :=
  @dite ℕ (∃ k : ℕ, (1 - ε') ^ k < ε' * (1 - ε') / 19) (Classical.propDecidable _)
    (fun h => @Nat.find _ (Classical.decPred _) h)
    (fun _ => 0)

theorem dlaEps'_eq (ε : ℝ) : dlaEps' ε = ε / 14 := by rfl

theorem dlaDelta_eq (ε' : ℝ) : dlaDelta ε' = ⌈Real.logb 2 (1 / ε') / ε'⌉₊ := by rfl

theorem dlaThetaInit_eq (Γ ε' B : ℝ) : dlaThetaInit Γ ε' B = 19 * Γ / (6 * ε' * B) := by rfl

theorem dlaTheta_eq (Γ ε' B : ℝ) (k : ℕ) :
    dlaTheta Γ ε' B k = (1 - ε') ^ k * dlaThetaInit Γ ε' B := by rfl

theorem log_two_mul_le_log_one_add {ε' : ℝ} (h0 : 0 ≤ ε') (h1 : ε' ≤ 1) :
    ε' * Real.log 2 ≤ Real.log (1 + ε') := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have hmem1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hmem2 : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have h := hconc.2 hmem1 hmem2 (sub_nonneg.mpr h1) h0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  have harg : (1 - ε') * 1 + ε' * 2 = 1 + ε' := by ring
  rwa [harg] at h

theorem one_le_mul_pow_dlaDelta {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' ≤ 1) :
    1 ≤ ε' * (1 + ε') ^ dlaDelta ε' := by
  have h1e : (0 : ℝ) < 1 + ε' := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.logb 2 (1 / ε') / ε' ≤ (dlaDelta ε' : ℝ) := Nat.le_ceil _
  have hlog_le : Real.log (1 / ε') ≤ (dlaDelta ε' : ℝ) * Real.log (1 + ε') := by
    have hlogb : Real.logb 2 (1 / ε') = Real.log (1 / ε') / Real.log 2 := rfl
    have hmul : Real.log (1 / ε') / (Real.log 2 * ε') ≤ (dlaDelta ε' : ℝ) := by
      rw [← div_div]
      rwa [hlogb] at hceil
    have hstep1 : Real.log (1 / ε') ≤ (dlaDelta ε' : ℝ) * (ε' * Real.log 2) := by
      have hpos : 0 < Real.log 2 * ε' := mul_pos hlog2 h0
      have := (div_le_iff₀ hpos).mp hmul
      linarith
    have hstep2 : (dlaDelta ε' : ℝ) * (ε' * Real.log 2) ≤
        (dlaDelta ε' : ℝ) * Real.log (1 + ε') :=
      mul_le_mul_of_nonneg_left (log_two_mul_le_log_one_add (le_of_lt h0) h1)
        (Nat.cast_nonneg _)
    exact le_trans hstep1 hstep2
  have hinv_le : 1 / ε' ≤ (1 + ε') ^ dlaDelta ε' := by
    rw [← Real.log_le_log_iff (one_div_pos.mpr h0) (pow_pos h1e _), Real.log_pow]
    exact hlog_le
  have := (div_le_iff₀ h0).mp hinv_le
  linarith

theorem exists_dlaDelta_bracket {ε' B x : ℝ} (h0 : 0 < ε') (h1 : ε' ≤ 1) (hB : 0 < B)
    (hlo : ε' * B ≤ x) (hhi : x ≤ B) :
    ∃ l ≤ dlaDelta ε', ε' * B * (1 + ε') ^ l ≤ x ∧ x < ε' * B * (1 + ε') ^ (l + 1) := by
  let S := (Finset.range (dlaDelta ε' + 1)).filter (fun l => ε' * B * (1 + ε') ^ l ≤ x)
  have h0_mem : 0 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using hlo⟩
  have hne : S.Nonempty := ⟨0, h0_mem⟩
  refine ⟨S.max' hne, ?_, ?_, ?_⟩
  · have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hne)).1
    omega
  · exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  · by_cases htop : S.max' hne = dlaDelta ε'
    · rw [htop, pow_succ]
      have hge1 : 1 ≤ ε' * (1 + ε') ^ dlaDelta ε' := one_le_mul_pow_dlaDelta h0 h1
      have hgeB : B ≤ ε' * B * (1 + ε') ^ dlaDelta ε' := by
        have := mul_le_mul_of_nonneg_left hge1 (le_of_lt hB)
        linarith
      have hlt : ε' * B * (1 + ε') ^ dlaDelta ε' <
          ε' * B * (1 + ε') ^ dlaDelta ε' * (1 + ε') := by nlinarith
      have heq : ε' * B * ((1 + ε') ^ dlaDelta ε' * (1 + ε')) =
          ε' * B * (1 + ε') ^ dlaDelta ε' * (1 + ε') := by ring
      rw [heq]
      linarith
    · have hmax_le : S.max' hne ≤ dlaDelta ε' := by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hne)).1
        omega
      have hsucc_lt : S.max' hne + 1 < dlaDelta ε' + 1 := by omega
      by_contra hnot
      push Not at hnot
      have hmem : S.max' hne + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc_lt, hnot⟩
      have := Finset.le_max' S (S.max' hne + 1) hmem
      omega

private theorem exists_pow_lt_dla_ratio {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' < 1) :
    ∃ k : ℕ, k ≤ ⌈Real.log (19 / (ε' * (1 - ε'))) / ε'⌉₊ + 1 ∧
      (1 - ε') ^ k < ε' * (1 - ε') / 19 := by
  let k := ⌈Real.log (19 / (ε' * (1 - ε'))) / ε'⌉₊ + 1
  refine ⟨k, le_rfl, ?_⟩
  have h1m : 0 < 1 - ε' := sub_pos.mpr h1
  have hprod : 0 < ε' * (1 - ε') := mul_pos h0 h1m
  have h1_le_exp : 1 - ε' ≤ Real.exp (-ε') := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-ε')
  have hpow_le : (1 - ε') ^ k ≤ Real.exp (-((k : ℝ) * ε')) := by
    calc
      (1 - ε') ^ k ≤ (Real.exp (-ε')) ^ k :=
        pow_le_pow_left₀ (le_of_lt h1m) h1_le_exp k
      _ = Real.exp ((k : ℝ) * (-ε')) := (Real.exp_nat_mul (-ε') k).symm
      _ = Real.exp (-((k : ℝ) * ε')) := by ring_nf
  have hk_gt : Real.log (19 / (ε' * (1 - ε'))) / ε' < (k : ℝ) := by
    have hle : Real.log (19 / (ε' * (1 - ε'))) / ε' ≤
        (⌈Real.log (19 / (ε' * (1 - ε'))) / ε'⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (k : ℝ) = (⌈Real.log (19 / (ε' * (1 - ε'))) / ε'⌉₊ : ℝ) + 1 := by simp [k]
    linarith
  have hmul_gt : Real.log (19 / (ε' * (1 - ε'))) < (k : ℝ) * ε' := (div_lt_iff₀ h0).mp hk_gt
  have hexp_lt : Real.exp (-((k : ℝ) * ε')) < ε' * (1 - ε') / 19 := by
    have hlog_eq : Real.log (ε' * (1 - ε') / 19) = -Real.log (19 / (ε' * (1 - ε'))) := by
      rw [Real.log_div (ne_of_gt hprod) (by norm_num),
        Real.log_div (by norm_num) (ne_of_gt hprod)]
      ring
    calc
      Real.exp (-((k : ℝ) * ε')) < Real.exp (-Real.log (19 / (ε' * (1 - ε')))) :=
        Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (Real.log (ε' * (1 - ε') / 19)) := by rw [hlog_eq]
      _ = ε' * (1 - ε') / 19 := Real.exp_log (div_pos hprod (by norm_num))
  exact lt_of_le_of_lt hpow_le hexp_lt

theorem dlaNumIters_spec {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' < 1) :
    (1 - ε') ^ dlaNumIters ε' < ε' * (1 - ε') / 19 := by
  obtain ⟨k, _, hk⟩ := exists_pow_lt_dla_ratio h0 h1
  have hex : ∃ k : ℕ, (1 - ε') ^ k < ε' * (1 - ε') / 19 := ⟨k, hk⟩
  unfold dlaNumIters
  simp only [hex, ↓reduceDIte]
  exact @Nat.find_spec _ (Classical.decPred _) hex

theorem dlaNumIters_le_ceil {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' < 1) :
    dlaNumIters ε' ≤ ⌈Real.log (19 / (ε' * (1 - ε'))) / ε'⌉₊ + 1 := by
  obtain ⟨k, hkle, hk⟩ := exists_pow_lt_dla_ratio h0 h1
  have hex : ∃ k : ℕ, (1 - ε') ^ k < ε' * (1 - ε') / 19 := ⟨k, hk⟩
  unfold dlaNumIters
  simp only [hex, ↓reduceDIte]
  exact le_trans (@Nat.find_min' _ (Classical.decPred _) hex _ hk) hkle

theorem dlaNumIters_pos {ε' : ℝ} (h0 : 0 < ε') (h1 : ε' < 1) :
    0 < dlaNumIters ε' := by
  have hspec := dlaNumIters_spec h0 h1
  by_contra h0'
  have hzero : dlaNumIters ε' = 0 := by omega
  rw [hzero, pow_zero] at hspec
  nlinarith

theorem dlaTheta_nonneg {Γ ε' B : ℝ} (hΓ : 0 ≤ Γ) (h0 : 0 < ε') (h1 : ε' < 1) (hB : 0 < B)
    (k : ℕ) :
    0 ≤ dlaTheta Γ ε' B k := by
  unfold dlaTheta dlaThetaInit
  have h1m : 0 ≤ 1 - ε' := by linarith
  positivity

theorem dlaTheta_pos {Γ ε' B : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ε') (h1 : ε' < 1) (hB : 0 < B)
    (k : ℕ) :
    0 < dlaTheta Γ ε' B k := by
  unfold dlaTheta dlaThetaInit
  have h1m : 0 < 1 - ε' := sub_pos.mpr h1
  positivity

theorem dlaTheta_antitone {Γ ε' B : ℝ} (hΓ : 0 ≤ Γ) (h0 : 0 < ε') (h1 : ε' < 1) (hB : 0 < B)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    dlaTheta Γ ε' B k₂ ≤ dlaTheta Γ ε' B k₁ := by
  unfold dlaTheta dlaThetaInit
  have hinit : 0 ≤ 19 * Γ / (6 * ε' * B) := by positivity
  have hpow : (1 - ε') ^ k₂ ≤ (1 - ε') ^ k₁ :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hk
  exact mul_le_mul_of_nonneg_right hpow hinit

theorem dlaTheta_succ {Γ ε' B : ℝ} (k : ℕ) :
    dlaTheta Γ ε' B (k + 1) = (1 - ε') * dlaTheta Γ ε' B k := by
  unfold dlaTheta
  rw [pow_succ]
  ring

theorem dlaTheta_last_lt {Γ ε' B : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ε') (h1 : ε' < 1) (hB : 0 < B) :
    dlaTheta Γ ε' B (dlaNumIters ε' - 1) < Γ / (6 * B) := by
  have hpos := dlaNumIters_pos h0 h1
  have hspec := dlaNumIters_spec h0 h1
  have h1m : 0 < 1 - ε' := sub_pos.mpr h1
  have hsucc : dlaNumIters ε' - 1 + 1 = dlaNumIters ε' := by omega
  have hpow : (1 - ε') ^ (dlaNumIters ε' - 1) < ε' / 19 := by
    have h1' : (1 - ε') ^ (dlaNumIters ε' - 1) * (1 - ε') < (ε' / 19) * (1 - ε') := by
      rw [← pow_succ, hsucc]
      linarith
    exact lt_of_mul_lt_mul_right h1' (le_of_lt h1m)
  unfold dlaTheta dlaThetaInit
  have hinit : 0 < 19 * Γ / (6 * ε' * B) := by positivity
  calc
    (1 - ε') ^ (dlaNumIters ε' - 1) * (19 * Γ / (6 * ε' * B))
      < (ε' / 19) * (19 * Γ / (6 * ε' * B)) :=
        mul_lt_mul_of_pos_right hpow hinit
    _ = Γ / (6 * B) := by
        field_simp [ne_of_gt h0, ne_of_gt hB]

theorem dlaTheta_ge_of_lt {Γ ε' B : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ε') (h1 : ε' < 1) (hB : 0 < B)
    {k : ℕ} (hk : k < dlaNumIters ε') :
    Γ * (1 - ε') / (6 * B) ≤ dlaTheta Γ ε' B k := by
  classical
  obtain ⟨m, _, hm⟩ := exists_pow_lt_dla_ratio h0 h1
  have hex : ∃ m : ℕ, (1 - ε') ^ m < ε' * (1 - ε') / 19 := ⟨m, hm⟩
  have hnot : ¬ ((1 - ε') ^ k < ε' * (1 - ε') / 19) := by
    unfold dlaNumIters at hk
    simp only [hex, ↓reduceDIte] at hk
    exact Nat.find_min hex hk
  push Not at hnot
  unfold dlaTheta dlaThetaInit
  have hinit : 0 < 19 * Γ / (6 * ε' * B) := by positivity
  calc
    Γ * (1 - ε') / (6 * B)
      = (ε' * (1 - ε') / 19) * (19 * Γ / (6 * ε' * B)) := by
          field_simp [ne_of_gt h0, ne_of_gt hB]
    _ ≤ (1 - ε') ^ k * (19 * Γ / (6 * ε' * B)) :=
          mul_le_mul_of_nonneg_right hnot (le_of_lt hinit)

/-! ## Prefix selection and single-element Phase 2 augmentation -/

/-- Largest prefix index `i ≤ l.length` such that `c(prefixFinset l i) ≤ limit`. -/
noncomputable def bestPrefixIdx {α : Type*} [DecidableEq α]
    (c : α → ℝ) (limit : ℝ) (l : List α) : ℕ :=
  if h : ((Finset.range (l.length + 1)).filter
      (fun i => modularSum c (prefixFinset l i) ≤ limit)).Nonempty then
    ((Finset.range (l.length + 1)).filter
      (fun i => modularSum c (prefixFinset l i) ≤ limit)).max' h
  else
    0

/-- Longest prefix `prefixFinset l (bestPrefixIdx c limit l)` with cost at most `limit`. -/
noncomputable def bestPrefix {α : Type*} [DecidableEq α]
    (c : α → ℝ) (limit : ℝ) (l : List α) : Finset α :=
  prefixFinset l (bestPrefixIdx c limit l)

theorem bestPrefix_eq {α : Type*} [DecidableEq α] (c : α → ℝ) (limit : ℝ) (l : List α) :
    bestPrefix c limit l = prefixFinset l (bestPrefixIdx c limit l) := by rfl

theorem bestPrefixIdx_le_length {α : Type*} [DecidableEq α]
    (c : α → ℝ) (limit : ℝ) (l : List α) :
    bestPrefixIdx c limit l ≤ l.length := by
  unfold bestPrefixIdx
  split_ifs with h
  · have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
    omega
  · exact Nat.zero_le _

theorem bestPrefix_subset {α : Type*} [DecidableEq α]
    (c : α → ℝ) (limit : ℝ) (l : List α) :
    bestPrefix c limit l ⊆ l.toFinset :=
  prefixFinset_subset_toFinset l _

theorem bestPrefix_cost_le {α : Type*} [DecidableEq α]
    (c : α → ℝ) {limit : ℝ} (hlim : 0 ≤ limit) (l : List α) :
    modularSum c (bestPrefix c limit l) ≤ limit := by
  have h0 : 0 ∈ (Finset.range (l.length + 1)).filter
      (fun i => modularSum c (prefixFinset l i) ≤ limit) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      by simp [modularSum, hlim]⟩
  have hne : ((Finset.range (l.length + 1)).filter
      (fun i => modularSum c (prefixFinset l i) ≤ limit)).Nonempty := ⟨0, h0⟩
  unfold bestPrefix bestPrefixIdx
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

theorem bestPrefixIdx_eq_length_of_cost_le {α : Type*} [DecidableEq α]
    {c : α → ℝ} {limit : ℝ} {l : List α} (hcost : modularSum c l.toFinset ≤ limit) :
    bestPrefixIdx c limit l = l.length := by
  have hlen : l.length ∈ (Finset.range (l.length + 1)).filter
      (fun i => modularSum c (prefixFinset l i) ≤ limit) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      by simpa using hcost⟩
  have hne : ((Finset.range (l.length + 1)).filter
      (fun i => modularSum c (prefixFinset l i) ≤ limit)).Nonempty := ⟨l.length, hlen⟩
  apply le_antisymm (bestPrefixIdx_le_length c limit l)
  unfold bestPrefixIdx
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ l.length hlen

theorem bestPrefix_eq_toFinset_of_cost_le {α : Type*} [DecidableEq α]
    {c : α → ℝ} {limit : ℝ} {l : List α} (hcost : modularSum c l.toFinset ≤ limit) :
    bestPrefix c limit l = l.toFinset := by
  simp [bestPrefix, bestPrefixIdx_eq_length_of_cost_le hcost]

theorem bestPrefixIdx_lt_of_limit_lt_cost {α : Type*} [DecidableEq α]
    {c : α → ℝ} {limit : ℝ} {l : List α} (hlim : 0 ≤ limit)
    (hgt : limit < modularSum c l.toFinset) :
    bestPrefixIdx c limit l < l.length ∧
      limit < modularSum c (prefixFinset l (bestPrefixIdx c limit l + 1)) := by
  have hle := bestPrefixIdx_le_length c limit l
  have hcost := bestPrefix_cost_le c hlim l
  have hlt : bestPrefixIdx c limit l < l.length := by
    by_contra hge
    have heq : bestPrefixIdx c limit l = l.length := by omega
    have : modularSum c l.toFinset ≤ limit := by
      simpa [bestPrefix, heq] using hcost
    linarith
  refine ⟨hlt, ?_⟩
  by_contra hnot
  push Not at hnot
  have hmem : bestPrefixIdx c limit l + 1 ∈ (Finset.range (l.length + 1)).filter
      (fun i => modularSum c (prefixFinset l i) ≤ limit) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
  have hne : ((Finset.range (l.length + 1)).filter
      (fun i => modularSum c (prefixFinset l i) ≤ limit)).Nonempty := ⟨_, hmem⟩
  have hmax : bestPrefixIdx c limit l + 1 ≤ bestPrefixIdx c limit l := by
    conv_rhs => unfold bestPrefixIdx
    simp only [hne, ↓reduceDIte]
    exact Finset.le_max' _ _ hmem
  omega

/-- Scan feasible candidate extensions `insert e base` to maximize `f (insert e base)`. -/
noncomputable def scanBestAdd {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (base : Finset α) (best : Finset α) (bestVal : ℝ) : List α → Finset α × ℝ
  | [] => (best, bestVal)
  | e :: rest =>
      let cand := insert e base
      let v := f cand
      if bestVal < v then
        scanBestAdd f base cand v rest
      else
        scanBestAdd f base best bestVal rest

/-- Feasible one-element augmentation `base ∪ {e_max}` maximizing `f (base ∪ {e})` over
`e ∈ u` with `c(base ∪ {e}) ≤ B` (defaulting to `base` if no element of `u` fits). -/
noncomputable def bestAdd {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (u : List α) (base : Finset α) : Finset α × ℝ :=
  match u.filter (fun e => decide (modularSum c (insert e base) ≤ B)) with
  | [] => (base, f base)
  | e :: rest => scanBestAdd f base (insert e base) (f (insert e base)) rest

/-- Monadic version of `scanBestAdd`. -/
noncomputable def scanBestAddM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (base : Finset α) (best : Finset α) (bestVal : ℝ) :
    List α → m (Finset α × ℝ)
  | [] => pure (best, bestVal)
  | e :: rest => do
      let cand := insert e base
      let v ← evalSet cand
      if bestVal < v then
        scanBestAddM evalSet base cand v rest
      else
        scanBestAddM evalSet base best bestVal rest

/-- Monadic version of `bestAdd`. -/
noncomputable def bestAddM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B : ℝ) (u : List α) (base : Finset α) :
    m (Finset α × ℝ) :=
  match u.filter (fun e => decide (modularSum c (insert e base) ≤ B)) with
  | [] => do
      let v ← evalSet base
      pure (base, v)
  | e :: rest => do
      let cand := insert e base
      let v ← evalSet cand
      scanBestAddM evalSet base cand v rest

private theorem scanBestAdd_props {α : Type*} [DecidableEq α] (f : Finset α → ℝ)
    (base best : Finset α) (rest : List α) :
    (scanBestAdd f base best (f best) rest).2 = f (scanBestAdd f base best (f best) rest).1 ∧
    f best ≤ (scanBestAdd f base best (f best) rest).2 ∧
    (∀ e ∈ rest, f (insert e base) ≤ (scanBestAdd f base best (f best) rest).2) ∧
    ((scanBestAdd f base best (f best) rest).1 = best ∨
      ∃ e ∈ rest, (scanBestAdd f base best (f best) rest).1 = insert e base) := by
  induction rest generalizing best with
  | nil => simp [scanBestAdd]
  | cons e rest ih =>
      simp only [scanBestAdd]
      split_ifs with h
      · obtain ⟨h1, h2, h3, h4⟩ := ih (insert e base)
        refine ⟨h1, le_trans (le_of_lt h) h2, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact h2
          · exact h3 x hx'
        · rcases h4 with heq | ⟨x, hx, heq⟩
          · exact Or.inr ⟨e, List.mem_cons_self, heq⟩
          · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, heq⟩
      · push Not at h
        obtain ⟨h1, h2, h3, h4⟩ := ih best
        refine ⟨h1, h2, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_trans h h2
          · exact h3 x hx'
        · rcases h4 with heq | ⟨x, hx, heq⟩
          · exact Or.inl heq
          · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, heq⟩

theorem bestAdd_snd {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (u : List α) (base : Finset α) :
    (bestAdd f c B u base).2 = f (bestAdd f c B u base).1 := by
  unfold bestAdd
  cases h : u.filter (fun e => decide (modularSum c (insert e base) ≤ B)) with
  | nil => rfl
  | cons e rest => exact (scanBestAdd_props f base (insert e base) rest).1

theorem bestAdd_ge {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) {u : List α} {base : Finset α} {e : α}
    (he : e ∈ u) (hcost : modularSum c (insert e base) ≤ B) :
    f (insert e base) ≤ f (bestAdd f c B u base).1 := by
  rw [← bestAdd_snd f c B u base]
  have hmem : e ∈ u.filter (fun x => decide (modularSum c (insert x base) ≤ B)) :=
    List.mem_filter.mpr ⟨he, decide_eq_true hcost⟩
  unfold bestAdd
  cases h : u.filter (fun x => decide (modularSum c (insert x base) ≤ B)) with
  | nil => rw [h] at hmem; simp at hmem
  | cons a rest =>
      rw [h] at hmem
      have hprops := scanBestAdd_props f base (insert a base) rest
      rcases List.mem_cons.mp hmem with rfl | he'
      · exact hprops.2.1
      · exact hprops.2.2.1 e he'

theorem bestAdd_feasible {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) {u : List α} {base : Finset α}
    (hsub : base ⊆ u.toFinset) (hcost : modularSum c base ≤ B) :
    (bestAdd f c B u base).1 ⊆ u.toFinset ∧
      modularSum c (bestAdd f c B u base).1 ≤ B := by
  unfold bestAdd
  cases h : u.filter (fun x => decide (modularSum c (insert x base) ≤ B)) with
  | nil => exact ⟨hsub, hcost⟩
  | cons a rest =>
      have hprops := (scanBestAdd_props f base (insert a base) rest).2.2.2
      have hmem_filt : ∀ x, x = a ∨ x ∈ rest →
          x ∈ u ∧ modularSum c (insert x base) ≤ B := by
        intro x hx
        have hxf : x ∈ u.filter (fun y => decide (modularSum c (insert y base) ≤ B)) := by
          rw [h]
          rcases hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hx'
        have := List.mem_filter.mp hxf
        exact ⟨this.1, of_decide_eq_true this.2⟩
      rcases hprops with heq | ⟨x, hx, heq⟩
      · rw [heq]
        obtain ⟨ha_u, ha_c⟩ := hmem_filt a (Or.inl rfl)
        exact ⟨Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr ha_u, hsub⟩, ha_c⟩
      · rw [heq]
        obtain ⟨hx_u, hx_c⟩ := hmem_filt x (Or.inr hx)
        exact ⟨Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr hx_u, hsub⟩, hx_c⟩

theorem bestAdd_eq_base_or_insert {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (u : List α) (base : Finset α) :
    (bestAdd f c B u base).1 = base ∨
      ∃ e ∈ u, modularSum c (insert e base) ≤ B ∧ (bestAdd f c B u base).1 = insert e base := by
  unfold bestAdd
  cases h : u.filter (fun x => decide (modularSum c (insert x base) ≤ B)) with
  | nil => exact Or.inl rfl
  | cons a rest =>
      have hprops := (scanBestAdd_props f base (insert a base) rest).2.2.2
      rcases hprops with heq | ⟨x, hx, heq⟩
      · have haf : a ∈ u.filter (fun y => decide (modularSum c (insert y base) ≤ B)) := by
          rw [h]; exact List.mem_cons_self
        have := List.mem_filter.mp haf
        exact Or.inr ⟨a, this.1, of_decide_eq_true this.2, heq⟩
      · have hxf : x ∈ u.filter (fun y => decide (modularSum c (insert y base) ≤ B)) := by
          rw [h]; exact List.mem_cons_of_mem _ hx
        have := List.mem_filter.mp hxf
        exact Or.inr ⟨x, this.1, of_decide_eq_true this.2, heq⟩

private theorem eval_scanBestAddM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (base best : Finset α) (bestVal : ℝ) (rest : List α) :
    (scanBestAddM ValueQuery.ask base best bestVal rest).eval oracle =
      scanBestAdd (fun S => oracle (.value S)) base best bestVal rest := by
  induction rest generalizing best bestVal with
  | nil => simp [scanBestAddM, scanBestAdd]
  | cons e rest ih =>
      simp only [scanBestAddM, scanBestAdd, FreeM.eval_bind, ValueQuery.eval_ask]
      by_cases h : bestVal < oracle (.value (insert e base))
      · simp only [h, ↓reduceIte]; exact ih (insert e base) (oracle (.value (insert e base)))
      · simp only [h, ↓reduceIte]; exact ih best bestVal

theorem eval_bestAddM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (c : α → ℝ) (B : ℝ) (u : List α) (base : Finset α) :
    (bestAddM ValueQuery.ask c B u base).eval oracle =
      bestAdd (fun S => oracle (.value S)) c B u base := by
  unfold bestAddM bestAdd
  cases h : u.filter (fun e => decide (modularSum c (insert e base) ≤ B)) with
  | nil =>
      simp only [FreeM.eval_bind, ValueQuery.eval_ask, FreeM.eval_pure]
  | cons e rest =>
      simp only [FreeM.eval_bind, ValueQuery.eval_ask]
      exact eval_scanBestAddM oracle base (insert e base) (oracle (.value (insert e base))) rest

private theorem countQueries_scanBestAddM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (base best : Finset α) (bestVal : ℝ) (rest : List α) :
    (scanBestAddM ValueQuery.ask base best bestVal rest).countQueries oracle = rest.length := by
  induction rest generalizing best bestVal with
  | nil => simp [scanBestAddM]
  | cons e rest ih =>
      simp only [scanBestAddM, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
        ValueQuery.eval_ask, List.length_cons]
      by_cases h : bestVal < oracle (.value (insert e base))
      · simp only [h, ↓reduceIte, ih, Nat.add_comm]
      · simp only [h, ↓reduceIte, ih, Nat.add_comm]

theorem countQueries_bestAddM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (c : α → ℝ) (B : ℝ) (u : List α) (base : Finset α) :
    (bestAddM ValueQuery.ask c B u base).countQueries oracle ≤ u.length + 1 := by
  unfold bestAddM
  have hlen : (u.filter (fun e => decide (modularSum c (insert e base) ≤ B))).length ≤ u.length :=
    List.length_filter_le _ _
  cases h : u.filter (fun e => decide (modularSum c (insert e base) ≤ B)) with
  | nil =>
      simp only [FreeM.countQueries_bind, ValueQuery.countQueries_ask, FreeM.countQueries_pure]
      omega
  | cons e rest =>
      rw [h, List.length_cons] at hlen
      simp only [FreeM.countQueries_bind, ValueQuery.countQueries_ask, ValueQuery.eval_ask,
        countQueries_scanBestAddM]
      omega

theorem evalRandProg_scanBestAddM {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (base best : Finset α) (bestVal : ℝ) (rest : List α) :
    evalRandProg f (scanBestAddM askVal base best bestVal rest) =
      PMF.pure (scanBestAdd f base best bestVal rest) := by
  induction rest generalizing best bestVal with
  | nil => simp [scanBestAddM, scanBestAdd]
  | cons e rest ih =>
      simp only [scanBestAddM, scanBestAdd, evalRandProg_bind, evalRandProg_askVal, PMF.pure_bind]
      by_cases h : bestVal < f (insert e base)
      · simp only [h, ↓reduceIte]; exact ih (insert e base) (f (insert e base))
      · simp only [h, ↓reduceIte]; exact ih best bestVal

theorem evalRandProg_bestAddM {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (u : List α) (base : Finset α) :
    evalRandProg f (bestAddM askVal c B u base) = PMF.pure (bestAdd f c B u base) := by
  unfold bestAddM bestAdd
  cases h : u.filter (fun e => decide (modularSum c (insert e base) ≤ B)) with
  | nil =>
      simp only [evalRandProg_bind, evalRandProg_askVal, evalRandProg_pure, PMF.pure_bind]
  | cons e rest =>
      simp only [evalRandProg_bind, evalRandProg_askVal, PMF.pure_bind]
      exact evalRandProg_scanBestAddM f base (insert e base) (f (insert e base)) rest

theorem maxValueQueries_scanBestAddM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (base best : Finset α) (bestVal : ℝ) (rest : List α) :
    maxValueQueries oracle (scanBestAddM askVal base best bestVal rest) ≤ rest.length := by
  induction rest generalizing best bestVal with
  | nil => simp [scanBestAddM]
  | cons e rest ih =>
      simp only [scanBestAddM, List.length_cons]
      refine le_trans (maxValueQueries_bind_le oracle _ _ rest.length fun v => by
        split_ifs <;> exact ih _ _) ?_
      simp [Nat.add_comm]

theorem maxValueQueries_bestAddM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (c : α → ℝ) (B : ℝ) (u : List α) (base : Finset α) :
    maxValueQueries oracle (bestAddM askVal c B u base) ≤ u.length + 1 := by
  unfold bestAddM
  have hlen : (u.filter (fun e => decide (modularSum c (insert e base) ≤ B))).length ≤ u.length :=
    List.length_filter_le _ _
  cases h : u.filter (fun e => decide (modularSum c (insert e base) ≤ B)) with
  | nil =>
      refine le_trans (maxValueQueries_bind_le oracle _ _ 0 fun _ => by simp) ?_
      simp
  | cons e rest =>
      rw [h, List.length_cons] at hlen
      refine le_trans (maxValueQueries_bind_le oracle _ _ rest.length fun v =>
        maxValueQueries_scanBestAddM oracle base (insert e base) v rest) ?_
      simp; omega

/-! ## Algorithm 3 (`DLA`): pure specification and value-oracle query tree -/

/-- One element step of Phase 1 in Algorithm 3 (`DLA`, `main.tex:355-361`). -/
noncomputable def dlaStep {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B θ : ℝ) (e : α) (st : List α × List α) : List α × List α :=
  let X := st.1.toFinset
  let Y := st.2.toFinset
  if e ∈ X ∨ e ∈ Y then
    st
  else
    let canX := modularSum c (insert e X) ≤ B ∧ θ ≤ marginalGain f X e / c e
    let canY := modularSum c (insert e Y) ≤ B ∧ θ ≤ marginalGain f Y e / c e
    if canX ∧ canY then
      if marginalGain f Y e / c e ≤ marginalGain f X e / c e then
        (st.1 ++ [e], st.2)
      else
        (st.1, st.2 ++ [e])
    else if canX then
      (st.1 ++ [e], st.2)
    else if canY then
      (st.1, st.2 ++ [e])
    else
      st

/-- One full pass over `rem` at threshold `θ` during Phase 1 of Algorithm 3 (`DLA`). -/
noncomputable def dlaPass {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B θ : ℝ) : List α → List α × List α → List α × List α
  | [], st => st
  | e :: rest, st => dlaPass f c B θ rest (dlaStep f c B θ e st)

/-- State `(xl, yl)` after `k` threshold iterations (`0, 1, ..., k - 1`) of Phase 1 of `DLA`. -/
noncomputable def dlaPhase1Loop {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B Γ ε' : ℝ) (u : List α) : ℕ → List α × List α
  | 0 => ([], [])
  | k + 1 => dlaPass f c B (dlaTheta Γ ε' B k) u (dlaPhase1Loop f c B Γ ε' u k)

/-- Final Phase 1 ordered lists `(X, Y)` of Algorithm 3 (`DLA`). -/
noncomputable def dlaPhase1 {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B Γ ε' : ℝ) (u : List α) : List α × List α :=
  dlaPhase1Loop f c B Γ ε' u (dlaNumIters ε')

/-- Phase 2 candidate `X_{(l)}` for bracket index `l` (`main.tex:368,372,376`). -/
noncomputable def dlaCandX {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B ε' : ℝ) (u xl : List α) (l : ℕ) : Finset α :=
  (bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ l) xl)).1

/-- Phase 2 candidate `Y_{(l)}` for bracket index `l` (`main.tex:370,374,377`). -/
noncomputable def dlaCandY {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B ε' : ℝ) (u yl : List α) (l : ℕ) : Finset α :=
  (bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ l) yl)).1

/-- Scan Phase 2 brackets `0, ..., n - 1`, maintaining the highest-value candidate. -/
noncomputable def dlaPhase2Scan {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B ε' : ℝ) (u xl yl : List α) : ℕ → Finset α × ℝ → Finset α × ℝ
  | 0, best => best
  | n + 1, best =>
      let prev := dlaPhase2Scan f c B ε' u xl yl n best
      let (cx, vx) := bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) xl)
      let prev1 := if prev.2 < vx then (cx, vx) else prev
      let (cy, vy) := bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) yl)
      if prev1.2 < vy then (cy, vy) else prev1

/-- Pure deterministic Algorithm 3 (`DLA`, `alg:dla`, `main.tex:344-384`). -/
noncomputable def dlaAlg {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) : Finset α :=
  let u := xs.eraseDups
  let S' := laAlg f c B xs
  let Γ := f S'
  let ε' := dlaEps' ε
  let (xl, yl) := dlaPhase1 f c B Γ ε' u
  let best0 := (S', Γ)
  let best1 := if best0.2 < f xl.toFinset then (xl.toFinset, f xl.toFinset) else best0
  let best2 := if best1.2 < f yl.toFinset then (yl.toFinset, f yl.toFinset) else best1
  (dlaPhase2Scan f c B ε' u xl yl (dlaDelta ε' + 1) best2).1

theorem dlaStep_eq {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B θ : ℝ) (e : α) (st : List α × List α) :
    dlaStep f c B θ e st =
      let X := st.1.toFinset
      let Y := st.2.toFinset
      if e ∈ X ∨ e ∈ Y then st
      else
        let canX := modularSum c (insert e X) ≤ B ∧ θ ≤ marginalGain f X e / c e
        let canY := modularSum c (insert e Y) ≤ B ∧ θ ≤ marginalGain f Y e / c e
        if canX ∧ canY then
          if marginalGain f Y e / c e ≤ marginalGain f X e / c e then
            (st.1 ++ [e], st.2)
          else (st.1, st.2 ++ [e])
        else if canX then (st.1 ++ [e], st.2)
        else if canY then (st.1, st.2 ++ [e])
        else st := by rfl

@[simp] theorem dlaPass_nil {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B θ : ℝ) (st : List α × List α) :
    dlaPass f c B θ [] st = st := by rfl

theorem dlaPass_cons {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B θ : ℝ) (e : α) (rest : List α) (st : List α × List α) :
    dlaPass f c B θ (e :: rest) st = dlaPass f c B θ rest (dlaStep f c B θ e st) := by rfl

@[simp] theorem dlaPhase1Loop_zero {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B Γ ε' : ℝ) (u : List α) :
    dlaPhase1Loop f c B Γ ε' u 0 = ([], []) := by rfl

theorem dlaPhase1Loop_succ {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B Γ ε' : ℝ) (u : List α) (k : ℕ) :
    dlaPhase1Loop f c B Γ ε' u (k + 1) =
      dlaPass f c B (dlaTheta Γ ε' B k) u (dlaPhase1Loop f c B Γ ε' u k) := by rfl

theorem dlaPhase1_eq {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B Γ ε' : ℝ) (u : List α) :
    dlaPhase1 f c B Γ ε' u = dlaPhase1Loop f c B Γ ε' u (dlaNumIters ε') := by rfl

theorem dlaCandX_eq {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B ε' : ℝ) (u xl : List α) (l : ℕ) :
    dlaCandX f c B ε' u xl l =
      (bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ l) xl)).1 := by rfl

theorem dlaCandY_eq {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B ε' : ℝ) (u yl : List α) (l : ℕ) :
    dlaCandY f c B ε' u yl l =
      (bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ l) yl)).1 := by rfl

@[simp] theorem dlaPhase2Scan_zero {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B ε' : ℝ) (u xl yl : List α) (best : Finset α × ℝ) :
    dlaPhase2Scan f c B ε' u xl yl 0 best = best := by rfl

theorem dlaPhase2Scan_succ {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ)
    (B ε' : ℝ) (u xl yl : List α) (n : ℕ) (best : Finset α × ℝ) :
    dlaPhase2Scan f c B ε' u xl yl (n + 1) best =
      let prev := dlaPhase2Scan f c B ε' u xl yl n best
      let (cx, vx) := bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) xl)
      let prev1 := if prev.2 < vx then (cx, vx) else prev
      let (cy, vy) := bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) yl)
      if prev1.2 < vy then (cy, vy) else prev1 := by rfl

theorem dlaAlg_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) :
    dlaAlg f c B xs ε =
      let u := xs.eraseDups
      let S' := laAlg f c B xs
      let Γ := f S'
      let ε' := dlaEps' ε
      let (xl, yl) := dlaPhase1 f c B Γ ε' u
      let best0 := (S', Γ)
      let best1 := if best0.2 < f xl.toFinset then (xl.toFinset, f xl.toFinset) else best0
      let best2 := if best1.2 < f yl.toFinset then (yl.toFinset, f yl.toFinset) else best1
      (dlaPhase2Scan f c B ε' u xl yl (dlaDelta ε' + 1) best2).1 := by rfl

/-- Monadic pass over `rem` in Phase 1 of Algorithm 3 (`DLA`), caching `(f X, f Y)`. -/
noncomputable def dlaPassM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B θ : ℝ) :
    List α → List α × List α × ℝ × ℝ → m (List α × List α × ℝ × ℝ)
  | [], st => pure st
  | e :: rest, (xl, yl, vx, vy) => do
      let X := xl.toFinset
      let Y := yl.toFinset
      if e ∈ X ∨ e ∈ Y then
        dlaPassM evalSet c B θ rest (xl, yl, vx, vy)
      else
        let vx' ← evalSet (insert e X)
        let vy' ← evalSet (insert e Y)
        let gx := (vx' - vx) / c e
        let gy := (vy' - vy) / c e
        let canX := modularSum c (insert e X) ≤ B ∧ θ ≤ gx
        let canY := modularSum c (insert e Y) ≤ B ∧ θ ≤ gy
        let next :=
          if canX ∧ canY then
            if gy ≤ gx then (xl ++ [e], yl, vx', vy) else (xl, yl ++ [e], vx, vy')
          else if canX then
            (xl ++ [e], yl, vx', vy)
          else if canY then
            (xl, yl ++ [e], vx, vy')
          else
            (xl, yl, vx, vy)
        dlaPassM evalSet c B θ rest next

/-- Monadic Phase 1 loop of Algorithm 3 (`DLA`) over `k` threshold rounds. -/
noncomputable def dlaPhase1LoopM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α) :
    ℕ → m (List α × List α × ℝ × ℝ)
  | 0 => do
      let v0 ← evalSet ∅
      pure ([], [], v0, v0)
  | k + 1 => do
      let st ← dlaPhase1LoopM evalSet c B Γ ε' u k
      dlaPassM evalSet c B (dlaTheta Γ ε' B k) u st

/-- Monadic Phase 2 scan of Algorithm 3 (`DLA`). -/
noncomputable def dlaPhase2ScanM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B ε' : ℝ) (u xl yl : List α) :
    ℕ → Finset α × ℝ → m (Finset α × ℝ)
  | 0, best => pure best
  | n + 1, best => do
      let prev ← dlaPhase2ScanM evalSet c B ε' u xl yl n best
      let (cx, vx) ← bestAddM evalSet c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) xl)
      let prev1 := if prev.2 < vx then (cx, vx) else prev
      let (cy, vy) ← bestAddM evalSet c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) yl)
      pure (if prev1.2 < vy then (cy, vy) else prev1)

/-- Value-oracle query program for Algorithm 3 (`DLA`) in `FreeM (ValueQuery α ℝ)`. -/
noncomputable def dlaQuery {α : Type} [DecidableEq α]
    (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) : FreeM (ValueQuery α ℝ) (Finset α) := do
  let u := xs.eraseDups
  let S' ← laQuery c B xs
  let Γ ← ValueQuery.ask S'
  let ε' := dlaEps' ε
  let (xl, yl, vx, vy) ← dlaPhase1LoopM ValueQuery.ask c B Γ ε' u (dlaNumIters ε')
  let best0 := (S', Γ)
  let best1 := if best0.2 < vx then (xl.toFinset, vx) else best0
  let best2 := if best1.2 < vy then (yl.toFinset, vy) else best1
  let res ← dlaPhase2ScanM ValueQuery.ask c B ε' u xl yl (dlaDelta ε' + 1) best2
  pure res.1

/-! ## Query-tree equivalence and `O(n log(1 / ε) / ε)` query complexity (Theorem 3) -/

private theorem eval_dlaPassM_branch {α : Type}
    (P : List α × List α × ℝ × ℝ → List α × List α → Prop)
    (xl yl : List α) (e : α) (vx vy vx' vy' ce θ : ℝ) (okX okY : Prop)
    [Decidable okX] [Decidable okY]
    (hX : P (xl ++ [e], yl, vx', vy) (xl ++ [e], yl))
    (hY : P (xl, yl ++ [e], vx, vy') (xl, yl ++ [e]))
    (hN : P (xl, yl, vx, vy) (xl, yl)) :
    let gx := (vx' - vx) / ce
    let gy := (vy' - vy) / ce
    let canX := okX ∧ θ ≤ gx
    let canY := okY ∧ θ ≤ gy
    P (if canX ∧ canY then
         if gy ≤ gx then (xl ++ [e], yl, vx', vy) else (xl, yl ++ [e], vx, vy')
       else if canX then (xl ++ [e], yl, vx', vy)
       else if canY then (xl, yl ++ [e], vx, vy')
       else (xl, yl, vx, vy))
      (if canX ∧ canY then
         if gy ≤ gx then (xl ++ [e], yl) else (xl, yl ++ [e])
       else if canX then (xl ++ [e], yl)
       else if canY then (xl, yl ++ [e])
       else (xl, yl)) := by
  dsimp only
  split_ifs <;> assumption

private theorem eval_dlaPassM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B θ : ℝ)
    (rem : List α) (xl yl : List α) :
    let f := fun S => oracle (.value S)
    let res :=
      (dlaPassM ValueQuery.ask c B θ rem (xl, yl, f xl.toFinset, f yl.toFinset)).eval oracle
    let p := dlaPass f c B θ rem (xl, yl)
    res.1 = p.1 ∧ res.2.1 = p.2 ∧ res.2.2.1 = f p.1.toFinset ∧ res.2.2.2 = f p.2.toFinset := by
  induction rem generalizing xl yl with
  | nil => simp [dlaPassM, dlaPass]
  | cons e rest ih =>
      dsimp only
      rw [dlaPassM, dlaPass, dlaStep]
      dsimp only [marginalGain]
      by_cases hmem : e ∈ xl.toFinset ∨ e ∈ yl.toFinset
      · simp only [hmem, ↓reduceIte]
        exact ih xl yl
      · simp only [hmem, ↓reduceIte, FreeM.eval_bind, ValueQuery.eval_ask]
        have hxl_ins : insert e xl.toFinset = (xl ++ [e]).toFinset := by ext x; simp
        have hyl_ins : insert e yl.toFinset = (yl ++ [e]).toFinset := by ext x; simp
        exact eval_dlaPassM_branch
          (fun a b =>
            let r := (dlaPassM ValueQuery.ask c B θ rest a).eval oracle
            let p := dlaPass (fun S => oracle (.value S)) c B θ rest b
            r.1 = p.1 ∧ r.2.1 = p.2 ∧
              r.2.2.1 = oracle (.value p.1.toFinset) ∧ r.2.2.2 = oracle (.value p.2.toFinset))
          xl yl e (oracle (.value xl.toFinset)) (oracle (.value yl.toFinset))
          (oracle (.value (insert e xl.toFinset))) (oracle (.value (insert e yl.toFinset)))
          (c e) θ (modularSum c (insert e xl.toFinset) ≤ B)
          (modularSum c (insert e yl.toFinset) ≤ B)
          (by rw [hxl_ins]; exact ih (xl ++ [e]) yl)
          (by rw [hyl_ins]; exact ih xl (yl ++ [e]))
          (ih xl yl)

private theorem eval_dlaPhase1LoopM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α)
    (k : ℕ) :
    let f := fun S => oracle (.value S)
    let res := (dlaPhase1LoopM ValueQuery.ask c B Γ ε' u k).eval oracle
    let p := dlaPhase1Loop f c B Γ ε' u k
    res.1 = p.1 ∧ res.2.1 = p.2 ∧ res.2.2.1 = f p.1.toFinset ∧ res.2.2.2 = f p.2.toFinset := by
  induction k with
  | zero => simp [dlaPhase1LoopM, dlaPhase1Loop]
  | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [dlaPhase1LoopM, dlaPhase1Loop, FreeM.eval_bind]
      set st := (dlaPhase1LoopM ValueQuery.ask c B Γ ε' u k).eval oracle
      set p := dlaPhase1Loop (fun S => oracle (.value S)) c B Γ ε' u k
      have hst : st = (p.1, p.2, oracle (.value p.1.toFinset), oracle (.value p.2.toFinset)) := by
        rcases st with ⟨a, b, va, vb⟩
        simp only at h1 h2 h3 h4
        subst h1; subst h2; subst h3; subst h4; rfl
      rw [hst]
      exact eval_dlaPassM oracle c B (dlaTheta Γ ε' B k) u p.1 p.2

private theorem eval_dlaPhase2ScanM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B ε' : ℝ)
    (u xl yl : List α) (n : ℕ) (best : Finset α × ℝ) :
    (dlaPhase2ScanM ValueQuery.ask c B ε' u xl yl n best).eval oracle =
      dlaPhase2Scan (fun S => oracle (.value S)) c B ε' u xl yl n best := by
  induction n with
  | zero => simp [dlaPhase2ScanM, dlaPhase2Scan]
  | succ n ih =>
      simp only [dlaPhase2ScanM, dlaPhase2Scan, FreeM.eval_bind, FreeM.eval_pure, ih, eval_bestAddM]

/-- Evaluating `dlaQuery c B xs ε` against `ValueQuery.oracleOf f` agrees identically with
`dlaAlg f c B xs ε`. -/
theorem eval_dlaQuery_oracleOf {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) :
    (dlaQuery c B xs ε).eval (ValueQuery.oracleOf f) = dlaAlg f c B xs ε := by
  let o : {ι : Type} → ValueQuery α ℝ ι → ι := ValueQuery.oracleOf f
  have hS' : (laQuery c B xs).eval o = laAlg f c B xs := eval_laQuery_oracleOf f c B xs
  simp only [dlaQuery, dlaAlg, dlaPhase1, FreeM.eval_bind, ValueQuery.eval_ask, FreeM.eval_pure]
  change (let u := xs.eraseDups
    let S' := (laQuery c B xs).eval o
    let Γ := o (.value S')
    let ε' := dlaEps' ε
    let st := (dlaPhase1LoopM ValueQuery.ask c B Γ ε' u (dlaNumIters ε')).eval o
    let best0 := (S', Γ)
    let best1 := if best0.2 < st.2.2.1 then (st.1.toFinset, st.2.2.1) else best0
    let best2 := if best1.2 < st.2.2.2 then (st.2.1.toFinset, st.2.2.2) else best1
    ((dlaPhase2ScanM ValueQuery.ask c B ε' u st.1 st.2.1 (dlaDelta ε' + 1) best2).eval o).1) = _
  rw [hS']
  dsimp only
  have hph := eval_dlaPhase1LoopM o c B (f (laAlg f c B xs)) (dlaEps' ε) xs.eraseDups
    (dlaNumIters (dlaEps' ε))
  simp only [o, ValueQuery.oracleOf_value] at hph ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hph
  rw [eval_dlaPhase2ScanM]
  simp only [ValueQuery.oracleOf_value, h1, h2, h3, h4]
  rfl

private theorem countQueries_dlaPassM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B θ : ℝ)
    (rem : List α) (st : List α × List α × ℝ × ℝ) :
    (dlaPassM ValueQuery.ask c B θ rem st).countQueries oracle ≤ 2 * rem.length := by
  induction rem generalizing st with
  | nil => simp [dlaPassM]
  | cons e rest ih =>
      rcases st with ⟨xl, yl, vx, vy⟩
      simp only [dlaPassM, List.length_cons]
      by_cases hmem : e ∈ xl.toFinset ∨ e ∈ yl.toFinset
      · simp only [hmem, ↓reduceIte]
        have := ih (xl, yl, vx, vy)
        omega
      · simp only [hmem, ↓reduceIte, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
          ValueQuery.eval_ask]
        exact le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _) 1) 1) (by omega)

private theorem countQueries_dlaPhase1LoopM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α)
    (k : ℕ) :
    (dlaPhase1LoopM ValueQuery.ask c B Γ ε' u k).countQueries oracle ≤ 1 + 2 * u.length * k := by
  induction k with
  | zero =>
      simp only [dlaPhase1LoopM, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
        FreeM.countQueries_pure, mul_zero, add_zero]
      exact le_rfl
  | succ k ih =>
      simp only [dlaPhase1LoopM, FreeM.countQueries_bind]
      have hpass := countQueries_dlaPassM oracle c B (dlaTheta Γ ε' B k) u
        ((dlaPhase1LoopM ValueQuery.ask c B Γ ε' u k).eval oracle)
      have hmul : 2 * u.length * (k + 1) = 2 * u.length * k + 2 * u.length := by ring
      omega

private theorem countQueries_dlaPhase2ScanM {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B ε' : ℝ)
    (u xl yl : List α) (n : ℕ) (best : Finset α × ℝ) :
    (dlaPhase2ScanM ValueQuery.ask c B ε' u xl yl n best).countQueries oracle ≤
      2 * n * (u.length + 1) := by
  induction n with
  | zero => simp [dlaPhase2ScanM]
  | succ n ih =>
      simp only [dlaPhase2ScanM, FreeM.countQueries_bind, FreeM.countQueries_pure]
      have hx := countQueries_bestAddM oracle c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) xl)
      have hy := countQueries_bestAddM oracle c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) yl)
      have hmul : 2 * (n + 1) * (u.length + 1) = 2 * n * (u.length + 1) + 2 * (u.length + 1) := by
        ring
      omega

/-- **Theorem 3 (Explicit query bound)** (`theo:dla`, `main.tex:401-409`):
exact worst-case value-oracle query count of Algorithm 3 (`DLA`) against any value oracle. -/
theorem dla_theorem_3_queries {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (c : α → ℝ) (B : ℝ) (xs : List α) (ε : ℝ) :
    (dlaQuery c B xs ε).countQueries oracle ≤
      3 * xs.length + 6 + 2 * xs.length * dlaNumIters (dlaEps' ε) +
        2 * (dlaDelta (dlaEps' ε) + 1) * (xs.length + 1) := by
  simp only [dlaQuery, FreeM.countQueries_bind, ValueQuery.countQueries_ask, ValueQuery.eval_ask,
    FreeM.countQueries_pure]
  have hu : xs.eraseDups.length ≤ xs.length := by
    rw [List.length_eraseDups]
    exact List.toFinset_card_le xs
  have hla := la_theorem_1_queries oracle c B xs
  set Γ := oracle (.value ((laQuery c B xs).eval oracle))
  have hp1 := countQueries_dlaPhase1LoopM oracle c B Γ
    (dlaEps' ε) xs.eraseDups (dlaNumIters (dlaEps' ε))
  have hm1 : 2 * xs.eraseDups.length * dlaNumIters (dlaEps' ε) ≤
      2 * xs.length * dlaNumIters (dlaEps' ε) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hu)
  have hm2 : 2 * (dlaDelta (dlaEps' ε) + 1) * (xs.eraseDups.length + 1) ≤
      2 * (dlaDelta (dlaEps' ε) + 1) * (xs.length + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hu 1)
  refine le_trans (Nat.add_le_add hla
    (Nat.add_le_add_left
      (Nat.add_le_add hp1
        (Nat.add_le_add_right
          (countQueries_dlaPhase2ScanM oracle c B (dlaEps' ε) xs.eraseDups _ _ _ _) 0)) 1)) ?_
  omega

/-- Uniform `Cslib.Query.UpperBound` for Algorithm 3 (`DLA`) at any fixed `ε`. -/
theorem dlaQuery_upperBound {α : Type} [DecidableEq α] (c : α → ℝ) (B ε : ℝ) :
    UpperBound (fun xs : List α => dlaQuery c B xs ε) List.length
      (fun n => 3 * n + 6 + 2 * n * dlaNumIters (dlaEps' ε) +
        2 * (dlaDelta (dlaEps' ε) + 1) * (n + 1)) :=
  UpperBound.of_pointwise
    (fun _ _ h => by
      have h1 : 2 * _ * dlaNumIters (dlaEps' ε) ≤ 2 * _ * dlaNumIters (dlaEps' ε) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)
      have h2 : 2 * (dlaDelta (dlaEps' ε) + 1) * (_ + 1) ≤
          2 * (dlaDelta (dlaEps' ε) + 1) * (_ + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)
      omega)
    (fun oracle xs => dla_theorem_3_queries oracle c B xs ε)

private theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have hexp : Real.exp (1 / 2) < 2 := by
    have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp (1 / 2)]
  exact Real.log_lt_log (Real.exp_pos _) hexp

/-- **Theorem 3 (Asymptotic `O(n log(1 / ε) / ε)` query complexity)** (`theo:dla`,
`main.tex:401-409`): for all `ε ∈ (0, 1)` and nonempty `xs`, Algorithm 3 makes at most
`2000 * n * log(2 / ε) / ε` value-oracle queries (and for `ε ∈ (0, 1 / 2]`, at most
`2000 * n * log(1 / ε) / ε`). -/
theorem dla_theorem_3_queries_asymp {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (c : α → ℝ) (B : ℝ) {xs : List α} {ε : ℝ}
    (hxs : 0 < xs.length) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((dlaQuery c B xs ε).countQueries oracle : ℝ) ≤
      2000 * (xs.length : ℝ) * Real.log (2 / ε) / ε := by
  have hε'0 : 0 < dlaEps' ε := by rw [dlaEps'_eq]; linarith
  have hε'1 : dlaEps' ε < 1 := by rw [dlaEps'_eq]; linarith
  have h1m : (13 : ℝ) / 14 < 1 - dlaEps' ε := by rw [dlaEps'_eq]; linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := half_lt_log_two
  have h2e_ge2 : (2 : ℝ) ≤ 2 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hL_ge : Real.log 2 ≤ Real.log (2 / ε) := Real.log_le_log (by norm_num) h2e_ge2
  have hL_pos : (1 : ℝ) / 2 < Real.log (2 / ε) := lt_of_lt_of_le hlog2 hL_ge
  have hratio_le : 19 / (dlaEps' ε * (1 - dlaEps' ε)) ≤ 2 ^ 9 * (2 / ε) := by
    rw [dlaEps'_eq]
    have hden : 0 < ε / 14 * (1 - ε / 14) := mul_pos (by linarith) (by linarith)
    rw [div_le_iff₀ hden]
    have hmul : (2 : ℝ) ^ 9 * (2 / ε) * (ε / 14 * (1 - ε / 14)) =
        (1024 / 14) * (1 - ε / 14) := by field_simp [ne_of_gt hε0]; ring
    rw [hmul]
    nlinarith
  have hlog_num_le : Real.log (19 / (dlaEps' ε * (1 - dlaEps' ε))) ≤ 10 * Real.log (2 / ε) := by
    have h1 : Real.log (19 / (dlaEps' ε * (1 - dlaEps' ε))) ≤ Real.log (2 ^ 9 * (2 / ε)) :=
      Real.log_le_log (by positivity) hratio_le
    have h2 : Real.log (2 ^ 9 * (2 / ε)) = 9 * Real.log 2 + Real.log (2 / ε) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    linarith
  have hIters_le : (dlaNumIters (dlaEps' ε) : ℝ) ≤ 140 * Real.log (2 / ε) / ε + 2 := by
    have h1 : (dlaNumIters (dlaEps' ε) : ℝ) ≤
        (⌈Real.log (19 / (dlaEps' ε * (1 - dlaEps' ε))) / dlaEps' ε⌉₊ : ℝ) + 1 := by
      exact_mod_cast dlaNumIters_le_ceil hε'0 hε'1
    have h2 : (⌈Real.log (19 / (dlaEps' ε * (1 - dlaEps' ε))) / dlaEps' ε⌉₊ : ℝ) <
        Real.log (19 / (dlaEps' ε * (1 - dlaEps' ε))) / dlaEps' ε + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by
        rw [one_le_div (mul_pos hε'0 (by linarith))]
        nlinarith)) (le_of_lt hε'0))
    have h3 : Real.log (19 / (dlaEps' ε * (1 - dlaEps' ε))) / dlaEps' ε ≤
        140 * Real.log (2 / ε) / ε := by
      rw [dlaEps'_eq]
      have hdiv : 10 * Real.log (2 / ε) / (ε / 14) = 140 * Real.log (2 / ε) / ε := by
        field_simp [ne_of_gt hε0]; ring
      rw [← hdiv]
      exact div_le_div_of_nonneg_right hlog_num_le (by linarith)
    linarith
  have hDelta_le : (dlaDelta (dlaEps' ε) : ℝ) ≤ 112 * Real.log (2 / ε) / ε + 1 := by
    have h1e_le : 1 / dlaEps' ε ≤ 2 ^ 3 * (2 / ε) := by
      rw [dlaEps'_eq, div_div_eq_mul_div, one_mul]
      have hrew : (2 : ℝ) ^ 3 * (2 / ε) = 16 / ε := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hε0)
    have hlog_d : Real.log (1 / dlaEps' ε) ≤ 4 * Real.log (2 / ε) := by
      have h1 : Real.log (1 / dlaEps' ε) ≤ Real.log (2 ^ 3 * (2 / ε)) :=
        Real.log_le_log (one_div_pos.mpr hε'0) h1e_le
      have h2 : Real.log (2 ^ 3 * (2 / ε)) = 3 * Real.log 2 + Real.log (2 / ε) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        norm_num
      linarith
    have hlogb_le : Real.logb 2 (1 / dlaEps' ε) ≤ 8 * Real.log (2 / ε) := by
      change Real.log (1 / dlaEps' ε) / Real.log 2 ≤ 8 * Real.log (2 / ε)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hceil_lt : (dlaDelta (dlaEps' ε) : ℝ) <
        Real.logb 2 (1 / dlaEps' ε) / dlaEps' ε + 1 := by
      unfold dlaDelta
      refine Nat.ceil_lt_add_one (div_nonneg ?_ (le_of_lt hε'0))
      change 0 ≤ Real.log (1 / dlaEps' ε) / Real.log 2
      exact div_nonneg (Real.log_nonneg (by rw [one_le_div hε'0]; linarith)) (by linarith)
    have h3 : Real.logb 2 (1 / dlaEps' ε) / dlaEps' ε ≤ 112 * Real.log (2 / ε) / ε := by
      rw [dlaEps'_eq]
      have hdiv : 8 * Real.log (2 / ε) / (ε / 14) = 112 * Real.log (2 / ε) / ε := by
        field_simp [ne_of_gt hε0]; ring
      rw [← hdiv]
      exact div_le_div_of_nonneg_right hlogb_le (by linarith)
    linarith
  have hraw : ((dlaQuery c B xs ε).countQueries oracle : ℝ) ≤
      3 * (xs.length : ℝ) + 6 + 2 * (xs.length : ℝ) * (dlaNumIters (dlaEps' ε) : ℝ) +
        2 * ((dlaDelta (dlaEps' ε) : ℝ) + 1) * ((xs.length : ℝ) + 1) := by
    exact_mod_cast dla_theorem_3_queries oracle c B xs ε
  have hn1 : (1 : ℝ) ≤ (xs.length : ℝ) := by exact_mod_cast hxs
  have hQ_ge : (1 : ℝ) ≤ 2 * Real.log (2 / ε) / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith
  set Q := Real.log (2 / ε) / ε
  have hQ_pos : 0 < Q := div_pos (by linarith) hε0
  have h1_le_2Q : (1 : ℝ) ≤ 2 * Q := by simpa [Q, mul_div_assoc] using hQ_ge
  have hIters_Q : (dlaNumIters (dlaEps' ε) : ℝ) ≤ 140 * Q + 2 := by
    simpa [Q, mul_div_assoc] using hIters_le
  have hDelta_Q : (dlaDelta (dlaEps' ε) : ℝ) ≤ 112 * Q + 1 := by
    simpa [Q, mul_div_assoc] using hDelta_le
  have hstep : 3 * (xs.length : ℝ) + 6 + 2 * (xs.length : ℝ) * (140 * Q + 2) +
      2 * (112 * Q + 2) * ((xs.length : ℝ) + 1) ≤ 2000 * (xs.length : ℝ) * Q := by
    nlinarith
  have hmon1 : 2 * (xs.length : ℝ) * (dlaNumIters (dlaEps' ε) : ℝ) ≤
      2 * (xs.length : ℝ) * (140 * Q + 2) :=
    mul_le_mul_of_nonneg_left hIters_Q (by positivity)
  have hmon2 : 2 * ((dlaDelta (dlaEps' ε) : ℝ) + 1) * ((xs.length : ℝ) + 1) ≤
      2 * (112 * Q + 2) * ((xs.length : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hrew : 2000 * (xs.length : ℝ) * Real.log (2 / ε) / ε = 2000 * (xs.length : ℝ) * Q := by
    simp [Q]; ring
  linarith

/-! ## Shared prefix-list monotonicity and sum bounds -/

theorem prefixFinset_of_isPrefix {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (hp : l₁ <+: l₂) {t : ℕ} (ht : t ≤ l₁.length) :
    prefixFinset l₁ t = prefixFinset l₂ t := by
  obtain ⟨r, rfl⟩ := hp
  exact (prefixFinset_append_of_le l₁ r ht).symm

theorem toFinset_eq_prefixFinset_of_isPrefix {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (hp : l₁ <+: l₂) :
    l₁.toFinset = prefixFinset l₂ l₁.length := by
  rw [← prefixFinset_of_isPrefix hp le_rfl, prefixFinset_length]

theorem prefix_f_mono {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {l : List α}
    (hnonneg : ∀ t (ht : t < l.length), 0 ≤ marginalGain f (prefixFinset l t) (l[t]'ht))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l.length) :
    f (prefixFinset l a) ≤ f (prefixFinset l b) := by
  have hdiff := sum_marginalGain_prefixFinset f l hab hb
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.Ico a b,
      if ht : t < l.length then marginalGain f (prefixFinset l t) (l[t]'ht) else 0 := by
    apply Finset.sum_nonneg; intro t _
    split_ifs with ht
    · exact hnonneg t ht
    · exact le_rfl
  linarith

theorem sum_prefix_gains_le_f {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {l : List α} (hf_empty : f ∅ = 0)
    (hnonneg : ∀ t (ht : t < l.length), 0 ≤ marginalGain f (prefixFinset l t) (l[t]'ht))
    {A : Finset α} {g : α → ℝ}
    (hg : ∀ e ∈ A, ∃ (t : ℕ) (ht : t < l.length), l[t]'ht = e ∧
      g e ≤ marginalGain f (prefixFinset l t) (l[t]'ht)) :
    ∑ e ∈ A, g e ≤ f l.toFinset := by
  let gIdx : ℕ → ℝ := fun t =>
    if ht : t < l.length then marginalGain f (prefixFinset l t) (l[t]'ht) else 0
  have hfull : ∑ t ∈ Finset.range l.length, gIdx t = f l.toFinset := by
    have h1 := sum_marginalGain_prefixFinset f l (Nat.zero_le l.length) le_rfl
    rw [Nat.Ico_zero_eq_range] at h1
    simpa [gIdx, hf_empty] using h1
  rw [← hfull]
  have hmap : ∀ e ∈ A, ∃ t, ∃ (ht : t < l.length), l[t]'ht = e ∧ g e ≤ gIdx t := by
    intro e he
    obtain ⟨t, ht, hget, hle⟩ := hg e he
    exact ⟨t, ht, hget, by simp only [gIdx, ht, ↓reduceDIte]; exact hle⟩
  choose idx hidx_lt hidx_get hidx_le using hmap
  have hsum1 : ∑ e ∈ A, g e ≤ ∑ e ∈ A.attach, gIdx (idx e.1 e.2) := by
    rw [← Finset.sum_attach A g]
    exact Finset.sum_le_sum fun e _ => hidx_le e.1 e.2
  refine le_trans hsum1 ?_
  have hinj : ∀ a ∈ A.attach, ∀ b ∈ A.attach, idx a.1 a.2 = idx b.1 b.2 → a = b := by
    intro a _ b _ heq
    apply Subtype.ext
    rw [← hidx_get a.1 a.2, ← hidx_get b.1 b.2]
    simp only [heq]
  have hsub : A.attach.image (fun e => idx e.1 e.2) ⊆ Finset.range l.length := by
    intro t ht; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (hidx_lt e.1 e.2)
  rw [← Finset.sum_image (f := gIdx) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro t _ _
  dsimp only [gIdx]
  split_ifs with ht
  · exact hnonneg t ht
  · exact le_rfl

theorem prefix_cost_mul_le_f {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {l : List α} {θ : ℝ}
    (hf_empty : f ∅ = 0) (hnodup : l.Nodup) {m : ℕ} (hm : m ≤ l.length)
    (hstep : ∀ t (ht : t < m),
      θ * c (l[t]'(by omega)) ≤ marginalGain f (prefixFinset l t) (l[t]'(by omega))) :
    θ * modularSum c (prefixFinset l m) ≤ f (prefixFinset l m) := by
  have htele := sum_marginalGain_prefixFinset f l (Nat.zero_le m) hm
  rw [Nat.Ico_zero_eq_range, prefixFinset_zero, hf_empty, sub_zero] at htele
  have hcost_eq : modularSum c (prefixFinset l m) =
      ∑ t ∈ Finset.range m, if ht : t < m then c (l[t]'(by omega)) else 0 :=
    modularSum_prefixFinset c hnodup hm
  rw [hcost_eq, Finset.mul_sum, ← htele]
  apply Finset.sum_le_sum; intro t ht
  have htm : t < m := Finset.mem_range.mp ht
  have htl : t < l.length := by omega
  simp only [htm, htl, ↓reduceDIte]
  exact hstep t htm

theorem sum_split_by_yl_or_thresh {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {l : List α} {θ : ℝ}
    (hf_empty : f ∅ = 0)
    (hnonneg : ∀ t (ht : t < l.length), 0 ≤ marginalGain f (prefixFinset l t) (l[t]'ht))
    (hθ : 0 ≤ θ) {A : Finset α} (hc_nonneg : ∀ e ∈ A, 0 ≤ c e) {g : α → ℝ}
    (hsplit : ∀ e ∈ A,
      (∃ (t : ℕ) (ht : t < l.length), l[t]'ht = e ∧
        g e ≤ marginalGain f (prefixFinset l t) (l[t]'ht)) ∨
      g e ≤ θ * c e) :
    ∑ e ∈ A, g e ≤ f l.toFinset + θ * modularSum c A := by
  classical
  let P : α → Prop := fun e =>
    ∃ (t : ℕ) (ht : t < l.length), l[t]'ht = e ∧ g e ≤ marginalGain f (prefixFinset l t) (l[t]'ht)
  rw [← Finset.sum_filter_add_sum_filter_not A P g]
  have h1 : ∑ e ∈ A.filter P, g e ≤ f l.toFinset :=
    sum_prefix_gains_le_f hf_empty hnonneg (fun e he => (Finset.mem_filter.mp he).2)
  have h2 : ∑ e ∈ A.filter (fun e => ¬ P e), g e ≤ θ * modularSum c A := by
    have hle : ∑ e ∈ A.filter (fun e => ¬ P e), g e ≤
        ∑ e ∈ A.filter (fun e => ¬ P e), θ * c e := by
      apply Finset.sum_le_sum; intro e he
      rcases hsplit e (Finset.mem_filter.mp he).1 with hP | hth
      · exact False.elim ((Finset.mem_filter.mp he).2 hP)
      · exact hth
    refine le_trans hle ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
        fun e he _ => hc_nonneg e he) hθ
  linarith

end Papers.arxiv_2305_10292
