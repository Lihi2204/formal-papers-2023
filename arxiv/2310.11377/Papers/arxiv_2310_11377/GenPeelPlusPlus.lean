module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenglin Fan, Ping Li, Hanyu Peng, "Faster
   Algorithms for Generalized Mean Densest Subgraph Problem", arXiv:2310.11377,
   https://arxiv.org/abs/2310.11377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_11377.Peeling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faster Generalized Peeling (`GENPEEL++`), Approximation Guarantees, and Time Complexity

This module formalizes Algorithm 3 (`\label{alg:GENPEEL++}`, `main.tex:518-547`), Theorem 4.2
(`\label{thm:result}`, `main.tex:559-585`), the generalized constant-`c` Remark
(`main.tex:587-590`), the `O((n + m) log n)` / `O(m log n)` runtime analysis (`main.tex:595-597`),
and the asymptotic convergence of the approximation ratio to `1` as `p → ∞` (`main.tex:212, 275,
631`) from Chenglin Fan, Ping Li, and Hanyu Peng, *"Faster Algorithms for Generalized Mean Densest
Subgraph Problem"* (`arXiv:2310.11377`).

The timed implementation reuses `Cslib.Algorithms.Lean.TimeM` and
`Cslib.Algorithms.Lean.TimeM.mergeSort` (with `mergeSort_sorted`, `mergeSort_perm`, and
`mergeSort_time` from `Cslib.Algorithms.Lean.MergeSort.MergeSort`).

## Main definitions

- `batchDeleteSize`: batch deletion count `max 1 ⌊c * k⌋` (equal to `⌊k / 2⌋` for `c = 1/2`,
  `k ≥ 2`).
- `mergeSortByKey`: universe-polymorphic `TimeM ℕ` comparison-counting merge sort by real key,
  delegating directly to `Cslib.Algorithms.Lean.TimeM.mergeSort`.
- `IsGenPeelPlusPlusRounds`, `IsGenPeelPlusPlusOutput`: relational trace and output specifications
  for Algorithm 3 (`GENPEEL++`) with arbitrary deletion fraction `c ∈ (0, 1)`.
- `genPeelPlusPlusGenTimed`, `genPeelPlusPlusTimed`: `TimeM ℕ` implementations of `GENPEEL++`
  tracking exact degree/loss-computation, merge-sort comparison, and incremental peeling ticks.

## Main results

- `genPeelPlusPlus_approx_general`: approximation guarantee for arbitrary `0 < c < 1` and `p ≥ 1`
  (Remark, `main.tex:587-590`): `((p + 1) / (1 - c)) * f_p(S) ≥ f_p(T)` and
  `((p + 1) / (1 - c))^(1/p) * M_p(S) ≥ M_p(T)`.
- `genPeelRounds_half_eq`, `genPeelRounds_general_le`: exact `⌈log₂ n⌉ + 1` round count for
  `c = 1/2` and `log n / log(1 / (1 - c)) + 1/c + 2` upper bound for general `0 < c < 1`.
- `theorem_result` (Theorem 4.2, `main.tex:559-561`): combined
  `2(p + 1)` / `(2(p + 1))^(1/p)` approximation and `O((n + m) log n)` (`O(m log n)` with no
  isolated vertices) time complexity of `genPeelPlusPlusTimed`.
- `remark_general_c` (Remark, `main.tex:587-590`): combined approximation and time bound for any
  `0 < c < 1`.
- `tendsto_approx_ratio_general`, `tendsto_approx_ratio_half`: convergence of
  `((p + 1) / (1 - c))^(1/p)` and `(2(p + 1))^(1/p)` to `1` as `p → +∞`.
- `counterexample_excluding_init_K2`: witness on `K_2` confirming that candidate maximization in
  Algorithm 3 must include `S_0 = V`.
-/

public section

namespace Papers.arxiv_2310_11377

open Cslib.Algorithms.Lean

variable {V : Type*}

section BatchSchedule

/-- Batch deletion count `z = max 1 ⌊c * k⌋` for a current vertex set of size `k` and deletion
fraction `c ∈ (0, 1)`. When `c = 1/2` and `k ≥ 2`, this equals `⌊k / 2⌋ = k / 2`. -/
noncomputable def batchDeleteSize (c : ℝ) (k : ℕ) : ℕ :=
  max 1 (Nat.floor (c * (k : ℝ)))

/-- `1 ≤ batchDeleteSize c k`. -/
theorem one_le_batchDeleteSize (c : ℝ) (k : ℕ) : 1 ≤ batchDeleteSize c k :=
  le_max_left 1 _

/-- For `c < 1` and `1 ≤ k`, `batchDeleteSize c k ≤ k`. -/
theorem batchDeleteSize_le {c : ℝ} (hc1 : c < 1) {k : ℕ} (hk : 1 ≤ k) :
    batchDeleteSize c k ≤ k := by
  unfold batchDeleteSize
  refine max_le hk ?_
  by_cases hnonneg : 0 ≤ c * (k : ℝ)
  · have hlt : c * (k : ℝ) < (k : ℝ) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      nlinarith
    exact le_of_lt ((Nat.floor_lt hnonneg).mpr hlt)
  · rw [Nat.floor_of_nonpos (le_of_not_ge hnonneg)]
    exact Nat.zero_le k

/-- For `c = 1/2` and `k ≥ 2`, `batchDeleteSize (1/2) k = k / 2`. -/
theorem batchDeleteSize_half {k : ℕ} (hk : 2 ≤ k) :
    batchDeleteSize (1 / 2) k = k / 2 := by
  unfold batchDeleteSize
  have hfl : Nat.floor ((1 / 2 : ℝ) * (k : ℝ)) = k / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have h1 : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
    have h2 : k < 2 * (k / 2 + 1) := by omega
    have h1r : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    have h2r : (k : ℝ) < (2 : ℝ) * (((k / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    constructor <;> linarith
  rw [hfl]
  exact max_eq_right (by omega)

/-- For `c = 1/2` and `k = 1`, `batchDeleteSize (1/2) 1 = 1`. -/
theorem batchDeleteSize_half_one : batchDeleteSize (1 / 2) 1 = 1 := by
  unfold batchDeleteSize
  simp only [Nat.cast_one]
  have hfl : Nat.floor ((1 / 2 : ℝ) * 1) = 0 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [hfl]
  rfl

/-- For `0 < c < 1` and `k : ℕ`, every round satisfies `k ≤ (2 / c) * batchDeleteSize c k`. -/
theorem card_le_two_div_mul_batchDeleteSize {c : ℝ} (hc0 : 0 < c) {k : ℕ} :
    (k : ℝ) ≤ (2 / c) * (batchDeleteSize c k : ℝ) := by
  have hge1 : (1 : ℝ) ≤ (batchDeleteSize c k : ℝ) := by
    exact_mod_cast one_le_batchDeleteSize c k
  by_cases hck : c * (k : ℝ) < 2
  · have hmul : c * (k : ℝ) ≤ 2 * (batchDeleteSize c k : ℝ) := by linarith
    have hdiv := (le_div_iff₀ hc0).mpr (by linarith : (k : ℝ) * c ≤ 2 * (batchDeleteSize c k : ℝ))
    calc
      (k : ℝ) ≤ 2 * (batchDeleteSize c k : ℝ) / c := hdiv
      _ = (2 / c) * (batchDeleteSize c k : ℝ) := by ring
  · push Not at hck
    have hfl_lt : c * (k : ℝ) < (Nat.floor (c * (k : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one (c * (k : ℝ))
    have hfl_le : (Nat.floor (c * (k : ℝ)) : ℝ) ≤ (batchDeleteSize c k : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor (c * (k : ℝ)))
    have hmul : c * (k : ℝ) ≤ 2 * (batchDeleteSize c k : ℝ) := by linarith
    have hdiv := (le_div_iff₀ hc0).mpr (by linarith : (k : ℝ) * c ≤ 2 * (batchDeleteSize c k : ℝ))
    calc
      (k : ℝ) ≤ 2 * (batchDeleteSize c k : ℝ) / c := hdiv
      _ = (2 / c) * (batchDeleteSize c k : ℝ) := by ring

/-- Exact number of outer rounds of `GENPEEL++` starting from `k` vertices with fraction `c`. -/
noncomputable def genPeelRounds (c : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    have hlt : k + 1 - batchDeleteSize c (k + 1) < k + 1 := by
      have h1 := one_le_batchDeleteSize c (k + 1)
      omega
    1 + genPeelRounds c (k + 1 - batchDeleteSize c (k + 1))

/-- Sum of vertex-set sizes across all outer rounds of `GENPEEL++` starting from `k` vertices. -/
noncomputable def genPeelSumSizes (c : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    have hlt : k + 1 - batchDeleteSize c (k + 1) < k + 1 := by
      have h1 := one_le_batchDeleteSize c (k + 1)
      omega
    (k + 1) + genPeelSumSizes c (k + 1 - batchDeleteSize c (k + 1))

private lemma genPeelRounds_le_self (c : ℝ) : ∀ k : ℕ, genPeelRounds c k ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [genPeelRounds]
    | succ m =>
      rw [genPeelRounds]
      have h1 := one_le_batchDeleteSize c (m + 1)
      have hlt : m + 1 - batchDeleteSize c (m + 1) < m + 1 := by omega
      have hih := ih _ hlt
      omega

/-- Exact round count for `c = 1/2` (`main.tex:555, 595`): `⌈log₂ k⌉ + 1` rounds for `k ≥ 1`. -/
theorem genPeelRounds_half_eq :
    ∀ k : ℕ, genPeelRounds (1 / 2) k = if k = 0 then 0 else Nat.clog 2 k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [genPeelRounds]
    | succ m =>
      cases m with
      | zero =>
        rw [genPeelRounds, show (0 : ℕ) + 1 = 1 from rfl, batchDeleteSize_half_one]
        simp [genPeelRounds]
      | succ r =>
        set n : ℕ := r + 1 + 1
        have hk : 2 ≤ n := by omega
        have hstep :
            genPeelRounds (1 / 2) n = 1 + genPeelRounds (1 / 2) (n - batchDeleteSize (1 / 2) n) :=
          by rw [genPeelRounds]
        rw [hstep, batchDeleteSize_half hk]
        have hrem : n - n / 2 = (n + 1) / 2 := by omega
        rw [hrem]
        have hlt : (n + 1) / 2 < n := by omega
        have hpos : (n + 1) / 2 ≠ 0 := by omega
        rw [ih _ hlt, ite_eq_right_iff.mpr (fun h ↦ absurd h hpos),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        have hclog : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by norm_num) (by omega)
        omega

/-- Round-count bound for `c = 1/2`: at most `⌈log₂ k⌉ + 1` rounds for every `k : ℕ`. -/
theorem genPeelRounds_half_le (k : ℕ) : genPeelRounds (1 / 2) k ≤ Nat.clog 2 k + 1 := by
  rw [genPeelRounds_half_eq]
  split_ifs <;> omega

/-- Sum-of-sizes bound for `c = 1/2`: `∑_t |R_t| ≤ 3 * k` for every `k : ℕ`. -/
theorem genPeelSumSizes_half_le : ∀ k : ℕ, genPeelSumSizes (1 / 2) k ≤ 3 * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [genPeelSumSizes]
    | succ m =>
      cases m with
      | zero =>
        rw [genPeelSumSizes, show (0 : ℕ) + 1 = 1 from rfl, batchDeleteSize_half_one]
        simp [genPeelSumSizes]
      | succ r =>
        set n : ℕ := r + 1 + 1
        have hk : 2 ≤ n := by omega
        have hstep :
            genPeelSumSizes (1 / 2) n =
              n + genPeelSumSizes (1 / 2) (n - batchDeleteSize (1 / 2) n) := by
          rw [genPeelSumSizes]
        rw [hstep, batchDeleteSize_half hk]
        have hlt : n - n / 2 < n := by omega
        have hih := ih _ hlt
        omega

/-- Sum-of-sizes bound for any `0 < c < 1`: `∑_t |R_t| ≤ (2 / c) * k`. -/
theorem genPeelSumSizes_general_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ k : ℕ, (genPeelSumSizes c k : ℝ) ≤ (2 / c) * (k : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [genPeelSumSizes]
    | succ m =>
      rw [genPeelSumSizes]
      have h1 := one_le_batchDeleteSize c (m + 1)
      have hle := batchDeleteSize_le hc1 (by omega : 1 ≤ m + 1)
      have hlt : m + 1 - batchDeleteSize c (m + 1) < m + 1 := by omega
      have hih := ih _ hlt
      have hstep := card_le_two_div_mul_batchDeleteSize hc0 (k := m + 1)
      have hsub : ((m + 1 - batchDeleteSize c (m + 1) : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) - (batchDeleteSize c (m + 1) : ℝ) := by
        rw [Nat.cast_sub hle]
      rw [hsub] at hih
      push_cast at hih hstep ⊢
      nlinarith

private lemma genPeelRounds_general_strong {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ k : ℕ, 1 ≤ k →
      (genPeelRounds c k : ℝ) ≤
        (if 1 / c + 1 < (k : ℝ)
         then Real.log ((k : ℝ) - 1 / c) / Real.log (1 / (1 - c))
         else 0) + 1 / c + 2 := by
  have h1mc_pos : 0 < 1 - c := by linarith
  have hinv_gt1 : 1 < 1 / (1 - c) := by
    rw [one_lt_div h1mc_pos]
    linarith
  have hlog_pos : 0 < Real.log (1 / (1 - c)) := Real.log_pos hinv_gt1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    split_ifs with hbig
    · cases k with
      | zero => omega
      | succ m =>
        rw [genPeelRounds]
        set n : ℕ := m + 1
        set z : ℕ := batchDeleteSize c n
        set n' : ℕ := n - z
        have hz1 : 1 ≤ z := one_le_batchDeleteSize c n
        have hz_le : z ≤ n := batchDeleteSize_le hc1 hk
        have hlt : n' < n := by omega
        have hcn_gt1 : 1 < c * (n : ℝ) := by
          have h1 : 1 / c < (n : ℝ) := by linarith
          calc
            1 = c * (1 / c) := by field_simp [ne_of_gt hc0]
            _ < c * (n : ℝ) := mul_lt_mul_of_pos_left h1 hc0
        have hz_eq_fl : z = Nat.floor (c * (n : ℝ)) := by
          unfold z batchDeleteSize
          have h1fl : 1 ≤ Nat.floor (c * (n : ℝ)) :=
            Nat.le_floor (by exact_mod_cast le_of_lt hcn_gt1)
          exact max_eq_right h1fl
        have hz_lt_n : z < n := by
          rw [hz_eq_fl]
          refine (Nat.floor_lt (by positivity)).mpr ?_
          have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
          nlinarith
        have hn'_pos : 1 ≤ n' := by omega
        have hn'_cast : (n' : ℝ) = (n : ℝ) - (z : ℝ) := by
          rw [Nat.cast_sub hz_le]
        have hfl_gt : c * (n : ℝ) - 1 < (z : ℝ) := by
          rw [hz_eq_fl]
          linarith [Nat.lt_floor_add_one (c * (n : ℝ))]
        have hshrink : (n' : ℝ) - 1 / c < (1 - c) * ((n : ℝ) - 1 / c) := by
          rw [hn'_cast]
          have hcancel : c * (1 / c) = 1 := by field_simp [ne_of_gt hc0]
          nlinarith
        have hih := ih n' hlt hn'_pos
        push_cast
        by_cases hbig' : 1 / c + 1 < (n' : ℝ)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbig' h)] at hih
          have hpos_diff' : 0 < (n' : ℝ) - 1 / c := by linarith
          have hpos_diff : 0 < (n : ℝ) - 1 / c := by linarith
          have hlog_inv_eq : Real.log (1 / (1 - c)) = -Real.log (1 - c) := by
            rw [one_div, Real.log_inv]
          have hlog_le :
              Real.log ((n' : ℝ) - 1 / c) ≤
                Real.log ((n : ℝ) - 1 / c) - Real.log (1 / (1 - c)) := by
            calc
              Real.log ((n' : ℝ) - 1 / c)
                  ≤ Real.log ((1 - c) * ((n : ℝ) - 1 / c)) :=
                Real.log_le_log hpos_diff' (le_of_lt hshrink)
              _ = Real.log (1 - c) + Real.log ((n : ℝ) - 1 / c) :=
                Real.log_mul (ne_of_gt h1mc_pos) (ne_of_gt hpos_diff)
              _ = Real.log ((n : ℝ) - 1 / c) - Real.log (1 / (1 - c)) := by
                rw [hlog_inv_eq]
                ring
          have hdiv_le :
              Real.log ((n' : ℝ) - 1 / c) / Real.log (1 / (1 - c)) ≤
                Real.log ((n : ℝ) - 1 / c) / Real.log (1 / (1 - c)) - 1 := by
            have h1 := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_pos)
            rw [sub_div, div_self (ne_of_gt hlog_pos)] at h1
            exact h1
          linarith
        · have hbound_n' : (genPeelRounds c n' : ℝ) ≤ (n' : ℝ) := by
            exact_mod_cast genPeelRounds_le_self c n'
          have hlog_nn : 0 ≤ Real.log ((n : ℝ) - 1 / c) :=
            Real.log_nonneg (by linarith)
          have hdiv_nn : 0 ≤ Real.log ((n : ℝ) - 1 / c) / Real.log (1 / (1 - c)) :=
            div_nonneg hlog_nn (le_of_lt hlog_pos)
          linarith
    · have hle : (genPeelRounds c k : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast genPeelRounds_le_self c k
      linarith

/-- Round-count bound for general `0 < c < 1` (`main.tex:588`):
for `k ≥ 1`, `genPeelRounds c k ≤ log k / log(1 / (1 - c)) + 1 / c + 2`. -/
theorem genPeelRounds_general_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {k : ℕ} (hk : 1 ≤ k) :
    (genPeelRounds c k : ℝ) ≤
      Real.log (k : ℝ) / Real.log (1 / (1 - c)) + 1 / c + 2 := by
  have h1mc_pos : 0 < 1 - c := by linarith
  have hlog_pos : 0 < Real.log (1 / (1 - c)) := Real.log_pos (by rw [one_lt_div h1mc_pos]; linarith)
  have hstrong := genPeelRounds_general_strong hc0 hc1 k hk
  split_ifs at hstrong with hbig
  · have hdiff_pos : 0 < (k : ℝ) - 1 / c := by linarith
    have hlog_le : Real.log ((k : ℝ) - 1 / c) ≤ Real.log (k : ℝ) :=
      Real.log_le_log hdiff_pos (by linarith [div_pos one_pos hc0])
    have hdiv_le :
        Real.log ((k : ℝ) - 1 / c) / Real.log (1 / (1 - c)) ≤
          Real.log (k : ℝ) / Real.log (1 / (1 - c)) :=
      div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_pos)
    linarith
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv_nn : 0 ≤ Real.log (k : ℝ) / Real.log (1 / (1 - c)) :=
      div_nonneg (Real.log_nonneg hk1) (le_of_lt hlog_pos)
    linarith

end BatchSchedule

section TimedMergeSort

/-- Universe-polymorphic merge sort of `xs : List V` by real key `key : V → ℝ` in `Cslib`'s
`TimeM ℕ` monad, delegating directly to `Cslib.Algorithms.Lean.TimeM.mergeSort` on lexicographic
`(key, index)` pairs `ℝ ×ₗ Fin xs.length`. -/
noncomputable def mergeSortByKey (key : V → ℝ) (xs : List V) : TimeM ℕ (List V) :=
  let pairs : List (ℝ ×ₗ Fin xs.length) :=
    (List.finRange xs.length).map (fun i ↦ toLex (key (xs.get i), i))
  let res := Cslib.Algorithms.Lean.TimeM.mergeSort pairs
  ⟨res.ret.map (fun p ↦ xs.get (ofLex p).2), res.time⟩

/-- `mergeSortByKey` returns a permutation of the input list. -/
theorem mergeSortByKey_perm (key : V → ℝ) (xs : List V) :
    List.Perm (mergeSortByKey key xs).ret xs := by
  unfold mergeSortByKey
  let pairs : List (ℝ ×ₗ Fin xs.length) :=
    (List.finRange xs.length).map (fun i ↦ toLex (key (xs.get i), i))
  have hperm := Cslib.Algorithms.Lean.TimeM.mergeSort_perm pairs
  have hmap := hperm.map (fun p : ℝ ×ₗ Fin xs.length ↦ xs.get (ofLex p).2)
  simpa [pairs, List.map_map, Function.comp_def, List.map_get_finRange] using hmap

/-- `mergeSortByKey` preserves list length. -/
theorem mergeSortByKey_length (key : V → ℝ) (xs : List V) :
    (mergeSortByKey key xs).ret.length = xs.length :=
  (mergeSortByKey_perm key xs).length_eq

/-- `mergeSortByKey` returns a list sorted in nondecreasing order of `key`. -/
theorem mergeSortByKey_sorted (key : V → ℝ) (xs : List V) :
    List.Pairwise (fun u v ↦ key u ≤ key v) (mergeSortByKey key xs).ret := by
  unfold mergeSortByKey
  let pairs : List (ℝ ×ₗ Fin xs.length) :=
    (List.finRange xs.length).map (fun i ↦ toLex (key (xs.get i), i))
  have hsorted : List.Pairwise (· ≤ ·) (Cslib.Algorithms.Lean.TimeM.mergeSort pairs).ret :=
    Cslib.Algorithms.Lean.TimeM.mergeSort_sorted pairs
  have hmem : ∀ p ∈ (Cslib.Algorithms.Lean.TimeM.mergeSort pairs).ret,
      (ofLex p).1 = key (xs.get (ofLex p).2) := by
    intro p hp
    have hp' : p ∈ pairs := (Cslib.Algorithms.Lean.TimeM.mergeSort_perm pairs).subset hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp'
    rfl
  rw [List.pairwise_map]
  refine (List.pairwise_iff_forall_sublist.mpr ?_)
  intro a b hsub
  have hab : a ≤ b := List.pairwise_iff_forall_sublist.mp hsorted hsub
  have ha : a ∈ (Cslib.Algorithms.Lean.TimeM.mergeSort pairs).ret :=
    hsub.subset (by simp)
  have hb : b ∈ (Cslib.Algorithms.Lean.TimeM.mergeSort pairs).ret :=
    hsub.subset (by simp)
  rw [← hmem a ha, ← hmem b hb]
  rcases Prod.Lex.le_iff.mp hab with hlt | ⟨heq, -⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Comparison-time complexity of `mergeSortByKey`, via
`Cslib.Algorithms.Lean.TimeM.mergeSort_time`: at most `xs.length * ⌈log₂ xs.length⌉` comparisons. -/
theorem mergeSortByKey_time_le (key : V → ℝ) (xs : List V) :
    (mergeSortByKey key xs).time ≤ xs.length * Nat.clog 2 xs.length := by
  unfold mergeSortByKey
  let pairs : List (ℝ ×ₗ Fin xs.length) :=
    (List.finRange xs.length).map (fun i ↦ toLex (key (xs.get i), i))
  have htime := Cslib.Algorithms.Lean.TimeM.mergeSort_time pairs
  simpa [pairs, List.length_map, List.length_finRange] using htime

end TimedMergeSort

section GenPeelPlusPlusSpec

/-- The intermediate subgraphs `S_I, S_{I+1}, ..., S_{I+z-1}` generated during a single outer round
of `GENPEEL++` on sorted vertex list `vs` with batch deletion count `z = batchDeleteSize c |vs|`
(`main.tex:536-540`). -/
noncomputable def roundCandidates [DecidableEq V] (c : ℝ) (vs : List V) : List (Finset V) :=
  (List.range (batchDeleteSize c vs.length)).map (fun i ↦ (vs.drop i).toFinset)

/-- The round-start subgraph `vs.toFinset` belongs to `roundCandidates c vs`. -/
theorem toFinset_mem_roundCandidates [DecidableEq V] (c : ℝ) (vs : List V) :
    vs.toFinset ∈ roundCandidates c vs := by
  unfold roundCandidates
  refine List.mem_map.mpr ⟨0, List.mem_range.mpr ?_, by simp⟩
  have := one_le_batchDeleteSize c vs.length
  omega

/-- Relational specification of the outer-round vertex lists `rounds` of Algorithm 3
(`GENPEEL++`, `main.tex:518-547`) with deletion fraction `c ∈ (0, 1)`. -/
def IsGenPeelPlusPlusRounds [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p c : ℝ) (rounds : List (List V)) : Prop :=
  (rounds = [] ↔ IsEmpty V) ∧
  (∀ h : 0 < rounds.length, rounds[0].toFinset = Finset.univ) ∧
  (∀ vs ∈ rounds,
    vs.Nodup ∧ vs ≠ [] ∧
    List.Pairwise (fun u v ↦ lossValue G p vs.toFinset u ≤ lossValue G p vs.toFinset v) vs) ∧
  (∀ (i : ℕ) (hi : i + 1 < rounds.length),
    rounds[i + 1].toFinset = (rounds[i].drop (batchDeleteSize c rounds[i].length)).toFinset) ∧
  (∀ h : 0 < rounds.length,
    rounds[rounds.length - 1].drop (batchDeleteSize c rounds[rounds.length - 1].length) = [])

/-- All candidate subgraphs examined by `GENPEEL++` across `rounds` (including `S_0 = V` and
`S_n = ∅`). -/
noncomputable def allCandidates [DecidableEq V] (c : ℝ) (rounds : List (List V)) :
    List (Finset V) :=
  rounds.flatMap (roundCandidates c) ++ [∅]

/-- Relational output specification for Algorithm 3 (`GENPEEL++`, `main.tex:518-547`) with
deletion fraction `c`: `S'` maximizes `f_p` over the candidate subgraphs of a valid run. -/
def IsGenPeelPlusPlusOutput [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p c : ℝ) (S' : Finset V) : Prop :=
  ∃ rounds : List (List V),
    IsGenPeelPlusPlusRounds G p c rounds ∧
    S' ∈ allCandidates c rounds ∧
    ∀ S ∈ allCandidates c rounds, pPowerDensity G p S ≤ pPowerDensity G p S'

private lemma exists_splitting_round [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p c : ℝ} {rounds : List (List V)}
    (hr : IsGenPeelPlusPlusRounds G p c rounds) {T : Finset V} (hTne : T.Nonempty) :
    ∃ (t : ℕ) (ht : t < rounds.length),
      T ⊆ rounds[t].toFinset ∧
      ¬ T ⊆ (rounds[t].drop (batchDeleteSize c rounds[t].length)).toFinset := by
  have hne : rounds ≠ [] := by
    intro hemp
    have hisEmp : IsEmpty V := hr.1.mp hemp
    obtain ⟨x, _⟩ := hTne
    exact hisEmp.false x
  have hpos : 0 < rounds.length := List.length_pos_of_ne_nil hne
  let P : ℕ → Prop := fun t ↦
    ∃ ht : t < rounds.length, ¬ T ⊆ (rounds[t].drop (batchDeleteSize c rounds[t].length)).toFinset
  have hex : ∃ t, P t := by
    refine ⟨rounds.length - 1, by omega, ?_⟩
    rw [hr.2.2.2.2 hpos]
    intro hsub
    obtain ⟨x, hx⟩ := hTne
    exact Finset.notMem_empty x (by simpa using hsub hx)
  let t := Nat.find hex
  obtain ⟨ht, hnot⟩ := Nat.find_spec hex
  have hsub : T ⊆ rounds[t].toFinset := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · have h0 : rounds[t] = rounds[0] := by simp [ht0]
      rw [h0, hr.2.1 hpos]
      exact Finset.subset_univ T
    · let m := t - 1
      have hm_succ : m + 1 = t := by omega
      have hm_lt : m < rounds.length := by omega
      have hmin := Nat.find_min hex (show m < t by omega)
      have hm_sub : T ⊆ (rounds[m].drop (batchDeleteSize c rounds[m].length)).toFinset := by
        by_contra hc
        exact hmin ⟨hm_lt, hc⟩
      have hstep := hr.2.2.2.1 m (by omega)
      have hround : rounds[t] = rounds[m + 1]'(by omega) := by simp [hm_succ]
      rw [hround, hstep]
      exact hm_sub
  exact ⟨t, ht, hsub, hnot⟩

/-- Generalized approximation guarantee of `GENPEEL++` (Remark, `main.tex:587-590`, and
Theorem 4.2 at `c = 1/2`): for `p ≥ 1`, `0 < c < 1`, and any valid `GENPEEL++` output `S'`,
we have `((p + 1) / (1 - c)) * f_p(S') ≥ f_p(U)` and
`((p + 1) / (1 - c))^(1/p) * M_p(S') ≥ M_p(U)` for every subgraph `U`. -/
theorem genPeelPlusPlus_approx_general [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p c : ℝ} (hp : 1 ≤ p) (hc0 : 0 < c) (hc1 : c < 1)
    {S' : Finset V} (hS' : IsGenPeelPlusPlusOutput G p c S') (U : Finset V) :
    pPowerDensity G p U ≤ ((p + 1) / (1 - c)) * pPowerDensity G p S' ∧
      pDensity G p U ≤ ((p + 1) / (1 - c)) ^ (1 / p) * pDensity G p S' := by
  have hp0 : 0 < p := by linarith
  have h1mc : 0 < 1 - c := by linarith
  have hfac_nn : 0 ≤ (p + 1) / (1 - c) := by positivity
  suffices hfp : pPowerDensity G p U ≤ ((p + 1) / (1 - c)) * pPowerDensity G p S' by
    exact ⟨hfp, pDensity_approx_of_pPowerDensity_approx hp0 hfac_nn hfp⟩
  obtain ⟨T, hT⟩ := exists_isOptimalPPowerSubgraph G p
  suffices hopt : pPowerDensity G p T ≤ ((p + 1) / (1 - c)) * pPowerDensity G p S' by
    exact le_trans (hT.le U) hopt
  by_cases hTne : T.Nonempty
  · obtain ⟨rounds, hrounds, -, hbest⟩ := hS'
    obtain ⟨t, ht, hTsub, hTnot⟩ := exists_splitting_round hrounds hTne
    set vs := rounds[t]
    set S := vs.toFinset
    set z := batchDeleteSize c vs.length
    set rem := vs.drop z
    set Srem := rem.toFinset
    obtain ⟨hnodup, hvsne, hpw⟩ := hrounds.2.2.1 vs (List.getElem_mem ht)
    have hS_mem : S ∈ allCandidates c rounds := by
      unfold allCandidates
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨vs, List.getElem_mem ht,
        toFinset_mem_roundCandidates c vs⟩)
    have hS_le_S' : pPowerDensity G p S ≤ pPowerDensity G p S' := hbest S hS_mem
    have hS_card : S.card = vs.length := List.toFinset_card_of_nodup hnodup
    have hS_ne : S.Nonempty :=
      Finset.card_pos.mp (by rw [hS_card]; exact List.length_pos_of_ne_nil hvsne)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
    have hex_j : ∃ j ∈ T, j ∉ Srem := by
      by_contra hall
      push Not at hall
      exact hTnot hall
    obtain ⟨j, hjT, hjNotRem⟩ := hex_j
    have hj_in_vs : j ∈ vs := List.mem_toFinset.mp (hTsub hjT)
    have hj_in_take : j ∈ vs.take z := by
      have hsplit := List.take_append_drop z vs
      rw [← hsplit] at hj_in_vs
      rcases List.mem_append.mp hj_in_vs with h1 | h2
      · exact h1
      · exact absurd (List.mem_toFinset.mpr h2) hjNotRem
    have hYT_le_j : pPowerDensity G p T ≤ lossValue G p S j :=
      le_trans (lemma_p_pos hp0 hT hjT) (lossValue_mono_subset hp hTsub j)
    by_cases hz1 : z = 1
    · have hj_min : ∀ i ∈ S, lossValue G p S j ≤ lossValue G p S i := by
        cases hvs : vs with
        | nil => exact absurd hvs hvsne
        | cons a tl =>
          rw [hvs, hz1] at hj_in_take
          simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hj_in_take
          have hja : j = a := hj_in_take
          subst hja
          have hpw_cons : List.Pairwise (fun u v ↦ lossValue G p S u ≤ lossValue G p S v)
              (j :: tl) := by
            simpa [S, hvs] using hpw
          have hpw' := List.pairwise_cons.mp hpw_cons
          intro i hi
          have hi' : i ∈ j :: tl := by
            have := List.mem_toFinset.mp hi
            rwa [hvs] at this
          rcases List.mem_cons.mp hi' with rfl | hitl
          · exact le_rfl
          · exact hpw'.1 i hitl
      have hsum :
          (S.card : ℝ) * pPowerDensity G p T ≤ (p + 1) * ((S.card : ℝ) * pPowerDensity G p S) := by
        calc
          (S.card : ℝ) * pPowerDensity G p T
              = ∑ _i ∈ S, pPowerDensity G p T := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ S, lossValue G p S i :=
            Finset.sum_le_sum fun i hi ↦ le_trans hYT_le_j (hj_min i hi)
          _ ≤ (p + 1) * ∑ i ∈ S, (inducedDegree G S i : ℝ) ^ p := sum_lossValue_le hp G S
          _ = (p + 1) * ((S.card : ℝ) * pPowerDensity G p S) := by
            rw [mul_comm (S.card : ℝ), pPowerDensity_mul_card hS_ne]
      have hS_bound : pPowerDensity G p T ≤ (p + 1) * pPowerDensity G p S := by
        have hmul : (S.card : ℝ) * pPowerDensity G p T ≤
            (S.card : ℝ) * ((p + 1) * pPowerDensity G p S) := by linarith
        exact le_of_mul_le_mul_left hmul hS_pos
      have hfac_ge : p + 1 ≤ (p + 1) / (1 - c) := by
        rw [le_div_iff₀ h1mc]
        nlinarith
      calc
        pPowerDensity G p T ≤ (p + 1) * pPowerDensity G p S := hS_bound
        _ ≤ ((p + 1) / (1 - c)) * pPowerDensity G p S :=
          mul_le_mul_of_nonneg_right hfac_ge (pPowerDensity_nonneg G p S)
        _ ≤ ((p + 1) / (1 - c)) * pPowerDensity G p S' :=
          mul_le_mul_of_nonneg_left hS_le_S' hfac_nn
    · have hz_eq_fl : z = Nat.floor (c * (vs.length : ℝ)) := by
        unfold z batchDeleteSize
        rcases max_choice 1 (Nat.floor (c * (vs.length : ℝ))) with h | h
        · exact absurd h hz1
        · exact h
      have hrem_nodup : rem.Nodup := hnodup.drop
      have hrem_card : Srem.card = vs.length - z := by
        rw [List.toFinset_card_of_nodup hrem_nodup, List.length_drop]
      have hz_le_len : z ≤ vs.length :=
        batchDeleteSize_le hc1 (List.length_pos_of_ne_nil hvsne)
      have hrem_ge : (1 - c) * (S.card : ℝ) ≤ (Srem.card : ℝ) := by
        rw [hrem_card, hS_card, Nat.cast_sub hz_le_len, hz_eq_fl]
        have hfl : (Nat.floor (c * (vs.length : ℝ)) : ℝ) ≤ c * (vs.length : ℝ) :=
          Nat.floor_le (by positivity)
        linarith
      have hj_le_rem : ∀ i ∈ Srem, lossValue G p S j ≤ lossValue G p S i := by
        have hpw_app : List.Pairwise (fun u v ↦ lossValue G p S u ≤ lossValue G p S v)
            (vs.take z ++ vs.drop z) := by
          rwa [List.take_append_drop]
        have hrel := (List.pairwise_append.mp hpw_app).2.2
        intro i hi
        exact hrel j hj_in_take i (List.mem_toFinset.mp hi)
      have hSrem_sub : Srem ⊆ S := by
        intro i hi
        exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hi))
      have hsum :
          (1 - c) * (S.card : ℝ) * pPowerDensity G p T ≤
            (p + 1) * ((S.card : ℝ) * pPowerDensity G p S) := by
        calc
          (1 - c) * (S.card : ℝ) * pPowerDensity G p T
              ≤ (Srem.card : ℝ) * pPowerDensity G p T :=
            mul_le_mul_of_nonneg_right hrem_ge (pPowerDensity_nonneg G p T)
          _ = ∑ _i ∈ Srem, pPowerDensity G p T := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Srem, lossValue G p S i :=
            Finset.sum_le_sum fun i hi ↦ le_trans hYT_le_j (hj_le_rem i hi)
          _ ≤ ∑ i ∈ S, lossValue G p S i :=
            Finset.sum_le_sum_of_subset_of_nonneg hSrem_sub fun i _ _ ↦ lossValue_nonneg hp0 G S i
          _ ≤ (p + 1) * ∑ i ∈ S, (inducedDegree G S i : ℝ) ^ p := sum_lossValue_le hp G S
          _ = (p + 1) * ((S.card : ℝ) * pPowerDensity G p S) := by
            rw [mul_comm (S.card : ℝ), pPowerDensity_mul_card hS_ne]
      have hS_bound : pPowerDensity G p T ≤ ((p + 1) / (1 - c)) * pPowerDensity G p S := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1mc]
        have hmul : (S.card : ℝ) * (pPowerDensity G p T * (1 - c)) ≤
            (S.card : ℝ) * ((p + 1) * pPowerDensity G p S) := by linarith
        exact le_of_mul_le_mul_left hmul hS_pos
      exact le_trans hS_bound (mul_le_mul_of_nonneg_left hS_le_S' hfac_nn)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, pPowerDensity_empty]
    exact mul_nonneg hfac_nn (pPowerDensity_nonneg G p S')

end GenPeelPlusPlusSpec

section TimedGenPeelPlusPlus

/-- Timed outer loop of `GENPEEL++` in `Cslib`'s `TimeM ℕ` monad.
In each round on duplicate-free vertex list `vs` (`S = vs.toFinset`):
1. Recomputing induced degrees and loss values `Δ_v(S)` charges `2 * ∑ v ∈ S, (1 + d_G(v))` ticks.
2. Sorting `vs` by `Δ_v(S)` via `mergeSortByKey` (`Cslib.Algorithms.Lean.TimeM.mergeSort`) charges
   `1` tick per comparison.
3. Removing the first `z = batchDeleteSize c |vs|` vertices and incrementally updating `f_p`
   charges `∑ v ∈ removed, (1 + d_G(v))` ticks.

Returns the list of sorted round vertex lists `rounds`. -/
noncomputable def genPeelPlusPlusRoundsTimed [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p c : ℝ) :
    List V → TimeM ℕ (List (List V))
  | [] => pure []
  | a :: tl =>
    let vs := a :: tl
    let S := vs.toFinset
    let z := batchDeleteSize c vs.length
    let sortRes := mergeSortByKey (lossValue G p S) vs
    let sorted := sortRes.ret
    let removed := sorted.take z
    let rem := sorted.drop z
    let restRes := genPeelPlusPlusRoundsTimed G p c rem
    ⟨sorted :: restRes.ret,
      2 * (∑ v ∈ S, (1 + G.degree v)) + sortRes.time +
        (∑ v ∈ removed.toFinset, (1 + G.degree v)) + restRes.time⟩
termination_by vs => vs.length
decreasing_by
  have h1 := one_le_batchDeleteSize c (a :: tl).length
  have hlen : (mergeSortByKey (lossValue G p (a :: tl).toFinset) (a :: tl)).ret.length =
      (a :: tl).length :=
    mergeSortByKey_length _ _
  simp only [List.length_drop, hlen, List.length_cons] at h1 ⊢
  omega

/-- Concrete timed `GENPEEL++` algorithm with deletion fraction `c ∈ (0, 1)` returning the best
candidate subgraph in `TimeM ℕ` (`main.tex:518-547, 587-590`). -/
noncomputable def genPeelPlusPlusGenTimed [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p c : ℝ) : TimeM ℕ (Finset V) := do
  let rounds ← genPeelPlusPlusRoundsTimed G p c (Finset.univ : Finset V).toList
  pure (bestSubgraph G p (allCandidates c rounds))

/-- Concrete timed `GENPEEL++` algorithm for `c = 1/2` (Algorithm 3, `main.tex:518-547`). -/
noncomputable def genPeelPlusPlusTimed [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) : TimeM ℕ (Finset V) :=
  genPeelPlusPlusGenTimed G p (1 / 2)

private lemma genPeelPlusPlusRoundsTimed_spec [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p c : ℝ) (hc1 : c < 1) :
    ∀ (k : ℕ) (vs : List V), vs.length = k → vs.Nodup →
      let rounds := (genPeelPlusPlusRoundsTimed G p c vs).ret
      (rounds = [] ↔ vs = []) ∧
      (∀ h : 0 < rounds.length, rounds[0].toFinset = vs.toFinset) ∧
      (∀ r ∈ rounds,
        r.Nodup ∧ r ≠ [] ∧
        List.Pairwise (fun u v ↦ lossValue G p r.toFinset u ≤ lossValue G p r.toFinset v) r) ∧
      (∀ (i : ℕ) (hi : i + 1 < rounds.length),
        rounds[i + 1].toFinset = (rounds[i].drop (batchDeleteSize c rounds[i].length)).toFinset) ∧
      (∀ h : 0 < rounds.length,
        rounds[rounds.length - 1].drop (batchDeleteSize c rounds[rounds.length - 1].length) = []) ∧
      (genPeelPlusPlusRoundsTimed G p c vs).time ≤
        2 * genPeelSumSizes c k +
        4 * G.edgeFinset.card * genPeelRounds c k +
        genPeelSumSizes c k * Nat.clog 2 k +
        ∑ v ∈ vs.toFinset, (1 + G.degree v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro vs hlen hnodup
    cases vs with
    | nil =>
      subst hlen
      have hnil : genPeelPlusPlusRoundsTimed G p c [] = pure [] := by
        rw [genPeelPlusPlusRoundsTimed]
      simp [hnil, genPeelSumSizes, genPeelRounds]
    | cons a tl =>
      have hk_eq : k = (a :: tl).length := hlen.symm
      set S := (a :: tl).toFinset
      set z := batchDeleteSize c (a :: tl).length
      set sorted := (mergeSortByKey (lossValue G p S) (a :: tl)).ret
      set removed := sorted.take z
      set rem := sorted.drop z
      have hperm : List.Perm sorted (a :: tl) := mergeSortByKey_perm (lossValue G p S) (a :: tl)
      have hsorted_len : sorted.length = k := by rw [hperm.length_eq, hlen]
      have hsorted_nodup : sorted.Nodup := hperm.nodup_iff.mpr hnodup
      have hsorted_ne : sorted ≠ [] := by
        intro hemp
        have := hperm.length_eq
        simp [hemp] at this
      have hsorted_finset : sorted.toFinset = S := by
        ext x
        simp only [List.mem_toFinset, S]
        exact hperm.mem_iff
      have hsorted_pw :
          List.Pairwise
            (fun u v ↦ lossValue G p sorted.toFinset u ≤ lossValue G p sorted.toFinset v)
            sorted := by
        rw [hsorted_finset]
        exact mergeSortByKey_sorted (lossValue G p S) (a :: tl)
      have hrem_nodup : rem.Nodup := hsorted_nodup.drop
      have hrem_len : rem.length = k - z := by rw [List.length_drop, hsorted_len]
      have hz1 : 1 ≤ z := one_le_batchDeleteSize c (a :: tl).length
      have hz_le : z ≤ k := by
        rw [hk_eq]
        exact batchDeleteSize_le hc1 (by simp)
      have hrem_lt : k - z < k := by rw [hk_eq]; simp only [List.length_cons]; omega
      have hih := ih (k - z) hrem_lt rem hrem_len hrem_nodup
      have hret_eq :
          (genPeelPlusPlusRoundsTimed G p c (a :: tl)).ret =
            sorted :: (genPeelPlusPlusRoundsTimed G p c rem).ret := by
        rw [genPeelPlusPlusRoundsTimed]
      have htime_eq :
          (genPeelPlusPlusRoundsTimed G p c (a :: tl)).time =
            2 * ∑ v ∈ S, (1 + G.degree v) +
            (mergeSortByKey (lossValue G p S) (a :: tl)).time +
            ∑ v ∈ removed.toFinset, (1 + G.degree v) +
            (genPeelPlusPlusRoundsTimed G p c rem).time := by
        rw [genPeelPlusPlusRoundsTimed]
      dsimp only
      simp only [hret_eq, htime_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · intro _
        simpa using hsorted_finset
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨hsorted_nodup, hsorted_ne, hsorted_pw⟩
        · exact hih.2.2.1 r hr'
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hpos : 0 < (genPeelPlusPlusRoundsTimed G p c rem).ret.length := by
            simp only [List.length_cons] at hi
            omega
          have hhead := hih.2.1 hpos
          rw [hhead]
          simp [rem, z, hsorted_len, hlen]
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hj : j + 1 < (genPeelPlusPlusRoundsTimed G p c rem).ret.length := by
            simp only [List.length_cons] at hi
            omega
          exact hih.2.2.2.1 j hj
      · intro _
        by_cases hrest : (genPeelPlusPlusRoundsTimed G p c rem).ret = []
        · have hrem_nil : rem = [] := hih.1.mp hrest
          simp only [hrest, List.length_singleton, Nat.sub_self, List.getElem_cons_zero]
          simpa [rem, z, hsorted_len, hlen] using hrem_nil
        · have hpos : 0 < (genPeelPlusPlusRoundsTimed G p c rem).ret.length :=
            List.length_pos_of_ne_nil hrest
          have hlast := hih.2.2.2.2.1 hpos
          simp only [List.length_cons, Nat.add_sub_cancel]
          have hidx :
              ∀ (l : List (List V)) (hl : 0 < l.length),
                (sorted :: l)[l.length]'(by simp) = l[l.length - 1]'(by omega) := by
            intro l hl
            cases l with
            | nil => simp at hl
            | cons r0 rs => simp
          rw [hidx _ hpos]
          exact hlast
      · -- Time bound
        have hS_deg_le : ∑ v ∈ S, (1 + G.degree v) ≤ k + 2 * G.edgeFinset.card := by
          calc
            ∑ v ∈ S, (1 + G.degree v)
                = ∑ _v ∈ S, 1 + ∑ v ∈ S, G.degree v := Finset.sum_add_distrib
            _ ≤ S.card + ∑ v : V, G.degree v :=
              Nat.add_le_add (by simp)
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
            _ = k + 2 * G.edgeFinset.card := by
              rw [G.sum_degrees_eq_twice_card_edges, List.toFinset_card_of_nodup hnodup, hlen]
        have hsort_le :
            (mergeSortByKey (lossValue G p S) (a :: tl)).time ≤ k * Nat.clog 2 k := by
          simpa [hlen] using mergeSortByKey_time_le (lossValue G p S) (a :: tl)
        have hdisj : Disjoint removed.toFinset rem.toFinset := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1 : v ∈ sorted.take z := List.mem_toFinset.mp hv1
          have h2 : v ∈ sorted.drop z := List.mem_toFinset.mp hv2
          have hnodup_app : (sorted.take z ++ sorted.drop z).Nodup := by
            rwa [List.take_append_drop]
          exact (List.nodup_append.mp hnodup_app).2.2 v h1 v h2 rfl
        have hunion : removed.toFinset ∪ rem.toFinset = S := by
          rw [← hsorted_finset, ← List.toFinset_append, List.take_append_drop]
        have hpeel_sum :
            (∑ v ∈ removed.toFinset, (1 + G.degree v)) +
              (∑ v ∈ rem.toFinset, (1 + G.degree v)) = ∑ v ∈ S, (1 + G.degree v) := by
          rw [← Finset.sum_union hdisj, hunion]
        have hih_time := hih.2.2.2.2.2
        have hclog_mono : Nat.clog 2 (k - z) ≤ Nat.clog 2 k :=
          Nat.clog_monotone 2 (Nat.sub_le k z)
        have hmul_mono : genPeelSumSizes c (k - z) * Nat.clog 2 (k - z) ≤
            genPeelSumSizes c (k - z) * Nat.clog 2 k :=
          Nat.mul_le_mul_left _ hclog_mono
        have hrounds_unfold : genPeelRounds c k = 1 + genPeelRounds c (k - z) := by
          cases hk' : k with
          | zero => rw [hk_eq] at hk'; simp at hk'
          | succ m =>
            rw [genPeelRounds]
            have hz_eq : batchDeleteSize c (m + 1) = z := by
              simp only [z, hlen, hk']
            rw [hz_eq]
        have hsizes_unfold : genPeelSumSizes c k = k + genPeelSumSizes c (k - z) := by
          cases hk' : k with
          | zero => rw [hk_eq] at hk'; simp at hk'
          | succ m =>
            rw [genPeelSumSizes]
            have hz_eq : batchDeleteSize c (m + 1) = z := by
              simp only [z, hlen, hk']
            rw [hz_eq]
        rw [hrounds_unfold, hsizes_unfold]
        have hadd_mul : (k + genPeelSumSizes c (k - z)) * Nat.clog 2 k =
            k * Nat.clog 2 k + genPeelSumSizes c (k - z) * Nat.clog 2 k := Nat.add_mul _ _ _
        rw [hadd_mul]
        linarith

/-- `genPeelPlusPlusGenTimed` produces a valid `IsGenPeelPlusPlusOutput`. -/
theorem genPeelPlusPlusGenTimed_isOutput [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p c : ℝ) (hc1 : c < 1) :
    IsGenPeelPlusPlusOutput G p c (genPeelPlusPlusGenTimed G p c).ret := by
  set vs0 := (Finset.univ : Finset V).toList
  have hlen : vs0.length = Fintype.card V := Finset.length_toList _
  have hnodup : vs0.Nodup := Finset.nodup_toList _
  have hspec := genPeelPlusPlusRoundsTimed_spec G p c hc1 (Fintype.card V) vs0 hlen hnodup
  set rounds := (genPeelPlusPlusRoundsTimed G p c vs0).ret
  have hrounds : IsGenPeelPlusPlusRounds G p c rounds := by
    refine ⟨?_, ?_, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1⟩
    · rw [hspec.1]
      constructor
      · intro hnil
        refine ⟨fun v ↦ ?_⟩
        have hv : v ∈ vs0 := Finset.mem_toList.mpr (Finset.mem_univ v)
        rw [hnil] at hv
        exact List.not_mem_nil hv
      · intro hisEmp
        cases hvs : vs0 with
        | nil => rfl
        | cons x _ => exact (hisEmp.false x).elim
    · intro hpos
      rw [hspec.2.1 hpos]
      ext v
      simp [vs0]
  have hret : (genPeelPlusPlusGenTimed G p c).ret = bestSubgraph G p (allCandidates c rounds) := rfl
  have hcand_ne : allCandidates c rounds ≠ [] := by
    simp [allCandidates]
  refine ⟨rounds, hrounds, ?_, ?_⟩
  · rw [hret]
    exact bestSubgraph_mem G p hcand_ne
  · intro S hS
    rw [hret]
    exact le_pPowerDensity_bestSubgraph G p hS

/-- Exact `TimeM ℕ` bound for `genPeelPlusPlusTimed` (`c = 1/2`), matching `main.tex:595-597`:
`time ≤ (7 * n + 6 * m) * (⌈log₂ n⌉ + 1)`, i.e. `O((n + m) log n)`. -/
theorem genPeelPlusPlusTimed_time_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    (genPeelPlusPlusTimed G p).time ≤
      (7 * Fintype.card V + 6 * G.edgeFinset.card) * (Nat.clog 2 (Fintype.card V) + 1) := by
  set vs0 := (Finset.univ : Finset V).toList
  have hlen : vs0.length = Fintype.card V := Finset.length_toList _
  have hnodup : vs0.Nodup := Finset.nodup_toList _
  have hspec :=
    (genPeelPlusPlusRoundsTimed_spec G p (1 / 2) (by norm_num) (Fintype.card V) vs0 hlen
      hnodup).2.2.2.2.2
  have htime : (genPeelPlusPlusTimed G p).time =
      (genPeelPlusPlusRoundsTimed G p (1 / 2) vs0).time := by
    simp [genPeelPlusPlusTimed, genPeelPlusPlusGenTimed, vs0]
  rw [htime]
  have hvs0_finset : vs0.toFinset = Finset.univ := by
    ext v; simp [vs0]
  have hsum_deg :
      ∑ v ∈ vs0.toFinset, (1 + G.degree v) = Fintype.card V + 2 * G.edgeFinset.card := by
    rw [hvs0_finset, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, G.sum_degrees_eq_twice_card_edges]
  have hsz := genPeelSumSizes_half_le (Fintype.card V)
  have hrd := genPeelRounds_half_le (Fintype.card V)
  set n := Fintype.card V
  set m := G.edgeFinset.card
  set L := Nat.clog 2 n
  have h1 : genPeelSumSizes (1 / 2) n * L ≤ 3 * n * L := Nat.mul_le_mul_right L hsz
  have h2 : 4 * m * genPeelRounds (1 / 2) n ≤ 4 * m * (L + 1) := Nat.mul_le_mul_left _ hrd
  rw [hsum_deg] at hspec
  have h3 : (7 * n + 6 * m) * (L + 1) = 7 * n * L + 7 * n + 6 * m * L + 6 * m := by ring
  rw [h3]
  nlinarith

/-- When `G` has no isolated vertices (`∀ v, 0 < G.degree v`), `n ≤ 2 * m` so
`genPeelPlusPlusTimed` runs in `≤ 20 * m * (⌈log₂ n⌉ + 1)` ticks, i.e. `O(m log n)`
(`main.tex:560`). -/
theorem genPeelPlusPlusTimed_time_le_of_no_isolated [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) (hdeg : ∀ v : V, 0 < G.degree v) :
    (genPeelPlusPlusTimed G p).time ≤
      20 * G.edgeFinset.card * (Nat.clog 2 (Fintype.card V) + 1) := by
  have hn_le : Fintype.card V ≤ 2 * G.edgeFinset.card := by
    calc
      Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hbase := genPeelPlusPlusTimed_time_le G p
  have hmul : (7 * Fintype.card V + 6 * G.edgeFinset.card) * (Nat.clog 2 (Fintype.card V) + 1) ≤
      (20 * G.edgeFinset.card) * (Nat.clog 2 (Fintype.card V) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact le_trans hbase hmul

/-- Theorem 4.2 (`\label{thm:result}`, `main.tex:559-561`):
for `p ≥ 1`, `GENPEEL++` (`genPeelPlusPlusTimed G p`) returns a subgraph `S` satisfying
`2(p + 1) * f_p(S) ≥ f_p(T)` and `(2(p + 1))^(1/p) * M_p(S) ≥ M_p(T)` for every subgraph `T`,
with runtime bounded by `(7 * n + 6 * m) * (⌈log₂ n⌉ + 1)` (`O((n + m) log n)`, and
`≤ 20 * m * (⌈log₂ n⌉ + 1) = O(m log n)` when `G` has no isolated vertices). -/
theorem theorem_result [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ} (hp : 1 ≤ p) (T : Finset V) :
    let res := genPeelPlusPlusTimed G p
    pPowerDensity G p T ≤ 2 * (p + 1) * pPowerDensity G p res.ret ∧
    pDensity G p T ≤ (2 * (p + 1)) ^ (1 / p) * pDensity G p res.ret ∧
    res.time ≤
      (7 * Fintype.card V + 6 * G.edgeFinset.card) * (Nat.clog 2 (Fintype.card V) + 1) := by
  have hout := genPeelPlusPlusGenTimed_isOutput G p (1 / 2) (by norm_num)
  have happrox := genPeelPlusPlus_approx_general hp (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hout T
  have hfac : (p + 1) / (1 - (1 / 2 : ℝ)) = 2 * (p + 1) := by ring
  rw [hfac] at happrox
  exact ⟨happrox.1, happrox.2, genPeelPlusPlusTimed_time_le G p⟩

/-- Exact `TimeM ℕ` bound for general `0 < c < 1` (`main.tex:587-590`) on nonempty graphs
(`n ≥ 1`): `time ≤ (2 / c) * n * ⌈log₂ n⌉ + (4 / c + 1) * n +
4 * m * (log n / log(1/(1-c)) + 1/c + 2) + 2 * m`. -/
theorem genPeelPlusPlusGenTimed_time_le [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ((genPeelPlusPlusGenTimed G p c).time : ℝ) ≤
      (2 / c) * (Fintype.card V : ℝ) * (Nat.clog 2 (Fintype.card V) : ℝ) +
      (4 / c + 1) * (Fintype.card V : ℝ) +
      4 * (G.edgeFinset.card : ℝ) *
        (Real.log (Fintype.card V : ℝ) / Real.log (1 / (1 - c)) + 1 / c + 2) +
      2 * (G.edgeFinset.card : ℝ) := by
  set vs0 := (Finset.univ : Finset V).toList
  have hlen : vs0.length = Fintype.card V := Finset.length_toList _
  have hnodup : vs0.Nodup := Finset.nodup_toList _
  have hspec :=
    (genPeelPlusPlusRoundsTimed_spec G p c hc1 (Fintype.card V) vs0 hlen hnodup).2.2.2.2.2
  have htime : (genPeelPlusPlusGenTimed G p c).time =
      (genPeelPlusPlusRoundsTimed G p c vs0).time := by
    simp [genPeelPlusPlusGenTimed, vs0]
  rw [htime]
  have hvs0_finset : vs0.toFinset = Finset.univ := by
    ext v; simp [vs0]
  have hsum_deg :
      ∑ v ∈ vs0.toFinset, (1 + G.degree v) = Fintype.card V + 2 * G.edgeFinset.card := by
    rw [hvs0_finset, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, G.sum_degrees_eq_twice_card_edges]
  rw [hsum_deg] at hspec
  have hspecR :
      ((genPeelPlusPlusRoundsTimed G p c vs0).time : ℝ) ≤
        2 * (genPeelSumSizes c (Fintype.card V) : ℝ) +
        4 * (G.edgeFinset.card : ℝ) * (genPeelRounds c (Fintype.card V) : ℝ) +
        (genPeelSumSizes c (Fintype.card V) : ℝ) * (Nat.clog 2 (Fintype.card V) : ℝ) +
        ((Fintype.card V : ℝ) + 2 * (G.edgeFinset.card : ℝ)) := by
    exact_mod_cast hspec
  have hsz := genPeelSumSizes_general_le hc0 hc1 (Fintype.card V)
  have hrd := genPeelRounds_general_le hc0 hc1 (Fintype.card_pos (α := V))
  have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (Fintype.card V) : ℝ) := Nat.cast_nonneg _
  have h1 : (genPeelSumSizes c (Fintype.card V) : ℝ) * (Nat.clog 2 (Fintype.card V) : ℝ) ≤
      (2 / c) * (Fintype.card V : ℝ) * (Nat.clog 2 (Fintype.card V) : ℝ) :=
    mul_le_mul_of_nonneg_right hsz hclog_nn
  have h2 : 4 * (G.edgeFinset.card : ℝ) * (genPeelRounds c (Fintype.card V) : ℝ) ≤
      4 * (G.edgeFinset.card : ℝ) *
        (Real.log (Fintype.card V : ℝ) / Real.log (1 / (1 - c)) + 1 / c + 2) :=
    mul_le_mul_of_nonneg_left hrd (by positivity)
  have h3 : 2 * ((2 / c) * (Fintype.card V : ℝ)) + (Fintype.card V : ℝ) =
      (4 / c + 1) * (Fintype.card V : ℝ) := by ring
  linarith

/-- Remark (`main.tex:587-590`): replacing `1/2` by any constant `0 < c < 1` gives an
`((p + 1) / (1 - c))`-approximation for `f_p`, an `((p + 1) / (1 - c))^(1/p)`-approximation for
`M_p`, and `O(m log n / log(1 / (1 - c)) + (n / c) log n)` runtime. -/
theorem remark_general_c [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p c : ℝ} (hp : 1 ≤ p)
    (hc0 : 0 < c) (hc1 : c < 1) (T : Finset V) :
    let res := genPeelPlusPlusGenTimed G p c
    pPowerDensity G p T ≤ ((p + 1) / (1 - c)) * pPowerDensity G p res.ret ∧
    pDensity G p T ≤ ((p + 1) / (1 - c)) ^ (1 / p) * pDensity G p res.ret ∧
    (res.time : ℝ) ≤
      (2 / c) * (Fintype.card V : ℝ) * (Nat.clog 2 (Fintype.card V) : ℝ) +
      (4 / c + 1) * (Fintype.card V : ℝ) +
      4 * (G.edgeFinset.card : ℝ) *
        (Real.log (Fintype.card V : ℝ) / Real.log (1 / (1 - c)) + 1 / c + 2) +
      2 * (G.edgeFinset.card : ℝ) := by
  have hout := genPeelPlusPlusGenTimed_isOutput G p c hc1
  have happrox := genPeelPlusPlus_approx_general hp hc0 hc1 hout T
  exact ⟨happrox.1, happrox.2, genPeelPlusPlusGenTimed_time_le G p hc0 hc1⟩

end TimedGenPeelPlusPlus

section AsymptoticLimitAndWitnesses

/-- Convergence of the `GENPEEL++` approximation ratio to `1` as `p → +∞` for any `0 < c < 1`
(`main.tex:275`): `((p + 1) / (1 - c))^(1 / p) → 1`. -/
theorem tendsto_approx_ratio_general {c : ℝ} (hc1 : c < 1) :
    Filter.Tendsto (fun p : ℝ ↦ ((p + 1) / (1 - c)) ^ (1 / p)) Filter.atTop (nhds 1) := by
  have h1mc : 0 < 1 - c := by linarith
  have hlog :
      Filter.Tendsto (fun p : ℝ ↦ Real.log ((p + 1) / (1 - c)) / p) Filter.atTop (nhds 0) := by
    have hlog_id : Filter.Tendsto (fun p : ℝ ↦ Real.log p / p) Filter.atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift : Filter.Tendsto (fun p : ℝ ↦ Real.log (p + 1) / (p + 1)) Filter.atTop (nhds 0) :=
      hlog_id.comp (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)
    have hratio : Filter.Tendsto (fun p : ℝ ↦ (p + 1) / p) Filter.atTop (nhds 1) := by
      have h2 : Filter.Tendsto (fun p : ℝ ↦ 1 + p⁻¹) Filter.atTop (nhds ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_zero
      rw [add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
      field_simp [ne_of_gt hp]
    have hprod :
        Filter.Tendsto (fun p : ℝ ↦ (Real.log (p + 1) / (p + 1)) * ((p + 1) / p))
          Filter.atTop (nhds (0 * 1)) := hshift.mul hratio
    have hconst :
        Filter.Tendsto (fun p : ℝ ↦ Real.log (1 - c) / p) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.log (1 - c))).mul tendsto_inv_atTop_zero
    have hsub :
        Filter.Tendsto
          (fun p : ℝ ↦ (Real.log (p + 1) / (p + 1)) * ((p + 1) / p) - Real.log (1 - c) / p)
          Filter.atTop (nhds (0 * 1 - 0)) := hprod.sub hconst
    simp only [zero_mul, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
    have hp1 : 0 < p + 1 := by linarith
    rw [Real.log_div (ne_of_gt hp1) (ne_of_gt h1mc)]
    field_simp [ne_of_gt hp, ne_of_gt hp1]
  have hexp : Filter.Tendsto (fun p : ℝ ↦ Real.exp (Real.log ((p + 1) / (1 - c)) / p))
      Filter.atTop (nhds (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
  have hpos : 0 < (p + 1) / (1 - c) := div_pos (by linarith) h1mc
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  ring

/-- Convergence of the `c = 1/2` `GENPEEL++` approximation ratio `(2(p + 1))^(1/p) → 1`
as `p → +∞` (`main.tex:212, 631`). -/
theorem tendsto_approx_ratio_half :
    Filter.Tendsto (fun p : ℝ ↦ (2 * (p + 1)) ^ (1 / p)) Filter.atTop (nhds 1) := by
  refine (tendsto_approx_ratio_general (c := 1 / 2) (by norm_num)).congr fun p ↦ ?_
  have h : (p + 1) / (1 - (1 / 2 : ℝ)) = 2 * (p + 1) := by ring
  rw [h]

/-- Witness for the `I = 0` candidate-indexing note (`main.tex:545`): on `K_2` (`⊤ : SimpleGraph
(Fin 2)`), `f_p(Finset.univ) = 1` for every `p > 0`, whereas every proper subset `S ⊂ Finset.univ`
has `f_p(S) = 0`. Thus Algorithm 3 must include `S_0 = V` when taking `max_I f_p(S_I)`. -/
theorem counterexample_excluding_init_K2 {p : ℝ} (hp : 0 < p) :
    pPowerDensity (⊤ : SimpleGraph (Fin 2)) p Finset.univ = 1 ∧
    ∀ S : Finset (Fin 2), S ≠ Finset.univ → pPowerDensity (⊤ : SimpleGraph (Fin 2)) p S = 0 := by
  constructor
  · rw [pPowerDensity_eq_sum_div]
    have hdeg : ∀ v : Fin 2, inducedDegree (⊤ : SimpleGraph (Fin 2)) Finset.univ v = 1 := by
      intro v
      rw [inducedDegree_eq_card_filter (Finset.mem_univ v)]
      fin_cases v <;> decide
    simp [hdeg]
  · intro S hSne
    have hcard : S.card ≤ 1 := by
      have hlt : S.card < Fintype.card (Fin 2) :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
      simp only [Fintype.card_fin] at hlt
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, pPowerDensity_empty]
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact pPowerDensity_singleton (⊤ : SimpleGraph (Fin 2)) hp v

/-- Unconditional non-degenerate joint-hypothesis witness on `K_4` (`⊤ : SimpleGraph (Fin 4)`):
simultaneously inhabits the hypotheses of `lemma_p_eq_one`, `lemma_p_pos`, `lemma_delta`,
`lemma_bound`, `lemma_success`, `genpeel_approx`, `theorem_result`, and `remark_general_c`
with nontrivial positive densities (`f_{1/2}(K_4) = √3 > 0` and `f_2(K_4) = 9 > 0`). -/
theorem nonvacuity_completeGraph_four :
    let G : SimpleGraph (Fin 4) := ⊤
    IsOptimalPPowerSubgraph G 1 Finset.univ ∧
    IsOptimalPPowerSubgraph G (1 / 2) Finset.univ ∧
    IsOptimalPPowerSubgraph G 2 Finset.univ ∧
    pPowerDensity G 2 Finset.univ = 9 ∧
    0 < pPowerDensity G (1 / 2) Finset.univ ∧
    (∀ v : Fin 4, 0 < G.degree v) := by
  have hdeg_univ : ∀ v : Fin 4, inducedDegree (⊤ : SimpleGraph (Fin 4)) Finset.univ v = 3 := by
    intro v
    rw [inducedDegree_eq_card_filter (Finset.mem_univ v)]
    fin_cases v <;> decide
  have hdeg_le_three : ∀ (S : Finset (Fin 4)) (v : Fin 4),
      inducedDegree (⊤ : SimpleGraph (Fin 4)) S v ≤ 3 := by
    intro S v
    calc
      inducedDegree (⊤ : SimpleGraph (Fin 4)) S v
          ≤ inducedDegree (⊤ : SimpleGraph (Fin 4)) Finset.univ v :=
        inducedDegree_mono (Finset.subset_univ S)
      _ = 3 := hdeg_univ v
  have hopt_all : ∀ {p : ℝ}, 0 < p →
      IsOptimalPPowerSubgraph (⊤ : SimpleGraph (Fin 4)) p Finset.univ ∧
        pPowerDensity (⊤ : SimpleGraph (Fin 4)) p Finset.univ = (3 : ℝ) ^ p := by
    intro p hp
    have huniv : pPowerDensity (⊤ : SimpleGraph (Fin 4)) p Finset.univ = (3 : ℝ) ^ p := by
      rw [pPowerDensity_eq_sum_div]
      simp only [hdeg_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    refine ⟨isOptimalPPowerSubgraph_iff.mpr fun S ↦ ?_, huniv⟩
    rw [huniv, pPowerDensity_eq_sum_div]
    by_cases hS : S.card = 0
    · simp only [hS, Nat.cast_zero, div_zero]
      positivity
    · have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS
      rw [div_le_iff₀ hpos]
      calc
        ∑ v ∈ S, (inducedDegree (⊤ : SimpleGraph (Fin 4)) S v : ℝ) ^ p
            ≤ ∑ _v ∈ S, (3 : ℝ) ^ p :=
          Finset.sum_le_sum fun v _ ↦
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdeg_le_three S v)
              (le_of_lt hp)
        _ = (3 : ℝ) ^ p * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h1 := hopt_all (p := 1) (by norm_num)
  have hhalf := hopt_all (p := 1 / 2) (by norm_num)
  have h2 := hopt_all (p := 2) (by norm_num)
  refine ⟨h1.1, hhalf.1, h2.1, ?_, ?_, ?_⟩
  · rw [h2.2]
    norm_num
  · rw [hhalf.2]
    positivity
  · intro v
    fin_cases v <;> decide

end AsymptoticLimitAndWitnesses

end Papers.arxiv_2310_11377
