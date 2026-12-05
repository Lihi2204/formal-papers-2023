module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2311_08796.MultiWalker.Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Segment Weights, Filtrations, and Alternating LERRW on $P_3 = \{-1, 0, 1\}$

Shared linear edge weights (`segmentNatWeight`, `segmentWeight`), left-edge weight proportion
`leftProportion` ($N_n$), filtrations (`segmentHistory`, `proportionFiltration`,
`proportionSubfiltration`), directional transition probabilities (`segmentDirProb`), and the
alternating-selection two-walker LERRW (`IsAlternatingSegmentERRW`, `altMartingale`,
`condExp_four_step`, `condExp_four_step_proportionFiltration`) on $P_3 = \{-1, 0, 1\}$ under
standard Lean axioms, from Gantert--Michel--Reis (`arXiv:2311.08796v1`, §3.1).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_08796

/-! ### Edge Weights, Left-Edge Proportion, and Filtrations on $P_3$ -/

private theorem fin2_ne_iff_eq_sub {j i : Fin 2} : j ≠ i ↔ j = 1 - i := by
  fin_cases i <;> fin_cases j <;> decide
private theorem multiCrossingCount_le_two_mul {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ)
    (n : ℕ) (ℓ : ℤ) (ω : Ω) : multiCrossingCount X n ℓ ω ≤ 2 * n := by
  rw [multiCrossingCount_def]
  calc ∑ i : Fin 2, ∑ m ∈ Finset.range n,
        (if edgeTraversed (X i m ω) (X i (m + 1) ω) ℓ then 1 else 0)
      ≤ ∑ _i : Fin 2, ∑ _m ∈ Finset.range n, 1 := by gcongr; split_ifs <;> omega
    _ = 2 * n := by simp

/-- Natural-valued linear edge weight `1 + c(n, ℓ)` on `{ℓ, ℓ + 1}` at time `n` for two walkers. -/
def segmentNatWeight {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) : ℕ :=
  1 + multiCrossingCount X n ℓ ω
/-- Unfolding identity for `segmentNatWeight`. -/
theorem segmentNatWeight_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) :
    segmentNatWeight X n ℓ ω = 1 + multiCrossingCount X n ℓ ω := by rfl
/-- At time `0`, every `segmentNatWeight` equals `1`. -/
@[simp] theorem segmentNatWeight_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ℓ : ℤ) (ω : Ω) :
    segmentNatWeight X 0 ℓ ω = 1 := by simp [segmentNatWeight_def]
/-- Positivity of `segmentNatWeight`. -/
theorem segmentNatWeight_pos {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) :
    0 < segmentNatWeight X n ℓ ω := by rw [segmentNatWeight_def]; omega
/-- Real-valued linear edge weight `w(n, ℓ) = 1 + c(n, ℓ)` on `{ℓ, ℓ + 1}` at time `n`. -/
def segmentWeight {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) : ℝ :=
  1 + (multiCrossingCount X n ℓ ω : ℝ)
/-- Unfolding identity for `segmentWeight`. -/
theorem segmentWeight_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) :
    segmentWeight X n ℓ ω = 1 + (multiCrossingCount X n ℓ ω : ℝ) := by rfl
/-- Casting `segmentNatWeight` to `ℝ` yields `segmentWeight`. -/
@[simp] theorem cast_segmentNatWeight {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) :
    (segmentNatWeight X n ℓ ω : ℝ) = segmentWeight X n ℓ ω := by
  simp [segmentNatWeight_def, segmentWeight_def]
/-- `multiEdgeWeight` under `linearReinforcement` coincides with `segmentWeight`. -/
@[simp] theorem multiEdgeWeight_linearReinforcement {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ)
    (ℓ : ℤ) (ω : Ω) : multiEdgeWeight linearReinforcement X n ℓ ω = segmentWeight X n ℓ ω := by
  rw [multiEdgeWeight_def, linearReinforcement_apply, segmentWeight_def]
/-- At time `0`, every `segmentWeight` equals `1`. -/
@[simp] theorem segmentWeight_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ℓ : ℤ) (ω : Ω) :
    segmentWeight X 0 ℓ ω = 1 := by simp [segmentWeight_def]
/-- One-step recursion for `segmentWeight`. -/
theorem segmentWeight_succ {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) :
    segmentWeight X (n + 1) ℓ ω = segmentWeight X n ℓ ω +
      ∑ i : Fin 2, if edgeTraversed (X i n ω) (X i (n + 1) ω) ℓ then (1 : ℝ) else 0 := by
  rw [segmentWeight_def, segmentWeight_def, multiCrossingCount_succ]; push_cast; ring
/-- Lower bound `1 ≤ segmentWeight X n ℓ ω`. -/
theorem one_le_segmentWeight {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) :
    1 ≤ segmentWeight X n ℓ ω := le_add_of_nonneg_right (Nat.cast_nonneg _)
/-- Strict positivity `0 < segmentWeight X n ℓ ω`. -/
theorem segmentWeight_pos {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) :
    0 < segmentWeight X n ℓ ω := lt_of_lt_of_le zero_lt_one (one_le_segmentWeight X n ℓ ω)
/-- Nonvanishing of `segmentWeight`. -/
theorem segmentWeight_ne_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) :
    segmentWeight X n ℓ ω ≠ 0 := (segmentWeight_pos X n ℓ ω).ne'
/-- Strict positivity of the total segment edge weight `w(n, -1) + w(n, 0)`. -/
theorem segmentWeight_sum_pos {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    0 < segmentWeight X n (-1) ω + segmentWeight X n 0 ω :=
  add_pos (segmentWeight_pos X n (-1) ω) (segmentWeight_pos X n 0 ω)
/-- Nonvanishing of the total segment edge weight `w(n, -1) + w(n, 0)`. -/
theorem segmentWeight_sum_ne_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    segmentWeight X n (-1) ω + segmentWeight X n 0 ω ≠ 0 := (segmentWeight_sum_pos X n ω).ne'
/-- Spatial reflection swaps `segmentWeight` at `ℓ` with `-ℓ - 1`. -/
@[simp] theorem segmentWeight_neg {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ℓ : ℤ) (ω : Ω) :
    segmentWeight (fun i m ω ↦ -X i m ω) n ℓ ω = segmentWeight X n (-ℓ - 1) ω := by
  simp [segmentWeight_def, multiCrossingCount_neg]
/-- Proportion `w(n, -1) / (w(n, -1) + w(n, 0))` of the left-edge weight at time `n`. -/
noncomputable def leftProportion {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  segmentWeight X n (-1) ω / (segmentWeight X n (-1) ω + segmentWeight X n 0 ω)
/-- Unfolding identity for `leftProportion`. -/
theorem leftProportion_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    leftProportion X n ω =
      segmentWeight X n (-1) ω / (segmentWeight X n (-1) ω + segmentWeight X n 0 ω) := by rfl
/-- At time `0`, the left-edge weight proportion equals `1 / 2`. -/
@[simp] theorem leftProportion_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    leftProportion X 0 ω = 1 / 2 := by simp [leftProportion_def]; norm_num
/-- Strict positivity `0 < leftProportion X n ω`. -/
theorem leftProportion_pos {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    0 < leftProportion X n ω := div_pos (segmentWeight_pos X n (-1) ω) (segmentWeight_sum_pos X n ω)
/-- Strict upper bound `leftProportion X n ω < 1`. -/
theorem leftProportion_lt_one {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    leftProportion X n ω < 1 :=
  (div_lt_one (segmentWeight_sum_pos X n ω)).mpr (by linarith [segmentWeight_pos X n 0 ω])
/-- Membership of `leftProportion X n ω` in the open unit interval `(0, 1)`. -/
theorem leftProportion_mem_Ioo {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    leftProportion X n ω ∈ Set.Ioo 0 1 := ⟨leftProportion_pos X n ω, leftProportion_lt_one X n ω⟩
/-- Nonnegativity of `leftProportion`. -/
theorem leftProportion_nonneg {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    0 ≤ leftProportion X n ω := (leftProportion_pos X n ω).le
/-- Upper bound `leftProportion X n ω ≤ 1`. -/
theorem leftProportion_le_one {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    leftProportion X n ω ≤ 1 := (leftProportion_lt_one X n ω).le
/-- Right-edge weight proportion `1 - leftProportion X n ω`. -/
theorem one_sub_leftProportion {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    1 - leftProportion X n ω =
      segmentWeight X n 0 ω / (segmentWeight X n (-1) ω + segmentWeight X n 0 ω) := by
  rw [leftProportion_def, sub_div' (segmentWeight_sum_ne_zero X n ω)]; ring_nf
/-- Spatial reflection maps `leftProportion` to `1 - leftProportion`. -/
@[simp] theorem leftProportion_neg {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    leftProportion (fun i m ω ↦ -X i m ω) n ω = 1 - leftProportion X n ω := by
  rw [leftProportion_def, one_sub_leftProportion, segmentWeight_neg, segmentWeight_neg]
  norm_num [add_comm]
/-- Predicate stating that `x` and `y` lie in `{-1, 0, 1}^2` and exactly one walker jumps by `±1`
while the other stays fixed. -/
def IsValidSegmentStep (x y : Fin 2 → ℤ) : Prop :=
  (∀ j : Fin 2, x j ∈ ({-1, 0, 1} : Set ℤ)) ∧ (∀ j : Fin 2, y j ∈ ({-1, 0, 1} : Set ℤ)) ∧
  ∃ i : Fin 2, (y i = x i + 1 ∨ y i = x i - 1) ∧ y (1 - i) = x (1 - i)
/-- Characterization of `IsValidSegmentStep`. -/
theorem isValidSegmentStep_iff (x y : Fin 2 → ℤ) :
    IsValidSegmentStep x y ↔ (∀ j : Fin 2, x j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ j : Fin 2, y j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      ∃ i : Fin 2, (y i = x i + 1 ∨ y i = x i - 1) ∧ y (1 - i) = x (1 - i) := by rfl
/-- Every valid step on `{-1, 0, 1}` increments either `(wL, wR)` to `(wL + 1, wR)` or to
`(wL, wR + 1)`. -/
theorem segmentWeight_succ_of_validStep {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {n : ℕ} {ω : Ω}
    (hv : IsValidSegmentStep (fun j ↦ X j n ω) (fun j ↦ X j (n + 1) ω)) :
    (segmentWeight X (n + 1) (-1) ω = segmentWeight X n (-1) ω + 1 ∧
      segmentWeight X (n + 1) 0 ω = segmentWeight X n 0 ω) ∨
    (segmentWeight X (n + 1) (-1) ω = segmentWeight X n (-1) ω ∧
      segmentWeight X (n + 1) 0 ω = segmentWeight X n 0 ω + 1) := by
  rcases hv with ⟨hx, hy, i, hmove, hstay⟩; dsimp only at hx hy hmove hstay
  have hxi := hx i; have hyi := hy i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hyi
  rw [segmentWeight_succ, segmentWeight_succ]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    [change X 1 (n + 1) ω = X 1 n ω at hstay; change X 0 (n + 1) ω = X 0 n ω at hstay] <;>
    simp only [Fin.sum_univ_two, hstay, not_edgeTraversed_self, ↓reduceIte, add_zero, zero_add] <;>
    (rcases hxi with hx0 | hx0 | hx0 <;> rcases hmove with hm | hm <;>
      (rw [hm] at hyi ⊢; rw [hx0] at hyi ⊢; norm_num [edgeTraversed_iff] at hyi) <;>
      norm_num [edgeTraversed_iff])
/-- Total segment edge weight `w(n, -1) + w(n, 0)` equals `n + 2` along any valid `P_3`
trajectory prefix. -/
theorem segmentWeight_sum_eq {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {n : ℕ} {ω : Ω}
    (hv : ∀ m < n, IsValidSegmentStep (fun j ↦ X j m ω) (fun j ↦ X j (m + 1) ω)) :
    segmentWeight X n (-1) ω + segmentWeight X n 0 ω = (n : ℝ) + 2 := by
  induction n with
  | zero => simp; norm_num
  | succ m ih =>
    have hm := ih fun k hk ↦ hv k (Nat.lt_succ_of_lt hk)
    rcases segmentWeight_succ_of_validStep (hv m (Nat.lt_succ_self m)) with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;>
      (rw [hL, hR]; push_cast; linarith)
/-- One-step increment bound on `leftProportion` in terms of the current total edge weight. -/
theorem abs_leftProportion_succ_sub_le_inv_sum {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {n : ℕ}
    {ω : Ω} (hv : IsValidSegmentStep (fun j ↦ X j n ω) (fun j ↦ X j (n + 1) ω)) :
    |leftProportion X (n + 1) ω - leftProportion X n ω| ≤
      1 / (segmentWeight X n (-1) ω + segmentWeight X n 0 ω) := by
  let a := segmentWeight X n (-1) ω; let b := segmentWeight X n 0 ω
  have ha : 0 < a := segmentWeight_pos X n (-1) ω; have hb : 0 < b := segmentWeight_pos X n 0 ω
  have hab : 0 < a + b := add_pos ha hb; have hab1 : 0 < a + b + 1 := by linarith
  rcases segmentWeight_succ_of_validStep hv with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · have hdiff : leftProportion X (n + 1) ω - leftProportion X n ω = b / ((a + b + 1) * (a + b)) :=
      by rw [leftProportion_def, leftProportion_def, hL, hR]
         change (a + 1) / (a + 1 + b) - a / (a + b) = b / ((a + b + 1) * (a + b)); field_simp; ring
    rw [hdiff, abs_of_pos (div_pos hb (mul_pos hab1 hab))]
    exact (div_le_div_iff₀ (mul_pos hab1 hab) hab).mpr (by nlinarith)
  · have hdiff : leftProportion X (n + 1) ω - leftProportion X n ω =
        -(a / ((a + b + 1) * (a + b))) := by
      rw [leftProportion_def, leftProportion_def, hL, hR]
      change a / (a + (b + 1)) - a / (a + b) = -(a / ((a + b + 1) * (a + b))); field_simp; ring
    rw [hdiff, abs_neg, abs_of_pos (div_pos ha (mul_pos hab1 hab))]
    exact (div_le_div_iff₀ (mul_pos hab1 hab) hab).mpr (by nlinarith)
/-- One-step increment bound `|N_{n+1} - N_n| ≤ 1 / (n + 2)` along a valid `P_3` trajectory. -/
theorem abs_leftProportion_succ_sub_le {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {n : ℕ} {ω : Ω}
    (hv : ∀ m ≤ n, IsValidSegmentStep (fun j ↦ X j m ω) (fun j ↦ X j (m + 1) ω)) :
    |leftProportion X (n + 1) ω - leftProportion X n ω| ≤ 1 / ((n : ℝ) + 2) := by
  rw [← segmentWeight_sum_eq (X := X) (n := n) (ω := ω) (fun m hm ↦ hv m hm.le)]
  exact abs_leftProportion_succ_sub_le_inv_sum (hv n le_rfl)
/-- Multi-step increment bound on `leftProportion` over `k` valid steps from time `n`. -/
theorem abs_leftProportion_add_sub_le_div_sum {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {n k : ℕ} {ω : Ω}
    (hv : ∀ j < k, IsValidSegmentStep (fun i ↦ X i (n + j) ω) (fun i ↦ X i (n + j + 1) ω)) :
    |leftProportion X (n + k) ω - leftProportion X n ω| ≤
      (k : ℝ) / (segmentWeight X n (-1) ω + segmentWeight X n 0 ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum_ge : segmentWeight X n (-1) ω + segmentWeight X n 0 ω ≤
        segmentWeight X (n + k) (-1) ω + segmentWeight X (n + k) 0 ω := by
      simp only [segmentWeight_def]; gcongr <;>
        exact multiCrossingCount_mono X _ ω (Nat.le_add_right n k)
    have hstep := (abs_leftProportion_succ_sub_le_inv_sum (hv k (Nat.lt_succ_self k))).trans
      (one_div_le_one_div_of_le (segmentWeight_sum_pos X n ω) hsum_ge)
    have htri : |leftProportion X (n + (k + 1)) ω - leftProportion X n ω| ≤
        |leftProportion X (n + k) ω - leftProportion X n ω| +
        |leftProportion X (n + k + 1) ω - leftProportion X (n + k) ω| := by
      rw [show n + (k + 1) = n + k + 1 by omega]
      linarith [abs_sub_le (leftProportion X (n + k + 1) ω) (leftProportion X (n + k) ω)
        (leftProportion X n ω), abs_sub_comm (leftProportion X (n + k) ω)
        (leftProportion X (n + k + 1) ω)]
    calc |leftProportion X (n + (k + 1)) ω - leftProportion X n ω|
        ≤ (k : ℝ) / (segmentWeight X n (-1) ω + segmentWeight X n 0 ω) +
          1 / (segmentWeight X n (-1) ω + segmentWeight X n 0 ω) :=
            htri.trans (add_le_add (ih fun j hj ↦ hv j (Nat.lt_succ_of_lt hj)) hstep)
      _ = ((k + 1 : ℕ) : ℝ) / (segmentWeight X n (-1) ω + segmentWeight X n 0 ω) := by
            push_cast; ring
/-- Joint history filtration `ℋ_n = σ(X^{(j)}_m : m ≤ n, j ∈ Fin 2)` of two walkers on `P_3`. -/
def segmentHistory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) : Filtration ℕ mΩ := multiHistory X hX
/-- Unfolding identity for `segmentHistory`. -/
theorem segmentHistory_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) :
    segmentHistory X hX = multiHistory X hX := by rfl
/-- Evaluation of `segmentHistory` at time `n`. -/
theorem segmentHistory_apply {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    segmentHistory X hX n = ⨆ m ≤ n, ⨆ i : Fin 2, MeasurableSpace.comap (X i m) inferInstance := by
  rw [segmentHistory_def, multiHistory_apply]
/-- Spatial reflection leaves `segmentHistory` unchanged. -/
@[simp] theorem segmentHistory_neg {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) :
    segmentHistory (fun i n ω ↦ -X i n ω) (fun i n ↦ (hX i n).neg) = segmentHistory X hX := by
  refine Filtration.ext (funext fun n ↦ ?_); simp only [segmentHistory_apply]
  refine le_antisymm
    (iSup₂_le fun m hm ↦ iSup_le fun i ↦ le_iSup₂_of_le m hm (le_iSup_of_le i ?_))
    (iSup₂_le fun m hm ↦ iSup_le fun i ↦ le_iSup₂_of_le m hm (le_iSup_of_le i ?_))
  · exact Measurable.comap_le (comap_measurable (X i m)).neg
  · conv_lhs => rw [show X i m = fun ω ↦ -(-X i m ω) by ext ω; simp]
    exact Measurable.comap_le (comap_measurable (fun ω ↦ -X i m ω)).neg
/-- Measurability of `segmentNatWeight X n ℓ` with respect to `segmentHistory X hX n`. -/
theorem measurable_segmentNatWeight_history {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) (ℓ : ℤ) :
    Measurable[segmentHistory X hX n] (segmentNatWeight X n ℓ) := by
  rw [segmentHistory_def]; exact measurable_const.add (measurable_multiCrossingCount_history hX n ℓ)
/-- Measurability of `segmentWeight X n ℓ` with respect to `segmentHistory X hX n`. -/
theorem measurable_segmentWeight_history {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) (ℓ : ℤ) :
    Measurable[segmentHistory X hX n] (segmentWeight X n ℓ) := by
  rw [segmentHistory_def]; exact measurable_const.add
    ((measurable_of_countable (f := Nat.cast (R := ℝ))).comp
      (measurable_multiCrossingCount_history hX n ℓ))
/-- Measurability of `leftProportion X n` with respect to `segmentHistory X hX n`. -/
theorem measurable_leftProportion_history {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable[segmentHistory X hX n] (leftProportion X n) :=
  (measurable_segmentWeight_history hX n (-1)).div
    ((measurable_segmentWeight_history hX n (-1)).add (measurable_segmentWeight_history hX n 0))
/-- Measurability of `leftProportion X n` with respect to the ambient σ-algebra. -/
theorem measurable_leftProportion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable (leftProportion X n) :=
  (measurable_leftProportion_history hX n).mono ((segmentHistory X hX).le n) le_rfl
/-- Natural filtration `𝒢_n = σ(N_0, ..., N_n)` generated by `leftProportion X`. -/
noncomputable def proportionFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) : Filtration ℕ mΩ :=
  Filtration.natural (leftProportion X) fun n ↦ (measurable_leftProportion hX n).stronglyMeasurable
/-- Unfolding identity for `proportionFiltration`. -/
theorem proportionFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) :
    proportionFiltration X hX = Filtration.natural (leftProportion X)
      (fun n ↦ (measurable_leftProportion hX n).stronglyMeasurable) := by rfl
/-- Strong measurability of `leftProportion X m` with respect to `proportionFiltration X hX n`
whenever `m ≤ n`. -/
theorem stronglyMeasurable_leftProportion_proportionFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) {m n : ℕ} (hmn : m ≤ n) :
    StronglyMeasurable[proportionFiltration X hX n] (leftProportion X m) := by
  rw [proportionFiltration_def]; exact (Filtration.stronglyAdapted_natural
    (fun k ↦ (measurable_leftProportion hX k).stronglyMeasurable)).stronglyMeasurable_le hmn
/-- Every σ-algebra `proportionFiltration X hX n` is a sub-σ-algebra of `segmentHistory X hX n`. -/
theorem proportionFiltration_le_segmentHistory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    proportionFiltration X hX n ≤ segmentHistory X hX n := by
  rw [proportionFiltration_def]; exact iSup₂_le fun j hj ↦ Measurable.comap_le
    ((measurable_leftProportion_history hX j).mono ((segmentHistory X hX).mono hj) le_rfl)
/-- Subfiltration `ℱ_n = 𝒢_{4n}` sampling `proportionFiltration` at the 4-step meeting times. -/
noncomputable def proportionSubfiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) : Filtration ℕ mΩ where
  seq n := proportionFiltration X hX (4 * n)
  mono' _ _ hmn := (proportionFiltration X hX).mono (Nat.mul_le_mul_left 4 hmn)
  le' n := (proportionFiltration X hX).le (4 * n)
/-- Evaluation of `proportionSubfiltration` at index `n`. -/
@[simp] theorem proportionSubfiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    proportionSubfiltration X hX n = proportionFiltration X hX (4 * n) := by rfl
/-- At index `n`, `proportionFiltration X hX n` is contained in `proportionSubfiltration X hX n`. -/
theorem proportionFiltration_le_proportionSubfiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    proportionFiltration X hX n ≤ proportionSubfiltration X hX n := by
  rw [proportionSubfiltration_apply]; exact (proportionFiltration X hX).mono (by omega)
/-- The supremum σ-algebra of `proportionSubfiltration` equals that of `proportionFiltration`. -/
theorem iSup_proportionSubfiltration_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) :
    (⨆ n, proportionSubfiltration X hX n) = ⨆ n, proportionFiltration X hX n := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ ?_)
  · rw [proportionSubfiltration_apply]; exact le_iSup (fun m ↦ proportionFiltration X hX m) (4 * n)
  · exact (proportionFiltration_le_proportionSubfiltration X hX n).trans
      (le_iSup (fun m ↦ proportionSubfiltration X hX m) n)

private theorem stronglyMeasurable_fn_segmentWeight {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (f : ℝ → ℝ → ℝ) (m : ℕ) :
    StronglyMeasurable[segmentHistory X hX m]
      (fun ω ↦ f (segmentWeight X m (-1) ω) (segmentWeight X m 0 ω)) := by
  rw [segmentHistory_def]
  have hp : Measurable[multiHistory X hX m]
      (fun ω ↦ (multiCrossingCount X m (-1) ω, multiCrossingCount X m 0 ω)) :=
    (measurable_multiCrossingCount_history hX m (-1)).prodMk
      (measurable_multiCrossingCount_history hX m 0)
  exact ((measurable_of_countable
    (f := fun p : ℕ × ℕ ↦ f (1 + (p.1 : ℝ)) (1 + (p.2 : ℝ)))).comp hp).stronglyMeasurable
private theorem integrable_fn_segmentWeight {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (P : Measure Ω)
    [IsFiniteMeasure P] (f : ℝ → ℝ → ℝ) (m : ℕ) :
    Integrable (fun ω ↦ f (segmentWeight X m (-1) ω) (segmentWeight X m 0 ω)) P := by
  let g : ℕ × ℕ → ℝ := fun p ↦ f (1 + (p.1 : ℝ)) (1 + (p.2 : ℝ))
  let B : Finset (ℕ × ℕ) := Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1)
  refine Integrable.of_bound
    ((stronglyMeasurable_fn_segmentWeight hX f m).mono ((segmentHistory X hX).le m)
      ).aestronglyMeasurable (∑ p ∈ B, ‖g p‖) (ae_of_all _ fun ω ↦ ?_)
  have hmem : (multiCrossingCount X m (-1) ω, multiCrossingCount X m 0 ω) ∈ B :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (multiCrossingCount_le_two_mul X m (-1) ω)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (multiCrossingCount_le_two_mul X m 0 ω))⟩
  exact Finset.single_le_sum (f := fun p ↦ ‖g p‖) (fun _ _ ↦ norm_nonneg _) hmem

/-! ### Single-Walker Directional Transition Probability on $P_3$ -/

/-- Directional probability that a walker at `x` jumps right (`goRight = true`) or left
(`goRight = false`) given left and right edge weights `wL` and `wR`, reflecting inward off
`x < 0` and `x > 0`. -/
noncomputable def segmentDirProb (x : ℤ) (wL wR : ℝ) (goRight : Bool) : ℝ :=
  if x = 0 then if goRight then wR / (wL + wR) else wL / (wL + wR)
  else if x < 0 then if goRight then 1 else 0 else if goRight then 0 else 1
/-- Unfolding identity for `segmentDirProb`. -/
theorem segmentDirProb_def (x : ℤ) (wL wR : ℝ) (goRight : Bool) :
    segmentDirProb x wL wR goRight =
      if x = 0 then (if goRight then wR / (wL + wR) else wL / (wL + wR))
      else if x < 0 then (if goRight then 1 else 0) else (if goRight then 0 else 1) := by rfl
/-- Right-jump probability from `0`. -/
@[simp] theorem segmentDirProb_zero_true (wL wR : ℝ) :
    segmentDirProb 0 wL wR true = wR / (wL + wR) := by simp [segmentDirProb_def]
/-- Left-jump probability from `0`. -/
@[simp] theorem segmentDirProb_zero_false (wL wR : ℝ) :
    segmentDirProb 0 wL wR false = wL / (wL + wR) := by simp [segmentDirProb_def]
/-- Right-jump probability from `-1` equals `1`. -/
@[simp] theorem segmentDirProb_neg_one_true (wL wR : ℝ) :
    segmentDirProb (-1) wL wR true = 1 := by simp [segmentDirProb_def]
/-- Left-jump probability from `-1` equals `0`. -/
@[simp] theorem segmentDirProb_neg_one_false (wL wR : ℝ) :
    segmentDirProb (-1) wL wR false = 0 := by simp [segmentDirProb_def]
/-- Right-jump probability from `1` equals `0`. -/
@[simp] theorem segmentDirProb_one_true (wL wR : ℝ) :
    segmentDirProb 1 wL wR true = 0 := by simp [segmentDirProb_def]
/-- Left-jump probability from `1` equals `1`. -/
@[simp] theorem segmentDirProb_one_false (wL wR : ℝ) :
    segmentDirProb 1 wL wR false = 1 := by simp [segmentDirProb_def]
/-- Nonnegativity of `segmentDirProb` for positive edge weights. -/
theorem segmentDirProb_nonneg (x : ℤ) {wL wR : ℝ} (hwL : 0 < wL) (hwR : 0 < wR) (b : Bool) :
    0 ≤ segmentDirProb x wL wR b := by rw [segmentDirProb_def]; split_ifs <;> positivity
/-- Sum of right and left probabilities in `segmentDirProb` equals `1`. -/
theorem segmentDirProb_sum_bool (x : ℤ) {wL wR : ℝ} (hsum : wL + wR ≠ 0) :
    segmentDirProb x wL wR true + segmentDirProb x wL wR false = 1 := by
  simp only [segmentDirProb_def, ↓reduceIte, Bool.false_eq_true]
  split_ifs <;> [rw [← add_div, add_comm wR wL, div_self hsum]; norm_num; norm_num]
/-- Spatial reflection symmetry of `segmentDirProb`. -/
theorem segmentDirProb_neg (x : ℤ) (wL wR : ℝ) (b : Bool) :
    segmentDirProb (-x) wR wL (!b) = segmentDirProb x wL wR b := by
  rw [segmentDirProb_def, segmentDirProb_def]
  cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> first | omega | ring
/-- Any nonzero-probability transition of `segmentDirProb` from `x ∈ {-1, 0, 1}` lands in
`{-1, 0, 1}`. -/
theorem segmentDirProb_target_mem {x : ℤ} {wL wR : ℝ} {b : Bool}
    (hx : x ∈ ({-1, 0, 1} : Set ℤ)) (hp : segmentDirProb x wL wR b ≠ 0) :
    (if b then x + 1 else x - 1) ∈ ({-1, 0, 1} : Set ℤ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> cases b <;> simp at hp ⊢

/-! ### Alternating Two-Walker LERRW on $P_3$ -/

/-- Index of the walker moving at step `n` under alternating selection (`0` for even `n`, `1` for
odd `n`). -/
def activeAlternatingWalker (n : ℕ) : Fin 2 := if n % 2 = 0 then 0 else 1
/-- Unfolding identity for `activeAlternatingWalker`. -/
theorem activeAlternatingWalker_def (n : ℕ) :
    activeAlternatingWalker n = if n % 2 = 0 then 0 else 1 := by rfl
/-- At even steps `2 * k`, walker `0` is active. -/
@[simp] theorem activeAlternatingWalker_two_mul (k : ℕ) :
    activeAlternatingWalker (2 * k) = 0 := by simp [activeAlternatingWalker_def]
/-- At odd steps `2 * k + 1`, walker `1` is active. -/
@[simp] theorem activeAlternatingWalker_two_mul_add_one (k : ℕ) :
    activeAlternatingWalker (2 * k + 1) = 1 := by simp [activeAlternatingWalker_def]
/-- Two-walker linearly edge-reinforced random walk with alternating walker selection on
`{-1, 0, 1}`. -/
structure IsAlternatingSegmentERRW {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (P : Measure Ω) [IsProbabilityMeasure P] : Prop where
  /-- Each walker coordinate is measurable. -/
  measurable_X : ∀ i n, Measurable (X i n)
  /-- Both walkers start at the center `0` almost surely. -/
  init_pos : ∀ᵐ ω ∂P, ∀ i : Fin 2, X i 0 ω = 0
  /-- At step `n`, the active walker moves by `±1` within `{-1, 0, 1}` while the inactive walker
  remains fixed almost surely. -/
  step_support : ∀ n, ∀ᵐ ω ∂P,
    let i := activeAlternatingWalker n
    X i (n + 1) ω ∈ ({-1, 0, 1} : Set ℤ) ∧
    (X i (n + 1) ω = X i n ω + 1 ∨ X i (n + 1) ω = X i n ω - 1) ∧
    X (1 - i) (n + 1) ω = X (1 - i) n ω
  /-- Conditional probability that the active walker jumps right at step `n` given `ℋ_n`. -/
  condProb_right : ∀ n,
    let i := activeAlternatingWalker n
    P[{ω | X i (n + 1) ω = X i n ω + 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω}.indicator
      (1 : Ω → ℝ) | segmentHistory X measurable_X n] =ᵐ[P]
    fun ω ↦ segmentDirProb (X i n ω) (segmentWeight X n (-1) ω) (segmentWeight X n 0 ω) true
  /-- Conditional probability that the active walker jumps left at step `n` given `ℋ_n`. -/
  condProb_left : ∀ n,
    let i := activeAlternatingWalker n
    P[{ω | X i (n + 1) ω = X i n ω - 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω}.indicator
      (1 : Ω → ℝ) | segmentHistory X measurable_X n] =ᵐ[P]
    fun ω ↦ segmentDirProb (X i n ω) (segmentWeight X n (-1) ω) (segmentWeight X n 0 ω) false
/-- Proportion process `M_n^{\mathrm{alt}} = N_{4n}` sampled at the 4-step meeting times `4n`. -/
noncomputable def altMartingale {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  leftProportion X (4 * n) ω
/-- Unfolding identity for `altMartingale`. -/
theorem altMartingale_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    altMartingale X n ω = leftProportion X (4 * n) ω := by rfl
/-- At `n = 0`, `altMartingale` equals `1 / 2`. -/
@[simp] theorem altMartingale_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    altMartingale X 0 ω = 1 / 2 := by simp [altMartingale_def]
/-- Spatial reflection maps `altMartingale` to `1 - altMartingale`. -/
@[simp] theorem altMartingale_neg {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    altMartingale (fun i m ω ↦ -X i m ω) n ω = 1 - altMartingale X n ω := by
  simp [altMartingale_def]
/-- `altMartingale X n` is strongly measurable with respect to `proportionSubfiltration X hX n`. -/
theorem stronglyMeasurable_altMartingale_proportionSubfiltration {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n))
    (n : ℕ) : StronglyMeasurable[proportionSubfiltration X hX n] (altMartingale X n) := by
  rw [proportionSubfiltration_apply]
  exact stronglyMeasurable_leftProportion_proportionFiltration hX le_rfl

namespace IsAlternatingSegmentERRW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Almost surely, both walkers remain inside `{-1, 0, 1}` at all times. -/
theorem mem_segment_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n (i : Fin 2), X i n ω ∈ ({-1, 0, 1} : Set ℤ) := by
  filter_upwards [h.init_pos, ae_all_iff.mpr h.step_support] with ω h0 hstep n
  induction n with
  | zero => intro i; rw [h0 i]; simp
  | succ n ih =>
    intro j; rcases hstep n with ⟨hmem, _, hstay⟩
    by_cases hj : j = activeAlternatingWalker n
    · rwa [hj]
    · rw [fin2_ne_iff_eq_sub.mp hj, hstay]; exact ih _
/-- Almost surely, every step is a valid `P_3` transition. -/
theorem validSegmentStep_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n, IsValidSegmentStep (fun j ↦ X j n ω) (fun j ↦ X j (n + 1) ω) := by
  filter_upwards [h.mem_segment_ae, ae_all_iff.mpr h.step_support] with ω hmem hstep n
  rcases hstep n with ⟨_, hmove, hstay⟩
  exact ⟨fun j ↦ hmem n j, fun j ↦ hmem (n + 1) j, activeAlternatingWalker n, hmove, hstay⟩
/-- Almost surely, `w(n, -1) + w(n, 0) = n + 2` for all `n`. -/
theorem segmentWeight_sum_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, segmentWeight X n (-1) ω + segmentWeight X n 0 ω = (n : ℝ) + 2 := by
  filter_upwards [h.validSegmentStep_ae] with ω hv n; exact segmentWeight_sum_eq fun m _ ↦ hv m
/-- Almost surely, `|N_{n+1} - N_n| ≤ 1 / (n + 2)` for all `n`. -/
theorem abs_leftProportion_succ_sub_le_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      |leftProportion X (n + 1) ω - leftProportion X n ω| ≤ 1 / ((n : ℝ) + 2) := by
  filter_upwards [h.validSegmentStep_ae] with ω hv n
  exact abs_leftProportion_succ_sub_le fun m _ ↦ hv m
/-- Four-step parity cycle of walker positions for `IsAlternatingSegmentERRW`: both walkers occupy
`0` at `4n`, walker `0` is at `±1` and walker `1` at `0` at `4n + 1`, both are at `±1` at `4n + 2`,
and walker `0` is at `0` and walker `1` at `±1` at `4n + 3`. -/
theorem parity_positions_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      (X 0 (4 * n) ω = 0 ∧ X 1 (4 * n) ω = 0) ∧
      (|X 0 (4 * n + 1) ω| = 1 ∧ X 1 (4 * n + 1) ω = 0) ∧
      (|X 0 (4 * n + 2) ω| = 1 ∧ |X 1 (4 * n + 2) ω| = 1) ∧
      (X 0 (4 * n + 3) ω = 0 ∧ |X 1 (4 * n + 3) ω| = 1) := by
  have habs : ∀ z : ℤ, |z| = 1 ↔ z = 1 ∨ z = -1 := fun z ↦ abs_eq (by norm_num)
  filter_upwards [h.init_pos, ae_all_iff.mpr h.step_support] with ω h0 hstep
  have h4 (k : ℕ) (hk0 : X 0 (4 * k) ω = 0) (hk1 : X 1 (4 * k) ω = 0) :
      (|X 0 (4 * k + 1) ω| = 1 ∧ X 1 (4 * k + 1) ω = 0) ∧
      (|X 0 (4 * k + 2) ω| = 1 ∧ |X 1 (4 * k + 2) ω| = 1) ∧
      (X 0 (4 * k + 3) ω = 0 ∧ |X 1 (4 * k + 3) ω| = 1) ∧
      (X 0 (4 * (k + 1)) ω = 0 ∧ X 1 (4 * (k + 1)) ω = 0) := by
    let m := 4 * k; have hs0 := hstep m; have hs1 := hstep (m + 1)
    have hs2 := hstep (m + 2); have hs3 := hstep (m + 3)
    have ha (r : ℕ) : activeAlternatingWalker (m + r) = if r % 2 = 0 then 0 else 1 := by
      rw [activeAlternatingWalker_def]; split_ifs <;> omega
    rw [show m = m + 0 by rfl, ha 0] at hs0; rw [ha 1] at hs1; rw [ha 2] at hs2; rw [ha 3] at hs3
    simp only [Nat.add_zero, Set.mem_insert_iff, Set.mem_singleton_iff, Nat.add_assoc,
      Nat.reduceAdd, Nat.reduceMod, ↓reduceIte, one_ne_zero] at hs0 hs1 hs2 hs3
    rcases hs0 with ⟨_, hm0, hst0⟩; rcases hs1 with ⟨_, hm1, hst1⟩
    rcases hs2 with ⟨hm2_mem, hm2, hst2⟩; rcases hs3 with ⟨hm3_mem, hm3, hst3⟩
    change X 1 (m + 1) ω = X 1 m ω at hst0; change X 0 (m + 2) ω = X 0 (m + 1) ω at hst1
    change X 1 (m + 3) ω = X 1 (m + 2) ω at hst2; change X 0 (m + 4) ω = X 0 (m + 3) ω at hst3
    change X 0 m ω = 0 at hk0; change X 1 m ω = 0 at hk1
    rw [show 4 * (k + 1) = m + 4 by dsimp [m]; ring]
    change (|X 0 (m + 1) ω| = 1 ∧ X 1 (m + 1) ω = 0) ∧
      (|X 0 (m + 2) ω| = 1 ∧ |X 1 (m + 2) ω| = 1) ∧
      (X 0 (m + 3) ω = 0 ∧ |X 1 (m + 3) ω| = 1) ∧ (X 0 (m + 4) ω = 0 ∧ X 1 (m + 4) ω = 0)
    simp only [habs]; omega
  have hzero : ∀ n : ℕ, X 0 (4 * n) ω = 0 ∧ X 1 (4 * n) ω = 0 := fun n ↦ by
    induction n with
    | zero => exact ⟨h0 0, h0 1⟩
    | succ k ih => exact (h4 k ih.1 ih.2).2.2.2
  intro n; rcases hzero n with ⟨hk0, hk1⟩; rcases h4 n hk0 hk1 with ⟨h1, h2, h3, _⟩
  exact ⟨⟨hk0, hk1⟩, h1, h2, h3⟩
/-- Spatial reflection `(X 0, X 1) ↦ (-X 0, -X 1)` preserves `IsAlternatingSegmentERRW`. -/
theorem neg (h : IsAlternatingSegmentERRW X P) :
    IsAlternatingSegmentERRW (fun i n ω ↦ -X i n ω) P where
  measurable_X i n := (h.measurable_X i n).neg
  init_pos := by filter_upwards [h.init_pos] with ω hω i; simp [hω i]
  step_support n := by
    filter_upwards [h.step_support n] with ω ⟨hmem, hmove, hstay⟩
    refine ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢; omega, ?_,
      by simp [hstay]⟩
    rcases hmove with hm | hm <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
  condProb_right n := by
    dsimp only; let i := activeAlternatingWalker n
    rw [segmentHistory_neg X h.measurable_X,
      show {ω | -X i (n + 1) ω = -X i n ω + 1 ∧ -X (1 - i) (n + 1) ω = -X (1 - i) n ω} =
        {ω | X i (n + 1) ω = X i n ω - 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω} from by
        ext ω; simp only [Set.mem_ofPred_eq]; omega]
    filter_upwards [h.condProb_left n] with ω hω
    rw [hω, segmentWeight_neg, segmentWeight_neg]; norm_num
    exact (segmentDirProb_neg (X i n ω) _ _ false).symm
  condProb_left n := by
    dsimp only; let i := activeAlternatingWalker n
    rw [segmentHistory_neg X h.measurable_X,
      show {ω | -X i (n + 1) ω = -X i n ω - 1 ∧ -X (1 - i) (n + 1) ω = -X (1 - i) n ω} =
        {ω | X i (n + 1) ω = X i n ω + 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω} from by
        ext ω; simp only [Set.mem_ofPred_eq]; omega]
    filter_upwards [h.condProb_right n] with ω hω
    rw [hω, segmentWeight_neg, segmentWeight_neg]; norm_num
    exact (segmentDirProb_neg (X i n ω) _ _ true).symm

private theorem measurableSet_altBranch (h : IsAlternatingSegmentERRW X P) (n : ℕ) (d : ℤ) :
    let i := activeAlternatingWalker n
    MeasurableSet {ω | X i (n + 1) ω = X i n ω + d ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω} := by
  intro i
  exact (measurableSet_eq_fun (h.measurable_X i (n + 1)) ((h.measurable_X i n).add_const d)).inter
    (measurableSet_eq_fun (h.measurable_X (1 - i) (n + 1)) (h.measurable_X (1 - i) n))
/-- One-step conditional expectation formula for `IsAlternatingSegmentERRW` along the right and
left branches of `activeAlternatingWalker n`. -/
theorem condExp_step_of_branches (h : IsAlternatingSegmentERRW X P) (n : ℕ) {Z zR zL : Ω → ℝ}
    (hzR_sm : StronglyMeasurable[segmentHistory X h.measurable_X n] zR) (hzR_int : Integrable zR P)
    (hzL_sm : StronglyMeasurable[segmentHistory X h.measurable_X n] zL) (hzL_int : Integrable zL P)
    (hZ : ∀ᵐ ω ∂P,
      let i := activeAlternatingWalker n
      ((X i (n + 1) ω = X i n ω + 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω) → Z ω = zR ω) ∧
      ((X i (n + 1) ω = X i n ω - 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω) → Z ω = zL ω)) :
    P[Z | segmentHistory X h.measurable_X n] =ᵐ[P]
      fun ω ↦
        let i := activeAlternatingWalker n
        zR ω * segmentDirProb (X i n ω) (segmentWeight X n (-1) ω) (segmentWeight X n 0 ω) true +
        zL ω * segmentDirProb (X i n ω) (segmentWeight X n (-1) ω)
          (segmentWeight X n 0 ω) false := by
  let i := activeAlternatingWalker n
  let eR : Set Ω := {ω | X i (n + 1) ω = X i n ω + 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω}
  let eL : Set Ω := {ω | X i (n + 1) ω = X i n ω - 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω}
  have heR : MeasurableSet eR := h.measurableSet_altBranch n 1
  have heL : MeasurableSet eL := by
    simpa [eL, sub_eq_add_neg] using h.measurableSet_altBranch n (-1)
  have hdecomp : Z =ᵐ[P] zR * eR.indicator 1 + zL * eL.indicator 1 := by
    filter_upwards [h.step_support n, hZ] with ω ⟨_, hmove, hstay⟩ ⟨hR, hL⟩
    have hdisj : ¬(ω ∈ eR ∧ ω ∈ eL) := by simp only [eR, eL, Set.mem_ofPred_eq]; omega
    rcases hmove with hm | hm
    · have hmemR : ω ∈ eR := ⟨hm, hstay⟩
      simp [Pi.add_apply, Pi.mul_apply, hmemR, show ω ∉ eL from fun h ↦ hdisj ⟨hmemR, h⟩, hR hmemR]
    · have hmemL : ω ∈ eL := ⟨hm, hstay⟩
      simp [Pi.add_apply, Pi.mul_apply, hmemL, show ω ∉ eR from fun h ↦ hdisj ⟨h, hmemL⟩, hL hmemL]
  have hiR : Integrable (zR * eR.indicator (1 : Ω → ℝ)) P := by
    rw [show zR * eR.indicator (1 : Ω → ℝ) = eR.indicator zR from by
      ext ω; by_cases hω : ω ∈ eR <;> simp [hω]]; exact hzR_int.indicator heR
  have hiL : Integrable (zL * eL.indicator (1 : Ω → ℝ)) P := by
    rw [show zL * eL.indicator (1 : Ω → ℝ) = eL.indicator zL from by
      ext ω; by_cases hω : ω ∈ eL <;> simp [hω]]; exact hzL_int.indicator heL
  refine (condExp_congr_ae hdecomp).trans
    ((condExp_add hiR hiL (segmentHistory X h.measurable_X n)).trans ?_)
  have hcR := condExp_mul_of_stronglyMeasurable_left hzR_sm hiR
    ((integrable_const (1 : ℝ)).indicator heR)
  have hcL := condExp_mul_of_stronglyMeasurable_left hzL_sm hiL
    ((integrable_const (1 : ℝ)).indicator heL)
  filter_upwards [hcR, hcL, h.condProb_right n, h.condProb_left n] with ω h1 h2 hpR hpL
  simp only [Pi.add_apply, Pi.mul_apply] at h1 h2 ⊢; rw [h1, h2, hpR, hpL]
/-- Four-step conditional expectation formula for `IsAlternatingSegmentERRW`: conditioned on
`ℋ_{4n}`, the weights `(w(4(n+1), -1), w(4(n+1), 0))` transition from `(a, b)` to `(a + 4, b)`,
`(a, b + 4)`, `(a + 2, b + 2)`, and `(a + 2, b + 2)` with probabilities `a(a+1)/((a+b)(a+b+1))`,
`b(b+1)/((a+b)(a+b+1))`, `ba/((a+b)(a+b+1))`, and `ab/((a+b)(a+b+1))`. -/
theorem condExp_four_step (h : IsAlternatingSegmentERRW X P) (f : ℝ → ℝ → ℝ) (n : ℕ) :
    P[fun ω ↦ f (segmentWeight X (4 * (n + 1)) (-1) ω)
        (segmentWeight X (4 * (n + 1)) 0 ω) | segmentHistory X h.measurable_X (4 * n)] =ᵐ[P]
      fun ω ↦
        let a := segmentWeight X (4 * n) (-1) ω; let b := segmentWeight X (4 * n) 0 ω
        (a / (a + b)) * ((a + 1) / (a + b + 1)) * f (a + 4) b +
        (b / (a + b)) * ((b + 1) / (a + b + 1)) * f a (b + 4) +
        (b / (a + b)) * (a / (a + b + 1)) * f (a + 2) (b + 2) +
        (a / (a + b)) * (b / (a + b + 1)) * f (a + 2) (b + 2) := by
  let k := 4 * n
  let Z : Ω → ℝ := fun ω ↦ f (segmentWeight X (k + 4) (-1) ω) (segmentWeight X (k + 4) 0 ω)
  let a₁ : Ω → ℝ := segmentWeight X (k + 1) (-1); let b₁ : Ω → ℝ := segmentWeight X (k + 1) 0
  let z1R : Ω → ℝ := fun ω ↦
    if X 0 (k + 1) ω = -1 then f (a₁ ω + 1) (b₁ ω + 2) else f (a₁ ω) (b₁ ω + 3)
  let z1L : Ω → ℝ := fun ω ↦
    if X 0 (k + 1) ω = -1 then f (a₁ ω + 3) (b₁ ω) else f (a₁ ω + 2) (b₁ ω + 1)
  have hmeas0 : MeasurableSet[segmentHistory X h.measurable_X (k + 1)]
      {ω | X 0 (k + 1) ω = -1} := by
    rw [segmentHistory_def]
    exact (measurable_coord_multiHistory h.measurable_X 0 le_rfl) (measurableSet_singleton (-1))
  have hz1R_sm : StronglyMeasurable[segmentHistory X h.measurable_X (k + 1)] z1R :=
    StronglyMeasurable.piecewise hmeas0
      (stronglyMeasurable_fn_segmentWeight h.measurable_X (fun u v ↦ f (u + 1) (v + 2)) (k + 1))
      (stronglyMeasurable_fn_segmentWeight h.measurable_X (fun u v ↦ f u (v + 3)) (k + 1))
  have hz1L_sm : StronglyMeasurable[segmentHistory X h.measurable_X (k + 1)] z1L :=
    StronglyMeasurable.piecewise hmeas0
      (stronglyMeasurable_fn_segmentWeight h.measurable_X (fun u v ↦ f (u + 3) v) (k + 1))
      (stronglyMeasurable_fn_segmentWeight h.measurable_X (fun u v ↦ f (u + 2) (v + 1)) (k + 1))
  have hmeas0_amb : MeasurableSet {ω | X 0 (k + 1) ω = -1} :=
    (segmentHistory X h.measurable_X).le (k + 1) _ hmeas0
  have hz_int (g₁ g₂ : ℝ → ℝ → ℝ) : Integrable
      (fun ω ↦ if X 0 (k + 1) ω = -1 then g₁ (a₁ ω) (b₁ ω) else g₂ (a₁ ω) (b₁ ω)) P :=
    (((integrable_fn_segmentWeight h.measurable_X P g₁ (k + 1)).indicator hmeas0_amb).add
      ((integrable_fn_segmentWeight h.measurable_X P g₂ (k + 1)).indicator hmeas0_amb.compl)).congr
      (ae_of_all _ fun ω ↦ by by_cases hω : X 0 (k + 1) ω = -1 <;> simp [a₁, b₁, hω])
  have ha (r : ℕ) : activeAlternatingWalker (k + r) = if r % 2 = 0 then 0 else 1 := by
    rw [activeAlternatingWalker_def]; split_ifs <;> omega
  have ha_k0 : activeAlternatingWalker k = 0 := ha 0
  have ha_k1 : activeAlternatingWalker (k + 1) = 1 := ha 1
  have ha_k2 : activeAlternatingWalker (k + 2) = 0 := ha 2
  have ha_k3 : activeAlternatingWalker (k + 3) = 1 := ha 3
  have hw_step (m : ℕ) (ℓ : ℤ) (ω : Ω) : segmentWeight X (m + 1) ℓ ω = segmentWeight X m ℓ ω +
      (if edgeTraversed (X 0 m ω) (X 0 (m + 1) ω) ℓ then 1 else 0) +
      (if edgeTraversed (X 1 m ω) (X 1 (m + 1) ω) ℓ then 1 else 0) := by
    rw [segmentWeight_succ, Fin.sum_univ_two, add_assoc]
  have hstep1 : P[Z | segmentHistory X h.measurable_X (k + 1)] =ᵐ[P]
      fun ω ↦ z1R ω * (b₁ ω / (a₁ ω + b₁ ω)) + z1L ω * (a₁ ω / (a₁ ω + b₁ ω)) := by
    have hc1 := h.condExp_step_of_branches (k + 1) (Z := Z) hz1R_sm
      (hz_int (fun u v ↦ f (u + 1) (v + 2)) (fun u v ↦ f u (v + 3))) hz1L_sm
      (hz_int (fun u v ↦ f (u + 3) v) (fun u v ↦ f (u + 2) (v + 1))) ?_
    · filter_upwards [hc1, h.parity_positions_ae] with ω hω hpar
      have hx1_zero : X 1 (k + 1) ω = 0 := (hpar n).2.1.2
      simpa [ha_k1, hx1_zero, a₁, b₁] using hω
    · filter_upwards [h.parity_positions_ae, h.step_support (k + 2),
        h.step_support (k + 3)] with ω hpar hs2 hs3
      rcases hpar n with ⟨_, ⟨hx0_abs, hx1_0⟩, _, ⟨hx0_3, _⟩⟩
      have hx1_4 : X 1 (k + 4) ω = 0 := by
        rw [show k + 4 = 4 * (n + 1) by dsimp [k]; ring]; exact (hpar (n + 1)).1.2
      rw [ha_k2] at hs2; rw [ha_k3] at hs3
      rcases hs2 with ⟨_, _, hst2⟩; rcases hs3 with ⟨_, _, hst3⟩
      change X 1 (k + 3) ω = X 1 (k + 2) ω at hst2; change X 0 (k + 4) ω = X 0 (k + 3) ω at hst3
      change X 1 (k + 1) ω = 0 at hx1_0; change X 0 (k + 3) ω = 0 at hx0_3
      have hx0_4 : X 0 (k + 4) ω = 0 := hst3.trans hx0_3; rw [ha_k1]
      have hx0_cases : X 0 (k + 1) ω = 1 ∨ X 0 (k + 1) ω = -1 := (abs_eq (by norm_num)).mp hx0_abs
      have hexp (d : ℤ) (hd : X 1 (k + 2) ω = d) (hst1 : X 0 (k + 2) ω = X 0 (k + 1) ω) :
          Z ω = f (a₁ ω + ((if edgeTraversed (X 0 (k + 1) ω) 0 (-1) then 1 else 0) +
              (if edgeTraversed 0 d (-1) then 1 else 0) +
              (if edgeTraversed d 0 (-1) then 1 else 0)))
            (b₁ ω + ((if edgeTraversed (X 0 (k + 1) ω) 0 0 then 1 else 0) +
              (if edgeTraversed 0 d 0 then 1 else 0) +
              (if edgeTraversed d 0 0 then 1 else 0))) := by
        have hx1_3 : X 1 (k + 3) ω = d := hst2.trans hd; dsimp only [Z, a₁, b₁]
        rw [show k + 4 = (k + 3) + 1 by rfl, hw_step (k + 3), hw_step (k + 3),
          show k + 3 = (k + 2) + 1 by rfl, hw_step (k + 2), hw_step (k + 2),
          show k + 2 = (k + 1) + 1 by rfl, hw_step (k + 1), hw_step (k + 1),
          hx0_4, hx1_4, hx0_3, hx1_3, hst1, hd, hx1_0]
        simp only [not_edgeTraversed_self, ↓reduceIte]; ring_nf
      constructor <;> rintro ⟨hm1_step, hst1⟩ <;>
        (change X 0 (k + 2) ω = X 0 (k + 1) ω at hst1)
      · rw [hexp 1 (by change X 1 (k + 2) ω = X 1 (k + 1) ω + 1 at hm1_step; omega) hst1]
        dsimp only [z1R]; rcases hx0_cases with hx0 | hx0 <;>
          (rw [hx0]; simp only [edgeTraversed_iff]; norm_num)
      · rw [hexp (-1) (by change X 1 (k + 2) ω = X 1 (k + 1) ω - 1 at hm1_step; omega) hst1]
        dsimp only [z1L]; rcases hx0_cases with hx0 | hx0 <;>
          (rw [hx0]; simp only [edgeTraversed_iff]; norm_num)
  let W₁ : Ω → ℝ := fun ω ↦ z1R ω * (b₁ ω / (a₁ ω + b₁ ω)) + z1L ω * (a₁ ω / (a₁ ω + b₁ ω))
  let f0R (a b : ℝ) : ℝ :=
    f a (b + 4) * ((b + 1) / (a + b + 1)) + f (a + 2) (b + 2) * (a / (a + b + 1))
  let f0L (a b : ℝ) : ℝ :=
    f (a + 2) (b + 2) * (b / (a + b + 1)) + f (a + 4) b * ((a + 1) / (a + b + 1))
  let z0R : Ω → ℝ := fun ω ↦ f0R (segmentWeight X k (-1) ω) (segmentWeight X k 0 ω)
  let z0L : Ω → ℝ := fun ω ↦ f0L (segmentWeight X k (-1) ω) (segmentWeight X k 0 ω)
  have hstep0 : P[W₁ | segmentHistory X h.measurable_X k] =ᵐ[P]
      fun ω ↦
        let a := segmentWeight X k (-1) ω; let b := segmentWeight X k 0 ω
        z0R ω * (b / (a + b)) + z0L ω * (a / (a + b)) := by
    have hc0 := h.condExp_step_of_branches k (Z := W₁)
      (stronglyMeasurable_fn_segmentWeight h.measurable_X f0R k)
      (integrable_fn_segmentWeight h.measurable_X P f0R k)
      (stronglyMeasurable_fn_segmentWeight h.measurable_X f0L k)
      (integrable_fn_segmentWeight h.measurable_X P f0L k) ?_
    · filter_upwards [hc0, h.parity_positions_ae] with ω hω hpar
      have hx0_0 : X 0 k ω = 0 := (hpar n).1.1
      rw [hω]; simp [ha_k0, hx0_0, z0R, z0L]
    · filter_upwards [h.parity_positions_ae] with ω hpar
      rcases (hpar n).1 with ⟨hx0_0, hx1_0⟩
      change X 0 k ω = 0 at hx0_0; change X 1 k ω = 0 at hx1_0; rw [ha_k0]
      constructor <;> rintro ⟨hm0, hst0⟩ <;> (change X 1 (k + 1) ω = X 1 k ω at hst0)
      · have hx0_1 : X 0 (k + 1) ω = 1 := by omega
        dsimp only [W₁, z1R, z1L, z0R, f0R, a₁, b₁]
        rw [hw_step k (-1), hw_step k 0, hx0_0, hx1_0, hx0_1, hst0.trans hx1_0]
        simp only [edgeTraversed_iff]; norm_num; ring_nf
      · have hx0_1 : X 0 (k + 1) ω = -1 := by omega
        dsimp only [W₁, z1R, z1L, z0L, f0L, a₁, b₁]
        rw [hw_step k (-1), hw_step k 0, hx0_0, hx1_0, hx0_1, hst0.trans hx1_0]
        simp only [edgeTraversed_iff]; norm_num; ring_nf
  have htower := ((segmentHistory X h.measurable_X).condExp_condExp Z (Nat.le_succ k)).symm.trans
    (condExp_congr_ae hstep1)
  rw [show 4 * (n + 1) = k + 4 by ring]
  filter_upwards [htower.trans hstep0] with ω hω; rw [hω]; dsimp only [z0R, z0L, f0R, f0L, k]; ring
/-- Four-step conditional expectation formula conditioned on the coarser proportion filtration
`proportionFiltration X h.measurable_X (4 * n)`. -/
theorem condExp_four_step_proportionFiltration (h : IsAlternatingSegmentERRW X P)
    (f : ℝ → ℝ → ℝ) (n : ℕ) :
    P[fun ω ↦ f (segmentWeight X (4 * (n + 1)) (-1) ω)
        (segmentWeight X (4 * (n + 1)) 0 ω) | proportionFiltration X h.measurable_X (4 * n)] =ᵐ[P]
      fun ω ↦
        let a := segmentWeight X (4 * n) (-1) ω; let b := segmentWeight X (4 * n) 0 ω
        (a / (a + b)) * ((a + 1) / (a + b + 1)) * f (a + 4) b +
        (b / (a + b)) * ((b + 1) / (a + b + 1)) * f a (b + 4) +
        (b / (a + b)) * (a / (a + b + 1)) * f (a + 2) (b + 2) +
        (a / (a + b)) * (b / (a + b + 1)) * f (a + 2) (b + 2) := by
  let k := 4 * n; let S : ℝ := (k : ℝ) + 2
  let g (a b : ℝ) : ℝ :=
    (a / (a + b)) * ((a + 1) / (a + b + 1)) * f (a + 4) b +
    (b / (a + b)) * ((b + 1) / (a + b + 1)) * f a (b + 4) +
    (b / (a + b)) * (a / (a + b + 1)) * f (a + 2) (b + 2) +
    (a / (a + b)) * (b / (a + b + 1)) * f (a + 2) (b + 2)
  let G : Ω → ℝ := fun ω ↦ g (segmentWeight X k (-1) ω) (segmentWeight X k 0 ω)
  let hN : Ω → ℝ := fun ω ↦ ∑ p ∈ Finset.range (2 * k + 1),
    if leftProportion X k ω = (1 + (p : ℝ)) / S then g (1 + (p : ℝ)) (S - (1 + (p : ℝ))) else 0
  have hhN_sm : StronglyMeasurable[proportionFiltration X h.measurable_X k] hN := by
    rw [show hN = ∑ p ∈ Finset.range (2 * k + 1), fun ω : Ω ↦
      if leftProportion X k ω = (1 + (p : ℝ)) / S then
        g (1 + (p : ℝ)) (S - (1 + (p : ℝ))) else 0 from by ext ω; simp [hN]]
    exact Finset.stronglyMeasurable_sum _ fun p _ ↦ StronglyMeasurable.ite
      ((stronglyMeasurable_leftProportion_proportionFiltration h.measurable_X le_rfl).measurable
        (measurableSet_singleton _)) stronglyMeasurable_const stronglyMeasurable_const
  have hG_eq : G =ᵐ[P] hN := by
    filter_upwards [h.segmentWeight_sum_ae] with ω hsum
    have hsk : segmentWeight X k (-1) ω + segmentWeight X k 0 ω = S := hsum k
    have hS_ne : S ≠ 0 := by positivity
    let c0 := multiCrossingCount X k (-1) ω
    have hc0_mem : c0 ∈ Finset.range (2 * k + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (multiCrossingCount_le_two_mul X k (-1) ω))
    have hlp : leftProportion X k ω = (1 + (c0 : ℝ)) / S := by
      rw [leftProportion_def, hsk, segmentWeight_def]
    dsimp only [hN, G]; rw [Finset.sum_eq_single c0]
    · simp only [hlp, ↓reduceIte]; rw [← segmentWeight_def X k (-1) ω,
        show S - segmentWeight X k (-1) ω = segmentWeight X k 0 ω by linarith]
    · intro p _ hpc; refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hpc
      have hmul : (1 + (c0 : ℝ)) / S * S = (1 + (p : ℝ)) / S * S :=
        congrArg (· * S) (hlp.symm.trans heq)
      rw [div_mul_cancel₀ _ hS_ne, div_mul_cancel₀ _ hS_ne] at hmul
      exact Nat.cast_injective (R := ℝ) (by linarith)
    · intro habs; exact (habs hc0_mem).elim
  have hle := proportionFiltration_le_segmentHistory X h.measurable_X k
  have htower := (condExp_condExp_of_le hle ((segmentHistory X h.measurable_X).le k)).symm.trans
    (condExp_congr_ae ((h.condExp_four_step f n).trans hG_eq))
  have hhN_ce : P[hN | proportionFiltration X h.measurable_X k] = hN :=
    condExp_of_stronglyMeasurable ((proportionFiltration X h.measurable_X).le k) hhN_sm
      ((integrable_fn_segmentWeight h.measurable_X P g k).congr hG_eq)
  exact htower.trans ((EventuallyEq.of_eq hhN_ce).trans hG_eq.symm)

end IsAlternatingSegmentERRW

end Papers.arxiv_2311_08796

end
