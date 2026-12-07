module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v3), https://arxiv.org/abs/2301.12685v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Rearranged Worker Classes and Per-Block Unknown-Count Sequences

This module formalizes the worker-class rearrangement sequences and discrete majorization machinery
from Section IV-A2 (`\label{subsec:rearrange}`, Equations `\label{eq:rhozero}` and
`\label{eq:rhobigger}`) and Remark 6 (`appendix_new.tex`, lines 95--97) of Anindya Bijoy Das,
Aditya Ramamoorthy, David J. Love, and Christopher G. Brinton, *"Distributed Matrix Computations
with Low-weight Encodings"* (`arXiv:2301.12685v3`), proved under standard Lean axioms.

## Main declarations

* `perBlockBound`, `rhoZero`, `rhoStep`, `rhoSeq`: per-block `B`-support lower bound and rearranged
  unknown-count lower-bound sequence `\rho_i`.
* `perBlockBound_anti_of_rearranged`, `sum_rhoSeq_le_sum_mul_perBlockBound`: antitone property under
  rearrangement and discrete summation-by-parts prefix majorization.
* `card_filter_val_lt`, `card_filter_val_le`, `card_filter_val_gt_sub`,
  `sum_filter_gt_sub_le_mul`: prefix and tail cardinality/sum identities on `Fin k_A`.
* `alg2_weight_swap_symmetry`, `exists_alg2_weights`: symmetry of the `s < ω_A * ω_B` design
  constraint allowing `ω_A ≥ ω_B` (Remark 6) and joint feasibility of `(ω_A, ω_B)` for
  `3 ≤ k_B ≤ k_A` and `s ≤ k_A`.

## Source correspondence

* `\label{subsec:rearrange}`, `\label{eq:rhobigger}` -> `perBlockBound`,
  `rhoZero`, `rhoStep`, `rhoSeq`, `perBlockBound_anti_of_rearranged`,
  `sum_rhoSeq_le_sum_mul_perBlockBound`.
* Remark 6 (`appendix_new.tex`, lines 95--97) -> `alg2_weight_swap_symmetry`,
  `exists_alg2_weights`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12685

/-! ### Lower Bounds -/

/-- Minimum number of participating `B`-submatrices within `δ_val` worker nodes chosen from a
worker class of cardinality `c_val` (`k_B` or `k_B + 1`) under cyclic encoding weight `ω_B`. -/
def perBlockBound (ω_B k_B δ_val c_val : ℕ) : ℕ :=
  if δ_val = 0 then 0
  else if δ_val = 1 then ω_B
  else if c_val ≤ k_B then min (ω_B + δ_val - 1) k_B
  else min (ω_B + δ_val - 2) k_B

/-- Unfolded piecewise expression for `perBlockBound`. -/
theorem perBlockBound_def (ω_B k_B δ_val c_val : ℕ) :
    perBlockBound ω_B k_B δ_val c_val =
      if δ_val = 0 then 0 else if δ_val = 1 then ω_B
      else if c_val ≤ k_B then min (ω_B + δ_val - 1) k_B else min (ω_B + δ_val - 2) k_B := by rfl

/-- Zero chosen worker nodes contribute `0` to `perBlockBound`. -/
@[simp, grind =]
theorem perBlockBound_zero (ω_B k_B c_val : ℕ) :
    perBlockBound ω_B k_B 0 c_val = 0 := by rfl

/-- A single chosen worker node contributes `ω_B` to `perBlockBound`. -/
@[simp, grind =]
theorem perBlockBound_one (ω_B k_B c_val : ℕ) :
    perBlockBound ω_B k_B 1 c_val = ω_B := by rfl

/-- Evaluation of `perBlockBound` when `2 ≤ δ_val` and `c_val ≤ k_B`. -/
theorem perBlockBound_of_le {ω_B k_B δ_val c_val : ℕ} (hδ : 2 ≤ δ_val) (hc : c_val ≤ k_B) :
    perBlockBound ω_B k_B δ_val c_val = min (ω_B + δ_val - 1) k_B := by
  rw [perBlockBound_def]; split_ifs <;> omega

/-- Evaluation of `perBlockBound` when `2 ≤ δ_val` and `k_B < c_val`. -/
theorem perBlockBound_of_gt {ω_B k_B δ_val c_val : ℕ} (hδ : 2 ≤ δ_val) (hc : k_B < c_val) :
    perBlockBound ω_B k_B δ_val c_val = min (ω_B + δ_val - 2) k_B := by
  rw [perBlockBound_def]; split_ifs <;> omega

/-- Minimum number of participating unknowns `ω_A * perBlockBound` in the initial worker class. -/
def rhoZero (ω_A ω_B k_B δ_val c_val : ℕ) : ℕ := ω_A * perBlockBound ω_B k_B δ_val c_val

/-- Definitional expansion of `rhoZero` as `ω_A * perBlockBound ω_B k_B δ_val c_val`. -/
@[simp, grind =]
theorem rhoZero_def (ω_A ω_B k_B δ_val c_val : ℕ) :
    rhoZero ω_A ω_B k_B δ_val c_val = ω_A * perBlockBound ω_B k_B δ_val c_val := by rfl

/-- Minimum number of additional participating unknowns in a subsequent active rearranged class. -/
def rhoStep (ω_B k_B δ_val c_val : ℕ) : ℕ := perBlockBound ω_B k_B δ_val c_val

/-- Definitional expansion of `rhoStep` as `perBlockBound ω_B k_B δ_val c_val`. -/
@[simp, grind =]
theorem rhoStep_def (ω_B k_B δ_val c_val : ℕ) :
    rhoStep ω_B k_B δ_val c_val = perBlockBound ω_B k_B δ_val c_val := by rfl

/-- Lower-bound sequence on additional participating unknowns across classes `i : Fin k_A`. -/
def rhoSeq {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ) (i : Fin k_A) : ℕ :=
  if i.val = 0 then rhoZero ω_A ω_B k_B (δ i) (c i)
  else if i.val ≤ k_A - ω_A then rhoStep ω_B k_B (δ i) (c i) else 0

/-- Unfolded piecewise expression for `rhoSeq`. -/
theorem rhoSeq_def {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ) (i : Fin k_A) :
    rhoSeq ω_A ω_B k_B δ c i =
      if i.val = 0 then rhoZero ω_A ω_B k_B (δ i) (c i)
      else if i.val ≤ k_A - ω_A then rhoStep ω_B k_B (δ i) (c i) else 0 := by rfl

/-- Value of `rhoSeq` at index `i.val = 0`. -/
theorem rhoSeq_zero {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ) {i : Fin k_A}
    (hi : i.val = 0) : rhoSeq ω_A ω_B k_B δ c i = rhoZero ω_A ω_B k_B (δ i) (c i) := by
  simp [rhoSeq, hi]

/-- Value of `rhoSeq` on positive active indices `0 < i.val ≤ k_A - ω_A`. -/
theorem rhoSeq_of_pos_of_le {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ) {i : Fin k_A}
    (hi_pos : 0 < i.val) (hi_le : i.val ≤ k_A - ω_A) :
    rhoSeq ω_A ω_B k_B δ c i = rhoStep ω_B k_B (δ i) (c i) := by
  rw [rhoSeq_def]; split_ifs <;> omega

/-- Value of `rhoSeq` on tail indices `k_A - ω_A < i.val`. -/
theorem rhoSeq_of_gt {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ) {i : Fin k_A}
    (hi_gt : k_A - ω_A < i.val) : rhoSeq ω_A ω_B k_B δ c i = 0 := by
  rw [rhoSeq_def]; split_ifs <;> omega

/-- Factored form `(if i.val = 0 then ω_A else 1) * perBlockBound` of `rhoSeq` for active `i`. -/
theorem rhoSeq_eq_ite_mul_perBlockBound {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ)
    {i : Fin k_A} (hi : i.val ≤ k_A - ω_A) :
    rhoSeq ω_A ω_B k_B δ c i =
      (if i.val = 0 then ω_A else 1) * perBlockBound ω_B k_B (δ i) (c i) := by
  rw [rhoSeq_def, rhoZero_def, rhoStep_def]; split_ifs <;> omega

/-! ### Arithmetic and Rearrangement Properties of `perBlockBound` -/

/-- When `2 ≤ ω_B` and `δ_val ≤ k_B`, `perBlockBound` is at least `δ_val`. -/
theorem le_perBlockBound_of_le {ω_B k_B δ_val c_val : ℕ} (hω_B : 2 ≤ ω_B) (hδ : δ_val ≤ k_B) :
    δ_val ≤ perBlockBound ω_B k_B δ_val c_val := by
  rw [perBlockBound_def]; split_ifs <;> omega

/-- When `2 ≤ ω_B < k_B` and `k_B - ω_B + 2 ≤ δ_val`, `perBlockBound` saturates at `k_B`. -/
theorem perBlockBound_eq_of_ge {ω_B k_B δ_val c_val : ℕ}
    (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B) (hδ : k_B - ω_B + 2 ≤ δ_val) :
    perBlockBound ω_B k_B δ_val c_val = k_B := by
  rw [perBlockBound_def]; split_ifs <;> omega

/-- Saturation at `k_B` when `2 ≤ ω_B < k_B`, `δ_val = k_B - ω_B + 1`, and `c_val ≤ k_B`. -/
theorem perBlockBound_eq_of_eq_sub_add_one {ω_B k_B δ_val c_val : ℕ}
    (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B) (hδ : δ_val = k_B - ω_B + 1) (hc : c_val ≤ k_B) :
    perBlockBound ω_B k_B δ_val c_val = k_B := by
  rw [perBlockBound_def]; split_ifs <;> omega

/-- Excess bound `δ_val + (ω_B - 1) ≤ perBlockBound` when `1 ≤ δ_val ≤ k_B - ω_B + 1`,
`c_val ≤ k_B`, and `2 ≤ ω_B`. -/
theorem perBlockBound_sub_ge_of_le {ω_B k_B δ_val c_val : ℕ}
    (hω_B : 2 ≤ ω_B) (hδ_pos : 1 ≤ δ_val) (hδ_le : δ_val ≤ k_B - ω_B + 1) (hc : c_val ≤ k_B) :
    δ_val + (ω_B - 1) ≤ perBlockBound ω_B k_B δ_val c_val := by
  rw [perBlockBound_def]; split_ifs <;> omega

/-- Excess bound `δ_val + (ω_B - 2) ≤ perBlockBound` when `1 ≤ δ_val ≤ k_B - ω_B + 1`, `2 ≤ ω_B`. -/
theorem perBlockBound_sub_ge_of_gt {ω_B k_B δ_val c_val : ℕ}
    (hω_B : 2 ≤ ω_B) (hδ_pos : 1 ≤ δ_val) (hδ_le : δ_val ≤ k_B - ω_B + 1) :
    δ_val + (ω_B - 2) ≤ perBlockBound ω_B k_B δ_val c_val := by
  rw [perBlockBound_def]; split_ifs <;> omega

/-- Antitone property of `perBlockBound` under worker-class rearrangement: if `δ₂ ≤ δ₁` and ties
`δ₁ = δ₂` satisfy `c₁ ≤ c₂`, then `perBlockBound ω_B k_B δ₂ c₂ ≤ perBlockBound ω_B k_B δ₁ c₁`. -/
theorem perBlockBound_anti_of_rearranged {ω_B k_B δ₁ δ₂ c₁ c₂ : ℕ}
    (hω_B : 2 ≤ ω_B) (hω_k : ω_B ≤ k_B) (hδ : δ₂ ≤ δ₁) (hc : δ₁ = δ₂ → c₁ ≤ c₂) :
    perBlockBound ω_B k_B δ₂ c₂ ≤ perBlockBound ω_B k_B δ₁ c₁ := by
  rw [perBlockBound_def, perBlockBound_def]; split_ifs <;> omega

/-! ### Discrete Summation-by-Parts and Prefix Majorization -/

/-- Discrete summation-by-parts identity in `ℕ` for a non-increasing sequence `b` on `0, ..., N`. -/
theorem sum_mul_eq_prefix_mul_add_sum_sub (c b : ℕ → ℕ) :
    ∀ (N : ℕ), (∀ i j, i ≤ j → j ≤ N → b j ≤ b i) →
      ∑ j ∈ Finset.range (N + 1), c j * b j =
        (∑ j ∈ Finset.range (N + 1), c j) * b N +
          ∑ t ∈ Finset.range N, (∑ j ∈ Finset.range (t + 1), c j) * (b t - b (t + 1))
  | 0, _ => by simp
  | N + 1, hb => by
    have hbN : ∀ i j, i ≤ j → j ≤ N → b j ≤ b i := fun i j hij hjN ↦
      hb i j hij (Nat.le_succ_of_le hjN)
    rw [Finset.sum_range_succ (fun j ↦ c j * b j) (N + 1),
      sum_mul_eq_prefix_mul_add_sum_sub c b N hbN, Finset.sum_range_succ c (N + 1),
      Finset.sum_range_succ (fun t ↦ (∑ j ∈ Finset.range (t + 1), c j) * (b t - b (t + 1))) N]
    have hle : b (N + 1) ≤ b N := hb N (N + 1) (Nat.le_succ N) le_rfl
    set S := ∑ j ∈ Finset.range (N + 1), c j
    have hS : S * b N = S * b (N + 1) + S * (b N - b (N + 1)) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    rw [hS, Nat.add_mul]; omega

/-- Prefix majorization inequality for non-increasing weights `b`: if every prefix sum of `c₁` is
at most the corresponding prefix sum of `c₂`, then `∑ c₁ j * b j ≤ ∑ c₂ j * b j`. -/
theorem sum_mul_le_sum_mul_of_prefix_le (c₁ c₂ b : ℕ → ℕ) (N : ℕ)
    (hb : ∀ i j, i ≤ j → j ≤ N → b j ≤ b i)
    (hc : ∀ t ≤ N, ∑ j ∈ Finset.range (t + 1), c₁ j ≤ ∑ j ∈ Finset.range (t + 1), c₂ j) :
    ∑ j ∈ Finset.range (N + 1), c₁ j * b j ≤ ∑ j ∈ Finset.range (N + 1), c₂ j * b j := by
  rw [sum_mul_eq_prefix_mul_add_sum_sub c₁ b N hb, sum_mul_eq_prefix_mul_add_sum_sub c₂ b N hb]
  apply Nat.add_le_add (Nat.mul_le_mul_right (b N) (hc N le_rfl))
  exact Finset.sum_le_sum fun t ht ↦
    Nat.mul_le_mul_right (b t - b (t + 1)) (hc t (Nat.le_of_lt (Finset.mem_range.mp ht)))

/-- Prefix sum of `if j = 0 then ω_A else 1` over `Finset.range (t + 1)` equals `ω_A + t`. -/
theorem sum_range_ite_zero_eq_add (ω_A t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), (if j = 0 then ω_A else 1) = ω_A + t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih]; simp [Nat.add_assoc]

/-- Decomposition of the weighted sum with multiplier `ω_A` at `0` and `1` on `1, ..., N`. -/
theorem sum_range_ite_zero_mul_eq_add_sum_Icc (ω_A N : ℕ) (b : ℕ → ℕ) :
    ∑ j ∈ Finset.range (N + 1), (if j = 0 then ω_A else 1) * b j =
      ω_A * b 0 + ∑ j ∈ Finset.Icc 1 N, b j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul]; omega

/-- Majorization bound for `ω_A * b 0 + ∑ j ∈ Finset.Icc 1 N, b j` against `∑ a j * b j` when `b`
is non-increasing and prefix sums of `a` are at least `ω_A + t`. -/
theorem add_sum_Icc_le_sum_mul_of_prefix_le (ω_A N : ℕ) (a b : ℕ → ℕ)
    (hb : ∀ i j, i ≤ j → j ≤ N → b j ≤ b i)
    (ha : ∀ t ≤ N, ω_A + t ≤ ∑ j ∈ Finset.range (t + 1), a j) :
    ω_A * b 0 + ∑ j ∈ Finset.Icc 1 N, b j ≤ ∑ j ∈ Finset.range (N + 1), a j * b j := by
  rw [← sum_range_ite_zero_mul_eq_add_sum_Icc ω_A N b]
  refine sum_mul_le_sum_mul_of_prefix_le (fun j ↦ if j = 0 then ω_A else 1) a b N hb fun t ht ↦ ?_
  rw [sum_range_ite_zero_eq_add]; exact ha t ht

/-- Reindexing identity equating a sum over `{i : Fin k_A | i.val ≤ t}` (`t < k_A`) with a sum
over `Finset.range (t + 1)`. -/
theorem sum_filter_val_le_eq_sum_range {k_A : ℕ} (f : ℕ → ℕ) {t : ℕ} (ht : t < k_A) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ t), f i.val =
      ∑ j ∈ Finset.range (t + 1), f j := by
  symm
  refine Finset.sum_bij (fun j (hj : j ∈ Finset.range (t + 1)) ↦
    (⟨j, by rw [Finset.mem_range] at hj; omega⟩ : Fin k_A)) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
  · intro _ _; rfl

/-- Majorization of the active `rhoSeq` sum on `Fin k_A` by `∑ i, a i * perBlockBound` whenever
`(δ, c)` is rearranged and prefix sums of `a` satisfy `ω_A + t ≤ ∑_{j.val ≤ t} a j` for all
`t ≤ k_A - ω_A`. -/
theorem sum_rhoSeq_le_sum_mul_perBlockBound {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B ≤ k_B)
    (δ c a : Fin k_A → ℕ)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hc_tie : ∀ i j : Fin k_A, i ≤ j → δ i = δ j → c i ≤ c j)
    (ha : ∀ t ≤ k_A - ω_A,
      ω_A + t ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k_A ↦ j.val ≤ t), a j) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
      rhoSeq ω_A ω_B k_B δ c i ≤
        ∑ i : Fin k_A, a i * perBlockBound ω_B k_B (δ i) (c i) := by
  set W := Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A)
  have hN_lt : k_A - ω_A < k_A := by omega
  let aNat : ℕ → ℕ := fun j ↦ if h : j < k_A then a ⟨j, h⟩ else 0
  let bNat : ℕ → ℕ := fun j ↦
    if h : j < k_A then perBlockBound ω_B k_B (δ ⟨j, h⟩) (c ⟨j, h⟩) else 0
  have h_lhs : ∑ i ∈ W, rhoSeq ω_A ω_B k_B δ c i =
      ∑ j ∈ Finset.range (k_A - ω_A + 1), (if j = 0 then ω_A else 1) * bNat j := by
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
      (sum_filter_val_le_eq_sum_range (fun j ↦ (if j = 0 then ω_A else 1) * bNat j) hN_lt)
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [rhoSeq_eq_ite_mul_perBlockBound ω_A ω_B k_B δ c hi]; simp [bNat, i.isLt]
  have h_rhs_sub : ∑ j ∈ Finset.range (k_A - ω_A + 1), aNat j * bNat j =
      ∑ i ∈ W, a i * perBlockBound ω_B k_B (δ i) (c i) := by
    rw [← sum_filter_val_le_eq_sum_range (fun j ↦ aNat j * bNat j) hN_lt]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [aNat, bNat, i.isLt]
  have hbNat : ∀ i j, i ≤ j → j ≤ k_A - ω_A → bNat j ≤ bNat i := by
    intro i j hij hj
    have hi_lt : i < k_A := by omega
    have hj_lt : j < k_A := by omega
    simp only [bNat, hi_lt, hj_lt, ↓reduceDIte]
    have hij_fin : (⟨i, hi_lt⟩ : Fin k_A) ≤ ⟨j, hj_lt⟩ := hij
    exact perBlockBound_anti_of_rearranged hω_B hω_k (hδ_anti _ _ hij_fin) (hc_tie _ _ hij_fin)
  have haNat : ∀ t ≤ k_A - ω_A,
      ∑ j ∈ Finset.range (t + 1), (if j = 0 then ω_A else 1) ≤
        ∑ j ∈ Finset.range (t + 1), aNat j := by
    intro t ht
    rw [sum_range_ite_zero_eq_add, ← sum_filter_val_le_eq_sum_range aNat (by omega : t < k_A)]
    exact (ha t ht).trans_eq (Finset.sum_congr rfl fun i _ ↦ by simp [aNat, i.isLt])
  calc
    ∑ i ∈ W, rhoSeq ω_A ω_B k_B δ c i
      = ∑ j ∈ Finset.range (k_A - ω_A + 1), (if j = 0 then ω_A else 1) * bNat j := h_lhs
    _ ≤ ∑ j ∈ Finset.range (k_A - ω_A + 1), aNat j * bNat j :=
        sum_mul_le_sum_mul_of_prefix_le _ aNat bNat (k_A - ω_A) hbNat haNat
    _ = ∑ i ∈ W, a i * perBlockBound ω_B k_B (δ i) (c i) := h_rhs_sub
    _ ≤ ∑ i : Fin k_A, a i * perBlockBound ω_B k_B (δ i) (c i) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-! ### Prefix and Tail Cardinalities on `Fin k_A` -/

/-- Cardinality of `{i : Fin k_A | i.val < α}` equals `α` whenever `α ≤ k_A`. -/
theorem card_filter_val_lt (k_A α : ℕ) (hα : α ≤ k_A) :
    (Finset.univ.filter (fun i : Fin k_A ↦ i.val < α)).card = α := by
  conv_rhs => rw [← Finset.card_range α]
  refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · intro _ _ _ _ h; exact Fin.ext h
  · intro j hj; rw [Finset.mem_range] at hj; exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩

/-- Cardinality of `{i : Fin k_A | i.val ≤ m}` equals `m + 1` whenever `m < k_A`. -/
theorem card_filter_val_le (k_A m : ℕ) (hm : m < k_A) :
    (Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ m)).card = m + 1 := by
  have h_eq : Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ m) =
      Finset.univ.filter (fun i : Fin k_A ↦ i.val < m + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h_eq, card_filter_val_lt k_A (m + 1) (by omega)]

/-- Cardinality of `{i : Fin k_A | k_A - ω_A < i.val}` equals `ω_A - 1` when `1 ≤ ω_A ≤ k_A`. -/
theorem card_filter_val_gt_sub (k_A ω_A : ℕ) (hω_A : 1 ≤ ω_A) (hω_le : ω_A ≤ k_A) :
    (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)).card = ω_A - 1 := by
  have h_sum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k_A)))
    (p := fun i : Fin k_A ↦ i.val ≤ k_A - ω_A)
  simp only [Finset.card_univ, Fintype.card_fin, not_le,
    card_filter_val_le k_A (k_A - ω_A) (by omega)] at h_sum
  omega

/-- Upper bound `∑_{k_A - ω_A < j.val} δ j ≤ (ω_A - 1) * B` when every tail entry is at most `B`. -/
theorem sum_filter_gt_sub_le_mul {k_A ω_A B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_le : ω_A ≤ k_A) (δ : Fin k_A → ℕ)
    (hB : ∀ j : Fin k_A, k_A - ω_A < j.val → δ j ≤ B) :
    ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j ≤ (ω_A - 1) * B := by
  calc
    ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j
      ≤ (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)).card • B := by
        refine Finset.sum_le_card_nsmul _ _ B fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hB j hj
    _ = (ω_A - 1) * B := by
        rw [card_filter_val_gt_sub k_A ω_A hω_A hω_le]; rfl

/-! ### Weight-Swap Symmetry and Feasibility (Remark 6, `appendix_new.tex`, lines 95--97) -/

/-- Remark 6 design-parameter symmetry: because the straggler bound `s < ω_A * ω_B` is symmetric in
the encoding weights `(ω_A, ω_B)` and `k_B ≤ k_A`, setting `ω'_A = max ω_A ω_B` and
`ω'_B = min ω_A ω_B` preserves `1 < ω'_A < k_A`, `1 < ω'_B < k_B`, and `s < ω'_A * ω'_B` while
guaranteeing `ω'_B ≤ ω'_A`. -/
theorem alg2_weight_swap_symmetry {k_A k_B s ω_A ω_B : ℕ}
    (hk_AB : k_B ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hs_ω : s < ω_A * ω_B) :
    let ω'_A := max ω_A ω_B
    let ω'_B := min ω_A ω_B
    1 < ω'_A ∧ ω'_A < k_A ∧ 1 < ω'_B ∧ ω'_B < k_B ∧ ω'_B ≤ ω'_A ∧ s < ω'_A * ω'_B := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, min_le_max, ?_⟩
  rcases le_total ω_A ω_B with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.mul_comm]
    exact hs_ω
  · rw [max_eq_left h, min_eq_right h]
    exact hs_ω

/-- Universal feasibility of Algorithm 2 weights: for every `3 ≤ k_B ≤ k_A` and `s ≤ k_A`, valid
weights `(ω_A, ω_B)` exist satisfying `1 < ω_A < k_A`, `1 < ω_B < k_B`, `ω_B ≤ ω_A`, and
`s < ω_A * ω_B` (witnessed by `(k_A - 1, k_B - 1)`). -/
theorem exists_alg2_weights {k_A k_B s : ℕ} (hk_B : 3 ≤ k_B) (hk_AB : k_B ≤ k_A)
    (hs : s ≤ k_A) :
    ∃ ω_A ω_B : ℕ,
      1 < ω_A ∧ ω_A < k_A ∧ 1 < ω_B ∧ ω_B < k_B ∧ ω_B ≤ ω_A ∧ s < ω_A * ω_B := by
  refine ⟨k_A - 1, k_B - 1, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have h2 : 2 ≤ k_B - 1 := by omega
  have hmul : (k_A - 1) * 2 ≤ (k_A - 1) * (k_B - 1) := Nat.mul_le_mul_left (k_A - 1) h2
  omega

end Papers.arxiv_2301_12685
