module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Nikki Levering, "Minimizing
   the externalities variance in a LCFS-PR $M/G/1$ queue under various constraints",
   arXiv:2308.08189v1, https://arxiv.org/abs/2308.08189. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08189.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.Extr

import PaperLib.Algebra.Order.FloorDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous Minimization of Contiguous-Interval Demand Shortfall

Balanced gap bounds, rowwise objective decomposition, continuous minimization at zero remainder
and for positive remainder under balanced-gap agreement, parameter examples, and boundary cases.

## Main declarations

* `Papers.arxiv_2308_08189.tauU_eq_div`, `Papers.arxiv_2308_08189.tauL_eq_div`,
  `Papers.arxiv_2308_08189.objF_eq_sum_rowObjF`,
  `Papers.arxiv_2308_08189.rowObjF_lower_bound`.
* `Papers.arxiv_2308_08189.continuous_min_zero_remainder_mul`,
  `Papers.arxiv_2308_08189.continuous_min_zero_remainder`,
  `Papers.arxiv_2308_08189.continuous_min_pos_remainder`,
  `Papers.arxiv_2308_08189.continuous_min_pos_remainder_nonempty`,
  `Papers.arxiv_2308_08189.continuous_min_boundary_pred`.
* `Papers.arxiv_2308_08189.example1_suboptimal_and_decomposition`,
  `Papers.arxiv_2308_08189.example2_only_pos_remainder_applies`,
  `Papers.arxiv_2308_08189.example3_only_zero_remainder_applies`.

## Source correspondence

* `main.tex` (`arXiv:2308.08189v1`, Section 3, L755–L964):
  `\label{thm: continuous}`, `\label{def: f_j}`, `\label{example: suboptimal}`,
  `\label{thm: conjecture}`.
-/

public section

namespace Papers.arxiv_2308_08189

/-! ### Arithmetic of Balanced Gap Bounds and Quotient-Remainder Parameters -/

/-- Exact natural-division formula `τ_u(n, m) = (n + m + 1) / (m + 1)` for the ceiling gap. -/
theorem tauU_eq_div (n m : ℕ) : tauU n m = (n + m + 1) / (m + 1) := by
  rw [show tauU n m = ⌈((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)⌉₊ by simp [tauU_apply],
    Nat.ceil_div_eq_add_sub_one_div]; congr 1; omega
/-- Exact natural-division formula `τ_l(n, m) = (n + 1) / (m + 1)` for the floor gap. -/
theorem tauL_eq_div (n m : ℕ) : tauL n m = (n + 1) / (m + 1) := by
  rw [show tauL n m = ⌊((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)⌋₊ by simp [tauL_apply],
    Nat.floor_div_eq_div]
/-- The floor gap bound never exceeds the ceiling gap bound. -/
theorem tauL_le_tauU (n m : ℕ) : tauL n m ≤ tauU n m := by
  rw [tauL_eq_div, tauU_eq_div]; exact Nat.div_le_div_right (by omega)
/-- The ceiling gap bound exceeds the floor gap bound by at most `1`. -/
theorem tauU_le_tauL_add_one (n m : ℕ) : tauU n m ≤ tauL n m + 1 := by
  rw [tauU_eq_div, tauL_eq_div]
  have hlt : n + m + 1 < ((n + 1) / (m + 1) + 2) * (m + 1) := by
    linarith [Nat.mod_lt (n + 1) (Nat.succ_pos m), Nat.div_add_mod (n + 1) (m + 1),
      Nat.mul_comm (m + 1) ((n + 1) / (m + 1))]
  have hdiv := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr hlt
  rw [Nat.succ_eq_add_one] at hdiv; omega
/-- Whenever `m < n`, the ceiling gap bound satisfies `2 ≤ τ_u(n, m) ≤ n + 1 - m`. -/
theorem two_le_tauU_and_le (n m : ℕ) (hmn : m < n) : 2 ≤ tauU n m ∧ tauU n m ≤ n + 1 - m := by
  rw [tauU_eq_div]; refine ⟨(Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by omega), ?_⟩
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos m), Nat.succ_eq_add_one, Nat.succ_sub_one]
  have hmul : m ≤ m * (n + 1 - m) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (by omega : 1 ≤ n + 1 - m)
  have hexp : (m + 1) * (n + 1 - m) = m * (n + 1 - m) + (n + 1 - m) := Nat.succ_mul _ _; omega
/-- At an exact multiple `w = m * z` (`z > 0`), `quotientM` is `m` and `remainderR` is `0`. -/
theorem quotientM_and_remainderR_mul (z : ℝ) (hz : 0 < z) (m : ℕ) :
    quotientM z ((m : ℝ) * z) = m ∧ remainderR z ((m : ℝ) * z) = 0 := by
  have hdiv : (m : ℝ) * z / z = (m : ℝ) := mul_div_cancel_right₀ (m : ℝ) hz.ne'
  exact ⟨by rw [quotientM_apply, hdiv, Nat.floor_natCast],
    by rw [remainderR_apply, hdiv, Nat.floor_natCast, sub_self]⟩
/-- Bounds `0 ≤ remainderR x w < x`, `0 < complementY x w`, and workload identity (`w ≥ 0`). -/
theorem remainderR_and_complementY_props {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w) :
    0 ≤ remainderR x w ∧ remainderR x w < x ∧ 0 < complementY x w ∧
      complementY x w + remainderR x w = x ∧
      (quotientM x w : ℝ) * complementY x w + ((quotientM x w : ℝ) + 1) * remainderR x w = w := by
  have hr0 : 0 ≤ remainderR x w := by
    rw [remainderR_apply]; linarith [(le_div_iff₀ hx).mp (Nat.floor_le (div_nonneg hw hx.le))]
  have hrx : remainderR x w < x := by
    rw [remainderR_apply]; linarith [(div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (w / x))]
  have hy_eq : complementY x w = x - remainderR x w := by rw [complementY_apply, remainderR_apply]
  refine ⟨hr0, hrx, by linarith, by linarith, ?_⟩
  rw [hy_eq, remainderR_apply, quotientM_apply]; ring
private lemma nonneg_of_remainderR_pos {x w : ℝ} (hx : 0 < x) (hr0 : 0 < remainderR x w) :
    0 ≤ w := by
  by_contra hw; push Not at hw
  have hfl : ⌊w / x⌋₊ = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hw.le hx.le)
  rw [remainderR_apply, hfl, Nat.cast_zero, zero_mul, sub_zero] at hr0; linarith

/-! ### Row Decomposition, Convexity, and Universal Rowwise Lower Bound -/

/-- For `1 ≤ j ≤ n`, there are `n + 1 - j` contiguous subintervals of length `j` in `Fin n`. -/
theorem card_rowIndexSet (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (rowIndexSet n j).card = n + 1 - j := by
  refine (Finset.card_bij
    (fun (p : Fin n × Fin n) hp ↦ (⟨p.1.1, by
      obtain ⟨_, hlen⟩ := mem_rowIndexSet_iff.mp hp; have := p.2.2; omega⟩ : Fin (n + 1 - j)))
    (fun _ _ ↦ Finset.mem_univ _) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun k _ ↦ ⟨(⟨k.1, by omega⟩, ⟨k.1 + j - 1, by omega⟩),
      mem_rowIndexSet_iff.mpr ⟨Fin.mk_le_mk.mpr (by omega), by dsimp only; omega⟩,
      Fin.ext rfl⟩)).trans (Finset.card_fin (n + 1 - j))
  obtain ⟨hle₁, hlen₁⟩ := mem_rowIndexSet_iff.mp hp₁
  obtain ⟨hle₂, hlen₂⟩ := mem_rowIndexSet_iff.mp hp₂
  have hk : p₁.1.1 = p₂.1.1 := Fin.mk.inj heq
  have : p₁.1.1 ≤ p₁.2.1 := hle₁; have : p₂.1.1 ≤ p₂.2.1 := hle₂
  exact Prod.ext (Fin.ext hk) (Fin.ext (by omega))
/-- When `j = 0` or `n < j`, `rowIndexSet n j` is empty. -/
theorem rowIndexSet_eq_empty_of_gt {n j : ℕ} (h : j = 0 ∨ n < j) : rowIndexSet n j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  obtain ⟨hle, hlen⟩ := mem_rowIndexSet_iff.mp hp
  have : p.1.1 ≤ p.2.1 := hle; have := p.2.2; omega
/-- Rowwise partition of the objective: `f(v) = ∑_{j=1}^n f_j(v)`. -/
theorem objF_eq_sum_rowObjF {n : ℕ} (x : ℝ) (v : Fin n → ℝ) :
    objF x v = ∑ j ∈ Finset.Icc 1 n, rowObjF x j v := by
  let S : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≤ p.2
  have hobj : objF x v = ∑ p ∈ S, max (x - ∑ i ∈ Finset.Icc p.1 p.2, v i) 0 := by
    rw [objF_apply]; simp only [S, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_filter]; congr 1; ext l; simp
  rw [hobj]; simp only [rowObjF_apply]; rw [← Finset.sum_biUnion]
  · congr 1; ext p
    simp only [S, Finset.mem_biUnion, Finset.mem_Icc, mem_rowIndexSet_iff, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun hle ↦ ⟨p.2.1 - p.1.1 + 1, ⟨by omega, by have := p.2.2; omega⟩, hle, rfl⟩,
      fun ⟨_, _, hle, _⟩ ↦ hle⟩
  · intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((mem_rowIndexSet_iff.mp hp₁).2.symm.trans (mem_rowIndexSet_iff.mp hp₂).2)
private lemma card_rowIndexSet_containing_aux {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (i : Fin n) :
    ((rowIndexSet n j).filter fun p ↦ i ∈ Finset.Icc p.1 p.2).card =
      min i.1 (n - j) + 1 - (i.1 + 1 - j) := by
  refine (Finset.card_bij (t := Finset.Icc (i.1 + 1 - j) (min i.1 (n - j))) (fun p _ ↦ p.1.1)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun a ha ↦ ?_)).trans (by rw [Nat.card_Icc])
  · obtain ⟨hpR, hpi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hle, hlen⟩ := mem_rowIndexSet_iff.mp hpR
    have : p.1.1 ≤ i.1 := (Finset.mem_Icc.mp hpi).1
    have : i.1 ≤ p.2.1 := (Finset.mem_Icc.mp hpi).2
    have := p.2.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · obtain ⟨hle₁, hlen₁⟩ := mem_rowIndexSet_iff.mp (Finset.mem_filter.mp hp₁).1
    obtain ⟨hle₂, hlen₂⟩ := mem_rowIndexSet_iff.mp (Finset.mem_filter.mp hp₂).1
    have h11 : p₁.1.1 = p₂.1.1 := h
    have : p₁.1.1 ≤ p₁.2.1 := hle₁; have : p₂.1.1 ≤ p₂.2.1 := hle₂
    exact Prod.ext (Fin.ext h11) (Fin.ext (by omega))
  · obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    exact ⟨(⟨a, by omega⟩, ⟨a + j - 1, by omega⟩), Finset.mem_filter.mpr ⟨mem_rowIndexSet_iff.mpr
      ⟨Fin.mk_le_mk.mpr (by omega), by dsimp only; omega⟩,
      Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩⟩, rfl⟩
/-- Each coordinate `i : Fin n` belongs to at most `j` intervals `[k, ℓ]` of length `j`. -/
theorem card_rowIndexSet_containing_le {n : ℕ} (j : ℕ) (i : Fin n) :
    ((rowIndexSet n j).filter fun p ↦ i ∈ Finset.Icc p.1 p.2).card ≤ j := by
  by_cases hj : 1 ≤ j ∧ j ≤ n
  · rw [card_rowIndexSet_containing_aux hj.1 hj.2 i]; omega
  · rw [rowIndexSet_eq_empty_of_gt (by omega)]; simp
private lemma card_rowIndexSet_containing_eq {n j : ℕ} {i : Fin n} (hj1 : 1 ≤ j)
    (hjl : j ≤ i.1 + 1) (hju : i.1 + 1 ≤ n + 1 - j) :
    ((rowIndexSet n j).filter fun p ↦ i ∈ Finset.Icc p.1 p.2).card = j := by
  rw [card_rowIndexSet_containing_aux hj1 (by omega) i]; omega
private lemma sum_rowIndexSet_sum_Icc {n : ℕ} (j : ℕ) (v : Fin n → ℝ) :
    ∑ p ∈ rowIndexSet n j, ∑ i ∈ Finset.Icc p.1 p.2, v i =
      ∑ i : Fin n, (((rowIndexSet n j).filter
        fun p ↦ i ∈ Finset.Icc p.1 p.2).card : ℝ) * v i := by
  have h1 : ∑ p ∈ rowIndexSet n j, ∑ i ∈ Finset.Icc p.1 p.2, v i =
      ∑ p ∈ rowIndexSet n j, ∑ i : Fin n, if i ∈ Finset.Icc p.1 p.2 then v i else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
/-- Universal rowwise lower bound on `lambdaSet n w` (`1 ≤ j ≤ n`). -/
theorem rowObjF_lower_bound {n : ℕ} {x w : ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {v : Fin n → ℝ} (hv : v ∈ lambdaSet n w) :
    0 ≤ rowObjF x j v ∧ ((n + 1 - j : ℕ) : ℝ) * x - (j : ℝ) * w ≤ rowObjF x j v := by
  obtain ⟨hv_nonneg, hv_sum⟩ := mem_lambdaSet_iff.mp hv; rw [rowObjF_apply]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, ?_⟩
  have h1 := Finset.sum_le_sum fun p (_ : p ∈ rowIndexSet n j) ↦
    le_max_left (x - ∑ i ∈ Finset.Icc p.1 p.2, v i) 0
  have h2 : ∑ p ∈ rowIndexSet n j, (x - ∑ i ∈ Finset.Icc p.1 p.2, v i) =
      ((n + 1 - j : ℕ) : ℝ) * x - ∑ p ∈ rowIndexSet n j, ∑ i ∈ Finset.Icc p.1 p.2, v i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_rowIndexSet n j hj1 hjn, nsmul_eq_mul]
  have h3 : ∑ p ∈ rowIndexSet n j, ∑ i ∈ Finset.Icc p.1 p.2, v i ≤ (j : ℝ) * w := by
    rw [sum_rowIndexSet_sum_Icc]
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_rowIndexSet_containing_le j i)) (hv_nonneg i)
    rw [← Finset.mul_sum] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hv_sum (Nat.cast_nonneg j))
  linarith
/-- If `S ⊆ lambdaSet n w` consists of minimizers of `objF x`, so does `convexHull ℝ S`. -/
theorem convexHull_subset_minimizers {n : ℕ} {x w : ℝ} {S : Set (Fin n → ℝ)}
    (hS : ∀ v ∈ S, v ∈ lambdaSet n w ∧ IsMinOn (objF x) (lambdaSet n w) v) :
    convexHull ℝ S ⊆ {v ∈ lambdaSet n w | IsMinOn (objF x) (lambdaSet n w) v} := by
  refine convexHull_min (fun v hv ↦ hS v hv) fun u ⟨huL, huM⟩ v ⟨hvL, hvM⟩ a b ha hb hab ↦ ?_
  obtain ⟨hu0, hus⟩ := mem_lambdaSet_iff.mp huL; obtain ⟨hv0, hvs⟩ := mem_lambdaSet_iff.mp hvL
  refine ⟨mem_lambdaSet_iff.mpr ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu0 i))
    (mul_nonneg hb (hv0 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hus ha, mul_le_mul_of_nonneg_left hvs hb,
        show a * w + b * w = w by linear_combination w * hab]⟩, isMinOn_iff.mpr fun y hyL ↦ ?_⟩
  have hconv : objF x (a • u + b • v) ≤ a * objF x u + b * objF x v := by
    simp only [objF_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    rw [show x - ∑ i ∈ Finset.Icc k l, (a • u + b • v) i =
        a * (x - ∑ i ∈ Finset.Icc k l, u i) + b * (x - ∑ i ∈ Finset.Icc k l, v i) by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]; linear_combination -x * hab]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  linarith [mul_le_mul_of_nonneg_left (isMinOn_iff.mp huM y hyL) ha,
    mul_le_mul_of_nonneg_left (isMinOn_iff.mp hvM y hyL) hb,
    show a * objF x y + b * objF x y = objF x y by linear_combination objF x y * hab]
/-! ### Gap-Vector Evaluation at Zero Remainder and Rowwise Optimality Criterion -/
private lemma gammaPartialSum_zero {m : ℕ} (Δ : Fin (m + 1) → ℕ) : gammaPartialSum Δ 0 = 0 := by
  simp [gammaPartialSum_apply]
private lemma gammaPartialSum_succ {m : ℕ} (Δ : Fin (m + 1) → ℕ) {k : ℕ} (hk : k ≤ m) :
    gammaPartialSum Δ (k + 1) = gammaPartialSum Δ k + Δ ⟨k, by omega⟩ := by
  rw [gammaPartialSum_apply, gammaPartialSum_apply, show Finset.univ.filter
      (fun s : Fin (m + 1) ↦ s.1 < k + 1) = insert ⟨k, by omega⟩ (Finset.univ.filter
        fun s ↦ s.1 < k) by ext s; simp [Fin.ext_iff]; omega,
    Finset.sum_insert (by simp), add_comm]
private lemma gammaPartialSum_full {m : ℕ} (Δ : Fin (m + 1) → ℕ) :
    gammaPartialSum Δ (m + 1) = ∑ s, Δ s := by
  rw [gammaPartialSum_apply]; congr 1; ext; simp; omega
private lemma gammaPartialSum_add_gap_le {m : ℕ} {Δ : Fin (m + 1) → ℕ} {a b : ℕ}
    (hab : a < b) (hb : b ≤ m + 1) :
    gammaPartialSum Δ a + Δ ⟨a, by omega⟩ ≤ gammaPartialSum Δ b := by
  rw [← gammaPartialSum_succ Δ (by omega), gammaPartialSum_apply, gammaPartialSum_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun s hs ↦ by simp at hs ⊢; omega) (fun _ _ _ ↦ Nat.zero_le _)
private lemma isMiddlePoint_avg {a b : ℕ} (hab : a ≤ b) : IsMiddlePoint a b ((a + b) / 2) := by
  set q := (a + b) / 2 with hq_def; rw [isMiddlePoint_iff, mem_intInterval_iff]
  have hdiv : 2 * q + (a + b) % 2 = a + b := by rw [hq_def]; exact Nat.div_add_mod (a + b) 2
  have hrem : (a + b) % 2 = 0 ∨ (a + b) % 2 = 1 := by omega
  have hq : (a : ℝ) + (b : ℝ) = 2 * (q : ℝ) + (((a + b) % 2 : ℕ) : ℝ) := mod_cast hdiv.symm
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> [rw [Int.floor_le_iff]; rw [Int.le_ceil_iff]]
  all_goals
    rw [Int.cast_natCast]; rcases hrem with hr | hr <;> (rw [hr] at hq; push_cast at hq; linarith)
private lemma tauU_eq_tauL_or_succ (n m : ℕ) :
    ((n + 1) % (m + 1) = 0 ∧ tauU n m = tauL n m) ∨
      (0 < (n + 1) % (m + 1) ∧ tauU n m = tauL n m + 1) := by
  have hdiv := Nat.div_add_mod (n + 1) (m + 1)
  have hmod := Nat.mod_lt (n + 1) (Nat.succ_pos m); rw [Nat.succ_eq_add_one] at hmod
  by_cases hrem : (n + 1) % (m + 1) = 0
  · refine Or.inl ⟨hrem, ?_⟩; rw [tauU_eq_div, tauL_eq_div]
    rw [show n + m + 1 = m + (m + 1) * ((n + 1) / (m + 1)) by omega,
      Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt (Nat.lt_succ_self m),
      Nat.zero_add]
  · refine Or.inr ⟨by omega, le_antisymm (tauU_le_tauL_add_one n m) ?_⟩
    rw [tauU_eq_div, tauL_eq_div, Nat.le_div_iff_mul_le (Nat.succ_pos m), Nat.succ_eq_add_one,
      Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (m + 1)]; omega
/-- Every gap configuration in `Γ_{τ_u(n, m)}` has minimum gap at least `τ_l(n, m)`. -/
theorem tauL_le_of_isGammaGapConfig_tauU {n m : ℕ} {Δ : Fin (m + 1) → ℕ} {t : Fin (m + 1)}
    (hcfg : IsGammaGapConfig n m (tauU n m) Δ t) (s : Fin (m + 1)) : tauL n m ≤ Δ s := by
  obtain ⟨_, hsum, _, hdt, hbal⟩ := isGammaGapConfig_iff.mp hcfg
  by_cases hst : s = t
  · rw [hst, hdt]; exact tauL_le_tauU n m
  · have hm0 : 0 < m := by by_contra hm; exact hst (Fin.ext (by have := s.2; have := t.2; omega))
    have hsum_er : ∑ u ∈ Finset.univ.erase t, Δ u = n + 1 - tauU n m := by
      have := Finset.add_sum_erase Finset.univ Δ (Finset.mem_univ t)
      rw [hsum, hdt] at this; omega
    have hvals := (Optimization.isBalancedOn_iff_eq_div_or_succ (by simp) hm0 hsum_er).mp hbal s
      (Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩)
    have hmul_le : m * tauL n m + tauU n m ≤ n + 1 := by
      have hdiv := Nat.div_add_mod (n + 1) (m + 1); have htauL := tauL_eq_div n m
      rcases tauU_eq_tauL_or_succ n m with ⟨hrem, heq⟩ | ⟨hrem, heq⟩ <;>
        { have : (m + 1) * tauL n m + (n + 1) % (m + 1) = n + 1 := by rw [htauL]; omega
          linarith [Nat.succ_mul m (tauL n m)] }
    have hdiv_ge : tauL n m ≤ (n + 1 - tauU n m) / m :=
      (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; omega)
    rcases hvals with hs | hs <;> omega
/-- Constructor for `gammaSet` when `quotientM` and `remainderR` evaluate to `(m, r)`. -/
theorem mem_gammaSet_of_eq {n m δ : ℕ} {z w r : ℝ} (hq : quotientM z w = m)
    (hr : remainderR z w = r) (hδ1 : 1 ≤ δ) (hδn : δ ≤ n + 1)
    {Δ : Fin (m + 1) → ℕ} {t : Fin (m + 1)} {j : ℕ} (hcfg : IsGammaGapConfig n m δ Δ t)
    (hmid : IsMiddlePoint (gammaPartialSum Δ t.1 + 1) (gammaPartialSum Δ t.1 + δ - 1) j) :
    gammaVec z r Δ j ∈ gammaSet n z w δ := by
  subst hq; subst hr; exact mem_gammaSet_iff.mpr ⟨hδ1, hδn, Δ, t, j, hcfg, hmid, rfl⟩
/-- Zero-remainder constructor for `gammaSet n z (m * z) δ` when `2 ≤ δ ≤ n + 1` and `z > 0`. -/
theorem mem_gammaSet_mul_zero_rem {n m δ : ℕ} {z : ℝ} (hz : 0 < z) (hδ2 : 2 ≤ δ)
    (hδn : δ ≤ n + 1) {Δ : Fin (m + 1) → ℕ} {t : Fin (m + 1)}
    (hcfg : IsGammaGapConfig n m δ Δ t) :
    gammaVec z 0 Δ 0 ∈ gammaSet n z ((m : ℝ) * z) δ := by
  obtain ⟨hq, hr⟩ := quotientM_and_remainderR_mul z hz m
  let a := gammaPartialSum Δ t.1 + 1; let b := gammaPartialSum Δ t.1 + δ - 1
  have hvec : gammaVec (n := n) z 0 Δ 0 = gammaVec (n := n) z 0 Δ ((a + b) / 2) := by
    ext i; rw [gammaVec_apply, gammaVec_apply]; split_ifs <;> rfl
  rw [hvec]; exact mem_gammaSet_of_eq hq hr (by omega) hδn hcfg (isMiddlePoint_avg (by omega))
/-- Whenever `0 < z` and `m < n`, `gammaSet n z ((m : ℝ) * z) (tauU n m)` is nonempty. -/
theorem gammaSet_tauU_nonempty {n m : ℕ} (hmn : m < n) {z : ℝ} (hz : 0 < z) :
    (gammaSet n z ((m : ℝ) * z) (tauU n m)).Nonempty := by
  obtain ⟨ht2, ht_le⟩ := two_le_tauU_and_le n m hmn
  let Δ : Fin (m + 1) → ℕ := Optimization.canonicalEquipartition (m + 1) (n + 1)
  have h0_and_le : Δ 0 = tauU n m ∧ ∀ k, Δ k ≤ tauU n m := by
    rcases tauU_eq_tauL_or_succ n m with ⟨hrem, heq⟩ | ⟨hrem, heq⟩
    · refine ⟨?_, fun k ↦ ?_⟩ <;> [change Optimization.canonicalEquipartition _ _ 0 = _;
        change Optimization.canonicalEquipartition _ _ k ≤ _] <;>
      rw [Optimization.canonicalEquipartition_of_le (by simp [hrem]), ← tauL_eq_div, heq]
    · refine ⟨?_, fun k ↦ ?_⟩
      · change Optimization.canonicalEquipartition (m + 1) (n + 1) 0 = tauU n m
        rw [Optimization.canonicalEquipartition_of_lt (by simpa using hrem), ← tauL_eq_div, heq]
      · rcases Optimization.canonicalEquipartition_eq_div_or_succ (m + 1) (n + 1) k
          with hk | hk <;> (change Δ k = _ at hk; rw [hk, ← tauL_eq_div])
        · exact tauL_le_tauU n m
        · rw [heq]
  refine ⟨gammaVec z 0 Δ 0, mem_gammaSet_mul_zero_rem (t := 0) hz ht2 (by omega) ?_⟩
  exact isGammaGapConfig_iff.mpr ⟨Optimization.one_le_canonicalEquipartition (by omega),
    Optimization.sum_canonicalEquipartition (Nat.succ_pos m) (n + 1), h0_and_le.2, h0_and_le.1,
    fun i _ j _ ↦ Optimization.isBalancedOn_canonicalEquipartition (m + 1) (n + 1) i
      (Finset.mem_univ _) j (Finset.mem_univ _)⟩
private lemma gammaVec_zero_props {n m : ℕ} {z : ℝ} (hz : 0 ≤ z) {Δ : Fin (m + 1) → ℕ}
    (hone : ∀ s, 1 ≤ Δ s) (hsum : ∑ s, Δ s = n + 1) (j₀ : ℕ) :
    (∀ i : Fin n, gammaVec z 0 Δ j₀ i =
        if i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ) then z else 0) ∧
      gammaVec z 0 Δ j₀ ∈ lambdaSet n ((m : ℝ) * z) ∧
      ∑ i : Fin n, gammaVec z 0 Δ j₀ i = (m : ℝ) * z ∧
      ((Finset.univ.filter fun i : Fin n ↦
        i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ)).card = m) := by
  have hval : ∀ i : Fin n, gammaVec z 0 Δ j₀ i =
      if i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ) then z else 0 := fun i ↦ by
    rw [gammaVec_apply]; split_ifs <;> rfl
  have hinj : Set.InjOn (gammaPartialSum Δ) (Finset.Icc 1 m : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    obtain ⟨_, hk₁m⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk₁)
    obtain ⟨_, hk₂m⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk₂)
    rcases lt_trichotomy k₁ k₂ with h | rfl | h
    · have := gammaPartialSum_add_gap_le (Δ := Δ) h (by omega); have := hone ⟨k₁, by omega⟩; omega
    · rfl
    · have := gammaPartialSum_add_gap_le (Δ := Δ) h (by omega); have := hone ⟨k₂, by omega⟩; omega
  have hbnd : ∀ k ∈ Finset.Icc 1 m, 1 ≤ gammaPartialSum Δ k ∧ gammaPartialSum Δ k ≤ n := by
    intro k hk; obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have hlow := gammaPartialSum_add_gap_le (Δ := Δ) (a := 0) (b := k) (by omega) (by omega)
    have hhigh := gammaPartialSum_add_gap_le (Δ := Δ) (a := k) (b := m + 1) (by omega) le_rfl
    rw [gammaPartialSum_zero] at hlow; rw [gammaPartialSum_full, hsum] at hhigh
    have := hone ⟨0, by omega⟩; have := hone ⟨k, by omega⟩; exact ⟨by omega, by omega⟩
  have hcardA : (Finset.univ.filter fun i : Fin n ↦
      i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ)).card = m := by
    refine (Finset.card_bij (fun i _ ↦ i.1 + 1) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun y hy ↦ ?_)).trans
      (by rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨h1, _⟩ := hbnd k hk
    exact ⟨⟨gammaPartialSum Δ k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by dsimp only; rw [Nat.sub_add_cancel h1]; exact hy⟩,
      by dsimp only; exact Nat.sub_add_cancel h1⟩
  have hsum_vec : ∑ i : Fin n, gammaVec z 0 Δ j₀ i = (m : ℝ) * z := by
    simp_rw [hval]; rw [← Finset.sum_filter, Finset.sum_const, hcardA, nsmul_eq_mul]
  exact ⟨hval, mem_lambdaSet_iff.mpr
    ⟨fun i ↦ by rw [hval]; split_ifs <;> [exact hz; exact le_rfl], hsum_vec.le⟩, hsum_vec, hcardA⟩
private lemma zero_rem_interval_ge_of_gap_le {n m δ j : ℕ} {z : ℝ} (hz : 0 ≤ z)
    {Δ : Fin (m + 1) → ℕ} (hone : ∀ s, 1 ≤ Δ s) (hsum : ∑ s, Δ s = n + 1)
    (hmax : ∀ s, Δ s ≤ δ) (hj : δ ≤ j) (j₀ : ℕ) {p : Fin n × Fin n} (hp : p ∈ rowIndexSet n j) :
    z ≤ ∑ i ∈ Finset.Icc p.1 p.2, gammaVec z 0 Δ j₀ i := by
  obtain ⟨hle, hlen⟩ := mem_rowIndexSet_iff.mp hp
  have hp1_le : p.1.1 ≤ p.2.1 := hle; have hp2_lt : p.2.1 < n := p.2.2
  obtain ⟨hval, _, _, _⟩ := gammaVec_zero_props hz hone hsum j₀
  obtain ⟨k, hk, hk_gt, hk_ub⟩ : ∃ k ∈ Finset.Icc 1 m,
      p.1.1 < gammaPartialSum Δ k ∧ gammaPartialSum Δ k ≤ p.2.1 + 1 := by
    by_contra hno; push Not at hno
    have hind : ∀ k ≤ m, gammaPartialSum Δ k ≤ p.1.1 := fun k ↦ by
      induction k with
      | zero => intro _; rw [gammaPartialSum_zero]; omega
      | succ k ih =>
        intro hk1; have hstep := gammaPartialSum_succ Δ (by omega : k ≤ m)
        have hle_ub : gammaPartialSum Δ (k + 1) ≤ p.2.1 + 1 := by
          have := ih (by omega); have := hmax ⟨k, by omega⟩; omega
        by_contra hgt
        exact absurd hle_ub (not_le_of_gt (hno (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk1⟩)
          (Nat.lt_of_not_ge hgt)))
    have hfull := gammaPartialSum_succ Δ (k := m) le_rfl; rw [gammaPartialSum_full, hsum] at hfull
    have := hind m le_rfl; have := hmax ⟨m, by omega⟩; omega
  let i₀ : Fin n := ⟨gammaPartialSum Δ k - 1, by omega⟩
  have hi₀_mem : i₀ ∈ Finset.Icc p.1 p.2 := Finset.mem_Icc.mpr
    ⟨Fin.le_def.mpr (by change p.1.1 ≤ gammaPartialSum Δ k - 1; omega),
      Fin.le_def.mpr (by change gammaPartialSum Δ k - 1 ≤ p.2.1; omega)⟩
  have hi₀_in : i₀.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ) :=
    Finset.mem_image.mpr ⟨k, hk, by change _ = gammaPartialSum Δ k - 1 + 1; omega⟩
  have hi₀_val : gammaVec z 0 Δ j₀ i₀ = z :=
    by rw [hval, ite_eq_left_iff.mpr fun h ↦ absurd hi₀_in h]
  exact hi₀_val.symm.trans_le (Finset.single_le_sum
    (fun i _ ↦ by rw [hval]; split_ifs <;> [exact hz; exact le_rfl]) hi₀_mem)
private lemma zero_rem_interval_le_and_sum_of_gap_ge {n m g j : ℕ} {z : ℝ} (hz : 0 ≤ z)
    {Δ : Fin (m + 1) → ℕ} (hone : ∀ s, 1 ≤ Δ s) (hsum : ∑ s, Δ s = n + 1)
    (hmin : ∀ s, g ≤ Δ s) (hj1 : 1 ≤ j) (hjg : j ≤ g) (j₀ : ℕ) :
    (∀ p ∈ rowIndexSet n j, ∑ i ∈ Finset.Icc p.1 p.2, gammaVec z 0 Δ j₀ i ≤ z) ∧
      ∑ p ∈ rowIndexSet n j, ∑ i ∈ Finset.Icc p.1 p.2, gammaVec z 0 Δ j₀ i =
        (j : ℝ) * (m : ℝ) * z := by
  obtain ⟨hval, _, hsum_vec, _⟩ := gammaVec_zero_props hz hone hsum j₀
  have hsep : ∀ k₁ ∈ Finset.Icc 1 m, ∀ k₂ ∈ Finset.Icc 1 m, k₁ < k₂ →
      gammaPartialSum Δ k₁ + j ≤ gammaPartialSum Δ k₂ := fun k₁ _ k₂ hk₂ hlt ↦ by
    obtain ⟨_, hk₂m⟩ := Finset.mem_Icc.mp hk₂
    have := gammaPartialSum_add_gap_le (Δ := Δ) hlt (by omega); have := hmin ⟨k₁, by omega⟩; omega
  have hmargin : ∀ k ∈ Finset.Icc 1 m,
      j ≤ gammaPartialSum Δ k ∧ gammaPartialSum Δ k ≤ n + 1 - j := fun k hk ↦ by
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have hlow := gammaPartialSum_add_gap_le (Δ := Δ) (a := 0) (b := k) (by omega) (by omega)
    have hhigh := gammaPartialSum_add_gap_le (Δ := Δ) (a := k) (b := m + 1) (by omega) le_rfl
    rw [gammaPartialSum_zero] at hlow; rw [gammaPartialSum_full, hsum] at hhigh
    have := hmin ⟨0, by omega⟩; have := hmin ⟨k, by omega⟩; exact ⟨by omega, by omega⟩
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · obtain ⟨hle, hlen⟩ := mem_rowIndexSet_iff.mp hp; have hp12 : p.1.1 ≤ p.2.1 := hle
    let P := (Finset.Icc p.1 p.2).filter
      fun i : Fin n ↦ i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ)
    have hcardP : P.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
      obtain ⟨hi₁I, hi₁A⟩ := Finset.mem_filter.mp hi₁
      obtain ⟨hi₂I, hi₂A⟩ := Finset.mem_filter.mp hi₂
      obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.mem_image.mp hi₁A
      obtain ⟨k₂, hk₂, hk₂_eq⟩ := Finset.mem_image.mp hi₂A
      have : p.1.1 ≤ i₁.1 := (Finset.mem_Icc.mp hi₁I).1
      have : i₁.1 ≤ p.2.1 := (Finset.mem_Icc.mp hi₁I).2
      have : p.1.1 ≤ i₂.1 := (Finset.mem_Icc.mp hi₂I).1
      have : i₂.1 ≤ p.2.1 := (Finset.mem_Icc.mp hi₂I).2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have := hsep k₁ hk₁ k₂ hk₂ hlt; omega
      · exact Fin.ext (by omega)
      · have := hsep k₂ hk₂ k₁ hk₁ hgt; omega
    have hrw : ∑ i ∈ Finset.Icc p.1 p.2, gammaVec z 0 Δ j₀ i = (P.card : ℝ) * z := by
      simp_rw [hval]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrw]; nlinarith [(by exact_mod_cast hcardP : (P.card : ℝ) ≤ 1)]
  · rw [sum_rowIndexSet_sum_Icc]
    have hcard_eq : ∀ i : Fin n,
        (((rowIndexSet n j).filter fun p ↦ i ∈ Finset.Icc p.1 p.2).card : ℝ) *
          gammaVec z 0 Δ j₀ i = (j : ℝ) * gammaVec z 0 Δ j₀ i := fun i ↦ by
      by_cases hi : i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ)
      · obtain ⟨k, hk, hk_eq⟩ := Finset.mem_image.mp hi; obtain ⟨hjl, hju⟩ := hmargin k hk
        rw [card_rowIndexSet_containing_eq hj1 (hk_eq ▸ hjl) (hk_eq ▸ hju)]
      · rw [hval, ite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hcard_eq i, ← Finset.mul_sum, hsum_vec, mul_assoc]
private lemma sum_linear_rows_eq_optValue (n : ℕ) (x w : ℝ) :
    ∀ τ, 1 ≤ τ → τ ≤ n + 1 →
      ∑ j ∈ Finset.Icc 1 (τ - 1), (((n + 1 - j : ℕ) : ℝ) * x - (j : ℝ) * w) =
        continuousOptValue n x w τ := by
  intro τ hτ1; induction τ with
  | zero => omega
  | succ k ih =>
    intro hkn; rw [Nat.add_sub_cancel]; rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [continuousOptValue_apply]
    · rw [show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), ih hk0 (by omega), continuousOptValue_apply,
        continuousOptValue_apply, Nat.cast_sub (by omega : k ≤ n + 1)]; push_cast; ring
/-- Rowwise optimality criterion on `lambdaSet n w`. -/
theorem isMinOn_and_optValue_of_rowObjF {n τ : ℕ} {x w : ℝ} {vStar : Fin n → ℝ}
    (hv : vStar ∈ lambdaSet n w) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n + 1)
    (hlow : ∀ j ∈ Finset.Icc 1 (τ - 1),
      rowObjF x j vStar = ((n + 1 - j : ℕ) : ℝ) * x - (j : ℝ) * w)
    (hhigh : ∀ j ∈ Finset.Icc τ n, rowObjF x j vStar = 0) :
    IsMinOn (objF x) (lambdaSet n w) vStar ∧ objF x vStar = continuousOptValue n x w τ ∧
      IsLeast (objF x '' lambdaSet n w) (continuousOptValue n x w τ) := by
  have hmin : IsMinOn (objF x) (lambdaSet n w) vStar := isMinOn_iff.mpr fun v hvL ↦ by
    rw [objF_eq_sum_rowObjF x vStar, objF_eq_sum_rowObjF x v]
    refine Finset.sum_le_sum fun j hj ↦ ?_; obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
    obtain ⟨h0, hlin⟩ := rowObjF_lower_bound (x := x) hj1 hjn hvL
    by_cases hjt : j ≤ τ - 1
    · rw [hlow j (Finset.mem_Icc.mpr ⟨hj1, hjt⟩)]; exact hlin
    · rw [hhigh j (Finset.mem_Icc.mpr ⟨by omega, hjn⟩)]; exact h0
  have hval : objF x vStar = continuousOptValue n x w τ := by
    rw [objF_eq_sum_rowObjF, show Finset.Icc 1 n = Finset.Icc 1 (τ - 1) ∪ Finset.Icc τ n by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega),
      Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh, Finset.sum_const_zero, add_zero,
      sum_linear_rows_eq_optValue n x w τ hτ1 hτn]
  exact ⟨hmin, hval,
    ⟨⟨vStar, hv, hval⟩, fun _ ⟨v, hvL, hfv⟩ ↦ hfv ▸ hval ▸ isMinOn_iff.mp hmin v hvL⟩⟩
/-- Concrete values `τ_l = 3, τ_u = 4, f* = 66/5` at `n = 9, x = 11/10, w = 22/10`. -/
theorem continuousOptValue_fig3 :
    tauL 9 2 = 3 ∧ tauU 9 2 = 4 ∧
      continuousOptValue 9 (11 / 10) (22 / 10) (tauU 9 2) = 66 / 5 := by
  have htu : tauU 9 2 = 4 := by rw [tauU_eq_div]
  refine ⟨by rw [tauL_eq_div], htu, ?_⟩; rw [htu, continuousOptValue_apply]; norm_num
/-- Structural properties of any candidate `v ∈ gammaSet n z (m * z) (tauU n m)` (`z > 0`). -/
theorem gammaSet_zero_rem_props {n m : ℕ} {z : ℝ} (hz : 0 < z)
    {v : Fin n → ℝ} (hv : v ∈ gammaSet n z ((m : ℝ) * z) (tauU n m)) :
    v ∈ lambdaSet n ((m : ℝ) * z) ∧ (∑ i, v i = (m : ℝ) * z) ∧ (∀ i, v i ≤ z) ∧
      (m < n → v ∈ upsilonSet n z ((m : ℝ) * z)) ∧
      (∀ j, tauU n m ≤ j → ∀ p ∈ rowIndexSet n j, z ≤ ∑ i ∈ Finset.Icc p.1 p.2, v i) ∧
      (∀ j, 1 ≤ j → j ≤ tauL n m → (∀ p ∈ rowIndexSet n j, ∑ i ∈ Finset.Icc p.1 p.2, v i ≤ z) ∧
        ∑ p ∈ rowIndexSet n j, ∑ i ∈ Finset.Icc p.1 p.2, v i = (j : ℝ) * (m : ℝ) * z) := by
  obtain ⟨hq, hr⟩ := quotientM_and_remainderR_mul z hz m
  rw [mem_gammaSet_iff] at hv; revert hv; rw [hq, hr]
  rintro ⟨_, _, Δ, t, j₀, hcfg, _, rfl⟩
  obtain ⟨hone, hsum, hmax, _, _⟩ := isGammaGapConfig_iff.mp hcfg
  obtain ⟨hval, hvL, hsum_v, hcardA⟩ := gammaVec_zero_props hz.le hone hsum j₀
  refine ⟨hvL, hsum_v, fun i ↦ by rw [hval]; split_ifs <;> [exact le_rfl; exact hz.le],
    fun hmn ↦ ?_, fun j hj p hp ↦ zero_rem_interval_ge_of_gap_le hz.le hone hsum hmax hj j₀ hp,
    fun j hj1 hjL ↦ zero_rem_interval_le_and_sum_of_gap_ge hz.le hone hsum
      (tauL_le_of_isGammaGapConfig_tauU hcfg) hj1 hjL j₀⟩
  rw [mem_upsilonSet_iff, hq, hr]; obtain ⟨hv0, hvs⟩ := mem_lambdaSet_iff.mp hvL; classical
  have hiff_z (i : Fin n) : gammaVec z 0 Δ j₀ i = z ↔
      i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ) := by
    rw [hval]; by_cases hi : i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ) <;>
      simp [hi, hz.ne]
  have hiff_0 (i : Fin n) : gammaVec z 0 Δ j₀ i = 0 ↔
      ¬ i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ) := by
    rw [hval]; by_cases hi : i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ) <;>
      simp [hi, hz.ne']
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n ↦ i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ))
  rw [hcardA, Finset.card_fin] at htot; simp_rw [hiff_z, hiff_0]
  exact ⟨hv0, hvs, hcardA, by omega⟩
/-! ### Continuous Minimization at Zero Remainder (`r = 0`) and Suboptimality Example -/
/-- When `w = m x` (`x > 0`, `m < n`), `gammaSet n x (m * x) (tauU n m)` is nonempty, its convex
hull minimizes `objF x` on `lambdaSet`, and `continuousOptValue` is the minimum value. -/
theorem continuous_min_zero_remainder_mul {n m : ℕ} {x : ℝ} (hx : 0 < x) (hmn : m < n) :
    (gammaSet n x ((m : ℝ) * x) (tauU n m)).Nonempty ∧
      (∀ v ∈ gammaSet n x ((m : ℝ) * x) (tauU n m),
        v ∈ lambdaSet n ((m : ℝ) * x) ∧ IsMinOn (objF x) (lambdaSet n ((m : ℝ) * x)) v ∧
          objF x v = continuousOptValue n x ((m : ℝ) * x) (tauU n m)) ∧
      convexHull ℝ (gammaSet n x ((m : ℝ) * x) (tauU n m)) ⊆
        {v ∈ lambdaSet n ((m : ℝ) * x) | IsMinOn (objF x) (lambdaSet n ((m : ℝ) * x)) v} ∧
      IsLeast (objF x '' lambdaSet n ((m : ℝ) * x))
        (continuousOptValue n x ((m : ℝ) * x) (tauU n m)) := by
  obtain ⟨ht2, ht_le⟩ := two_le_tauU_and_le n m hmn
  obtain ⟨v₀, hv₀⟩ := gammaSet_tauU_nonempty hmn hx
  have hpt : ∀ v ∈ gammaSet n x ((m : ℝ) * x) (tauU n m),
      v ∈ lambdaSet n ((m : ℝ) * x) ∧ IsMinOn (objF x) (lambdaSet n ((m : ℝ) * x)) v ∧
        objF x v = continuousOptValue n x ((m : ℝ) * x) (tauU n m) := fun v hv ↦ by
    obtain ⟨hvL, _, _, _, hge, hle_sum⟩ := gammaSet_zero_rem_props hx hv
    have hτL := tauU_le_tauL_add_one n m
    have hopt := isMinOn_and_optValue_of_rowObjF (τ := tauU n m) (x := x) hvL (by omega)
      (by omega)
      (fun j hj ↦ by
        obtain ⟨hj1, hju⟩ := Finset.mem_Icc.mp hj; obtain ⟨hub, hs⟩ := hle_sum j hj1 (by omega)
        rw [rowObjF_apply, Finset.sum_congr rfl fun p hp ↦
          max_eq_left (sub_nonneg.mpr (hub p hp)), Finset.sum_sub_distrib, Finset.sum_const,
          card_rowIndexSet n j hj1 (by omega), nsmul_eq_mul, hs, mul_assoc])
      (fun j hj ↦ by
        rw [rowObjF_apply]; exact Finset.sum_eq_zero fun p hp ↦
          max_eq_right (sub_nonpos.mpr (hge j (Finset.mem_Icc.mp hj).1 p hp)))
    exact ⟨hvL, hopt.1, hopt.2.1⟩
  obtain ⟨hv₀L, hv₀M, hv₀V⟩ := hpt v₀ hv₀
  exact ⟨⟨v₀, hv₀⟩, hpt, convexHull_subset_minimizers fun v hv ↦ ⟨(hpt v hv).1, (hpt v hv).2.1⟩,
    ⟨⟨v₀, hv₀L, hv₀V⟩, fun _ ⟨v, hvL, hfv⟩ ↦ hfv ▸ hv₀V ▸ isMinOn_iff.mp hv₀M v hvL⟩⟩
/-- Continuous minimization at zero remainder (`0 < x`, `0 < w < n x`, `remainderR x w = 0`). -/
theorem continuous_min_zero_remainder {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw0 : 0 < w)
    (hwn : w < (n : ℝ) * x) (hr : remainderR x w = 0) :
    1 ≤ quotientM x w ∧ quotientM x w < n ∧
      (gammaSet n x w (tauU n (quotientM x w))).Nonempty ∧
      convexHull ℝ (gammaSet n x w (tauU n (quotientM x w))) ⊆
        {v ∈ lambdaSet n w | IsMinOn (objF x) (lambdaSet n w) v} ∧
      IsLeast (objF x '' lambdaSet n w) (continuousOptValue n x w (tauU n (quotientM x w))) := by
  set m := quotientM x w
  have hw_eq : w = (m : ℝ) * x := by
    have := hr; rw [remainderR_apply, ← quotientM_apply] at this; linarith
  have hm1 : 1 ≤ m := by
    by_contra hm0; rw [show m = 0 by omega, Nat.cast_zero, zero_mul] at hw_eq; linarith
  have hmn : m < n := by exact_mod_cast (mul_lt_mul_iff_left₀ hx).mp (hw_eq ▸ hwn)
  rw [hw_eq]; obtain ⟨hne, _, hconv, hleast⟩ := continuous_min_zero_remainder_mul hx hmn
  exact ⟨hm1, hmn, hne, hconv, hleast⟩

/-! ### Continuous Minimization for Positive Remainder (`0 < r < x`) and Examples -/

/-- The balanced ceiling gap `tauU n m` is antitone in `m`. -/
theorem tauU_succ_le (n m : ℕ) : tauU n (m + 1) ≤ tauU n m := by
  rw [tauU_apply, tauU_apply, Nat.cast_add, Nat.cast_one]
  exact Nat.ceil_mono (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
/-- Continuous minimization for `0 < remainderR x w` (`w < n x`, `x > 0`) under gap equality. -/
theorem continuous_min_pos_remainder {n : ℕ} {x w : ℝ} (hx : 0 < x) (hwn : w < (n : ℝ) * x)
    (hr0 : 0 < remainderR x w)
    (htau : tauU n (quotientM x w) = tauU n (quotientM x w + 1) ∨
      tauL n (quotientM x w) = tauL n (quotientM x w + 1))
    {vy vr : Fin n → ℝ}
    (hvy : vy ∈ gammaSet n (complementY x w)
      ((quotientM x w : ℝ) * complementY x w) (tauU n (quotientM x w)))
    (hvr : vr ∈ gammaSet n (remainderR x w)
      (((quotientM x w : ℝ) + 1) * remainderR x w) (tauU n (quotientM x w + 1))) :
    vy + vr ∈ lambdaSet n w ∧ IsMinOn (objF x) (lambdaSet n w) (vy + vr) ∧
      objF x (vy + vr) = continuousOptValue n x w (tauU n (quotientM x w)) ∧
      IsLeast (objF x '' lambdaSet n w) (continuousOptValue n x w (tauU n (quotientM x w))) := by
  obtain ⟨_, _, hy0, hyr, hmw⟩ :=
    remainderR_and_complementY_props hx (nonneg_of_remainderR_pos hx hr0)
  have hmn : quotientM x w < n := by
    have := hr0; rw [remainderR_apply, ← quotientM_apply] at this
    exact_mod_cast (mul_lt_mul_iff_left₀ hx).mp (by linarith : (quotientM x w : ℝ) * x < n * x)
  set m := quotientM x w; set y := complementY x w; set r := remainderR x w
  obtain ⟨ht2, ht_le⟩ := two_le_tauU_and_le n m hmn
  have hrm1 : (((m : ℝ) + 1) * r) = ((m + 1 : ℕ) : ℝ) * r := by push_cast; ring
  rw [hrm1] at hvr
  obtain ⟨hvyL, hvy_sum, _, _, hvy_ge, hvy_le⟩ := gammaSet_zero_rem_props hy0 hvy
  obtain ⟨hvrL, hvr_sum, _, _, hvr_ge, hvr_le⟩ := gammaSet_zero_rem_props hr0 hvr
  have hv_mem : vy + vr ∈ lambdaSet n w := mem_lambdaSet_iff.mpr
    ⟨fun i ↦ add_nonneg ((mem_lambdaSet_iff.mp hvyL).1 i) ((mem_lambdaSet_iff.mp hvrL).1 i), by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hvy_sum, hvr_sum, ← hrm1, hmw, le_rfl]⟩
  have hτL1 := tauU_le_tauL_add_one n m; have hτL2 := tauU_le_tauL_add_one n (m + 1)
  have hτ21 := tauU_succ_le n m
  have hg_both : tauU n m - 1 ≤ tauL n m ∧ tauU n m - 1 ≤ tauL n (m + 1) := by
    rcases htau with hu | hl <;> exact ⟨by omega, by omega⟩
  have hopt := isMinOn_and_optValue_of_rowObjF (τ := tauU n m) (x := x) hv_mem (by omega)
    (by omega)
    (fun j hj ↦ by
      obtain ⟨hj1, hju⟩ := Finset.mem_Icc.mp hj
      obtain ⟨hy_ub, hy_s⟩ := hvy_le j hj1 (by omega)
      obtain ⟨hr_ub, hr_s⟩ := hvr_le j hj1 (by omega)
      have hterm : ∀ p ∈ rowIndexSet n j, max (x - ∑ i ∈ Finset.Icc p.1 p.2, (vy + vr) i) 0 =
          x - ∑ i ∈ Finset.Icc p.1 p.2, vy i - ∑ i ∈ Finset.Icc p.1 p.2, vr i := fun p hp ↦ by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [max_eq_left (by linarith [hy_ub p hp, hr_ub p hp])]; ring
      rw [rowObjF_apply, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, card_rowIndexSet n j hj1 (by omega),
        nsmul_eq_mul, hy_s, hr_s, ← hmw]; push_cast; ring)
    (fun j hj ↦ by
      rw [rowObjF_apply]; refine Finset.sum_eq_zero fun p hp ↦ max_eq_right ?_
      simp only [Pi.add_apply, Finset.sum_add_distrib]; linarith [hvy_ge j
        (Finset.mem_Icc.mp hj).1 p hp, hvr_ge j (hτ21.trans (Finset.mem_Icc.mp hj).1) p hp])
  exact ⟨hv_mem, hopt.1, hopt.2.1, hopt.2.2⟩
/-- Joint non-vacuity when `0 < x`, `0 < remainderR x w`, and `quotientM x w + 1 < n`. -/
theorem continuous_min_pos_remainder_nonempty {n : ℕ} {x w : ℝ} (hx : 0 < x)
    (hr0 : 0 < remainderR x w) (hm : quotientM x w + 1 < n) :
    (gammaSet n (complementY x w)
        ((quotientM x w : ℝ) * complementY x w) (tauU n (quotientM x w))).Nonempty ∧
      (gammaSet n (remainderR x w)
        (((quotientM x w : ℝ) + 1) * remainderR x w) (tauU n (quotientM x w + 1))).Nonempty := by
  obtain ⟨_, _, hy0, _, _⟩ :=
    remainderR_and_complementY_props hx (nonneg_of_remainderR_pos hx hr0)
  have hrm1 : (((quotientM x w : ℝ) + 1) * remainderR x w) =
      ((quotientM x w + 1 : ℕ) : ℝ) * remainderR x w := by push_cast; ring
  rw [hrm1]; exact ⟨gammaSet_tauU_nonempty (by omega) hy0, gammaSet_tauU_nonempty hm hr0⟩
/-- Upper-boundary companion at `quotientM x w = n - 1` (`2 ≤ n`, `0 < r < x`), where adding the
all-`r` vector to any `vy ∈ gammaSet n y ((n - 1) y) 2` minimizes `objF x` with value `x - r`. -/
theorem continuous_min_boundary_pred {n : ℕ} {x w : ℝ} (hn : 2 ≤ n) (hx : 0 < x)
    (hr0 : 0 < remainderR x w) (hm : quotientM x w = n - 1) :
    tauL n (n - 1) = 1 ∧ tauL n n = 1 ∧ tauU n (n - 1) = 2 ∧
      (gammaSet n (complementY x w) (((n - 1 : ℕ) : ℝ) * complementY x w) 2).Nonempty ∧
      ∀ vy ∈ gammaSet n (complementY x w) (((n - 1 : ℕ) : ℝ) * complementY x w) 2,
        let vr : Fin n → ℝ := fun _ ↦ remainderR x w
        vy + vr ∈ lambdaSet n w ∧ IsMinOn (objF x) (lambdaSet n w) (vy + vr) ∧
          objF x (vy + vr) = continuousOptValue n x w 2 ∧
          continuousOptValue n x w 2 = x - remainderR x w := by
  obtain ⟨_, _, hy0, hyr, hmw⟩ :=
    remainderR_and_complementY_props hx (nonneg_of_remainderR_pos hx hr0)
  have htl1 : tauL n (n - 1) = 1 := by
    rw [tauL_eq_div, Nat.sub_add_cancel (by omega)]
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have htl2 : tauL n n = 1 := by rw [tauL_eq_div, Nat.div_self (by omega)]
  have htu1 : tauU n (n - 1) = 2 := by
    rw [tauU_eq_div, show n + (n - 1) + 1 = 2 * n by omega,
      show n - 1 + 1 = n by omega, Nat.mul_div_left 2 (by omega)]
  refine ⟨htl1, htl2, htu1, htu1 ▸ gammaSet_tauU_nonempty (by omega) hy0, fun vy hvy ↦ ?_⟩
  rw [← htu1] at hvy
  obtain ⟨hvyL, hvy_sum, _, _, hvy_ge, hvy_le⟩ := gammaSet_zero_rem_props hy0 hvy
  let vr : Fin n → ℝ := fun _ ↦ remainderR x w
  have hmw' : ((n - 1 : ℕ) : ℝ) * complementY x w + (n : ℝ) * remainderR x w = w := by
    rwa [hm, show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num] at hmw
  have hv_mem : vy + vr ∈ lambdaSet n w := mem_lambdaSet_iff.mpr
    ⟨fun i ↦ add_nonneg ((mem_lambdaSet_iff.mp hvyL).1 i) hr0.le, by
      simp only [vr, Pi.add_apply, Finset.sum_add_distrib, hvy_sum, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, hmw', le_rfl]⟩
  have hopt := isMinOn_and_optValue_of_rowObjF (τ := 2) (x := x) hv_mem (by omega) (by omega)
    (fun j hj ↦ by
      obtain rfl : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
      obtain ⟨hy_ub, hy_s⟩ := hvy_le 1 le_rfl htl1.ge
      have hterm : ∀ p ∈ rowIndexSet n 1, max (x - ∑ i ∈ Finset.Icc p.1 p.2, (vy + vr) i) 0 =
          x - ∑ i ∈ Finset.Icc p.1 p.2, vy i - remainderR x w := fun p hp ↦ by
        obtain ⟨hle, hlen⟩ := mem_rowIndexSet_iff.mp hp
        have hpeq : p.2 = p.1 := Fin.ext (by have : p.1.1 ≤ p.2.1 := hle; omega)
        have hub := hy_ub p hp
        simp only [hpeq, Finset.Icc_self, Finset.sum_singleton, Pi.add_apply, vr] at hub ⊢
        rw [max_eq_left (by linarith)]; ring
      rw [rowObjF_apply, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        card_rowIndexSet n 1 le_rfl (by omega), Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul,
        hy_s]; push_cast; linarith)
    (fun j hj ↦ by
      rw [rowObjF_apply]; refine Finset.sum_eq_zero fun p hp ↦ max_eq_right ?_
      have hr_ge : remainderR x w ≤ ∑ i ∈ Finset.Icc p.1 p.2, vr i :=
        Finset.single_le_sum (fun _ _ ↦ hr0.le) (Finset.mem_Icc.mpr ⟨le_rfl,
          (mem_rowIndexSet_iff.mp hp).1⟩)
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      linarith [hvy_ge j (htu1.symm ▸ (Finset.mem_Icc.mp hj).1) p hp])
  refine ⟨hv_mem, hopt.1, hopt.2.1, ?_⟩
  rw [continuousOptValue_apply, show remainderR x w = w - ((n - 1 : ℕ) : ℝ) * x by
    rw [remainderR_apply, ← quotientM_apply, hm], Nat.cast_sub (by omega : 1 ≤ n)]; norm_num; ring
/-- Combinatorial optimal candidate `(0, 1, 0, 0, 1, 1/5, 0)` at `n = 7, x = 1, w = 11/5`. -/
noncomputable def example1CombVec : Fin 7 → ℝ := ![0, 1, 0, 0, 1, 1 / 5, 0]
/-- Definitional formula for `example1CombVec`. -/
theorem example1CombVec_def : example1CombVec = ![0, 1, 0, 0, 1, 1 / 5, 0] := by rfl
/-- Continuous optimal vector `(0, 1/5, 4/5, 1/5, 4/5, 1/5, 0)` at `n = 7, x = 1, w = 11/5`. -/
noncomputable def example1ContVec : Fin 7 → ℝ := ![0, 1 / 5, 4 / 5, 1 / 5, 4 / 5, 1 / 5, 0]
/-- Definitional formula for `example1ContVec`. -/
theorem example1ContVec_def :
    example1ContVec = ![0, 1 / 5, 4 / 5, 1 / 5, 4 / 5, 1 / 5, 0] := by rfl
/-- Suboptimality of `example1CombVec` (`33/5`) on `lambdaSet 7 (11/5)` and convex-combination
decomposition of the global continuous minimizer `example1ContVec` (`32/5`). -/
theorem example1_suboptimal_and_decomposition :
    example1CombVec ∈ gammaSet 7 1 (11 / 5) 3 ∧ example1CombVec ∈ upsilonSet 7 1 (11 / 5) ∧
      objF 1 example1CombVec = 33 / 5 ∧ example1ContVec ∈ lambdaSet 7 (11 / 5) ∧
      IsMinOn (objF 1) (lambdaSet 7 (11 / 5)) example1ContVec ∧
      objF 1 example1ContVec = 32 / 5 ∧
      ¬ IsMinOn (objF 1) (lambdaSet 7 (11 / 5)) example1CombVec ∧
      example1ContVec =
        (4 / 5 : ℝ) • ![0, 0, 1, 0, 1, 0, 0] + (1 / 5 : ℝ) • ![0, 1, 0, 1, 0, 1, 0] ∧
      ![0, 0, 1, 0, 1, 0, 0] ∈ gammaSet 7 1 2 (tauU 7 2) ∧
      ![0, 1, 0, 1, 0, 1, 0] ∈ gammaSet 7 1 3 (tauU 7 3) := by
  have hqm : quotientM 1 (11 / 5) = 2 := by rw [quotientM_apply]; norm_num
  have hrm : remainderR 1 (11 / 5) = 1 / 5 := by rw [remainderR_apply]; norm_num
  have hym : complementY 1 (11 / 5) = 4 / 5 := by rw [complementY_apply]; norm_num
  have htu2 : tauU 7 2 = 3 := by rw [tauU_eq_div]
  have htu3 : tauU 7 3 = 2 := by rw [tauU_eq_div]
  have h233 : (Finset.Icc 1 2).image (gammaPartialSum ![2, 3, 3]) = {2, 5} := by
    rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, gammaPartialSum_apply]; decide
  have h323 : (Finset.Icc 1 2).image (gammaPartialSum ![3, 2, 3]) = {3, 5} := by
    rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, gammaPartialSum_apply]; decide
  have h2222 : (Finset.Icc 1 3).image (gammaPartialSum ![2, 2, 2, 2]) = {2, 4, 6} := by
    rw [show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, gammaPartialSum_apply]; decide
  have hcomb_gamma : example1CombVec ∈ gammaSet 7 1 (11 / 5) 3 := by
    rw [show example1CombVec = gammaVec 1 (1 / 5) ![2, 3, 3] 6 by
      ext i; rw [example1CombVec_def, gammaVec_apply, h233]; fin_cases i <;> norm_num]
    refine mem_gammaSet_of_eq (t := 2) hqm hrm (by omega) (by omega) (isGammaGapConfig_iff.mpr
      ⟨fun k ↦ by fin_cases k <;> decide, by decide, fun k ↦ by fin_cases k <;> decide,
        by decide, fun i _ j _ ↦ by fin_cases i <;> fin_cases j <;> decide⟩) ?_
    rw [show gammaPartialSum ![2, 3, 3] (2 : Fin 3).1 = 5 by rw [gammaPartialSum_apply]; decide,
      isMiddlePoint_iff, mem_intInterval_iff]; norm_num
  have hcomb_ups : example1CombVec ∈ upsilonSet 7 1 (11 / 5) := by
    rw [mem_upsilonSet_iff, hqm, hrm]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [example1CombVec_def],
      by rw [Fin.sum_univ_seven]; norm_num [example1CombVec_def], ?_, ?_⟩
    · classical rw [show (Finset.univ.filter fun i : Fin 7 ↦ example1CombVec i = 1) = {1, 4} by
        ext i; fin_cases i <;> simp [example1CombVec_def]]; decide
    · classical rw [show (Finset.univ.filter fun i : Fin 7 ↦ example1CombVec i = 1 / 5) = {5} by
        ext i; fin_cases i <;> simp [example1CombVec_def]]; decide
  have hcomb_val : objF 1 example1CombVec = 33 / 5 := by
    have hIci (k : Fin 7) (g : Fin 7 → ℝ) : ∑ l ∈ Finset.Ici k, g l =
        ∑ l : Fin 7, if k ≤ l then g l else 0 := by rw [← Finset.sum_filter]; congr 1; ext; simp
    have hIcc (k l : Fin 7) (g : Fin 7 → ℝ) : ∑ i ∈ Finset.Icc k l, g i =
        ∑ i : Fin 7, if k ≤ i ∧ i ≤ l then g i else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext; simp
    rw [objF_apply]; simp only [hIci, hIcc, Fin.sum_univ_seven, Fin.le_iff_val_le_val,
      example1CombVec_def]; norm_num
  have hmem323 (z : ℝ) (hz : 0 < z) :
      (![0, 0, z, 0, z, 0, 0] : Fin 7 → ℝ) ∈ gammaSet 7 z ((2 : ℕ) * z) (tauU 7 2) := by
    rw [htu2, show (![0, 0, z, 0, z, 0, 0] : Fin 7 → ℝ) = gammaVec z 0 ![3, 2, 3] 0 by
      ext i; rw [gammaVec_apply, h323]; fin_cases i <;> simp]
    exact mem_gammaSet_mul_zero_rem (t := 0) hz (by omega) (by omega) (isGammaGapConfig_iff.mpr
      ⟨by decide, by decide, by decide, by decide, fun i _ j _ ↦ by revert i j; decide⟩)
  have hmem2222 (z : ℝ) (hz : 0 < z) :
      (![0, z, 0, z, 0, z, 0] : Fin 7 → ℝ) ∈ gammaSet 7 z ((3 : ℕ) * z) (tauU 7 3) := by
    rw [htu3, show (![0, z, 0, z, 0, z, 0] : Fin 7 → ℝ) = gammaVec z 0 ![2, 2, 2, 2] 0 by
      ext i; rw [gammaVec_apply, h2222]; fin_cases i <;> simp]
    exact mem_gammaSet_mul_zero_rem (t := 0) hz (by omega) (by omega) (isGammaGapConfig_iff.mpr
      ⟨by decide, by decide, by decide, by decide, fun i _ j _ ↦ by revert i j; decide⟩)
  have hthm3 := continuous_min_pos_remainder (n := 7) (x := 1) (w := 11 / 5) zero_lt_one
    (by norm_num) (by rw [hrm]; norm_num) (Or.inr (by rw [hqm, tauL_eq_div, tauL_eq_div]))
    (by rw [hym, hqm]; exact hmem323 (4 / 5) (by norm_num))
    (by rw [hrm, hqm, show ((2 : ℕ) : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num]
        exact hmem2222 (1 / 5) (by norm_num))
  rw [show (![0, 0, 4 / 5, 0, 4 / 5, 0, 0] : Fin 7 → ℝ) + ![0, 1 / 5, 0, 1 / 5, 0, 1 / 5, 0] =
    example1ContVec by ext i; fin_cases i <;> norm_num [example1ContVec_def], hqm, htu2] at hthm3
  have hval : objF 1 example1ContVec = 32 / 5 := by
    rw [hthm3.2.2.1, continuousOptValue_apply]; norm_num
  exact ⟨hcomb_gamma, hcomb_ups, hcomb_val, hthm3.1, hthm3.2.1, hval,
    fun hmin ↦ by linarith [isMinOn_iff.mp hmin example1ContVec hthm3.1],
    by ext i; fin_cases i <;> norm_num [example1ContVec_def],
    by simpa only [mul_one, Nat.cast_ofNat] using hmem323 1 zero_lt_one,
    by simpa only [mul_one, Nat.cast_ofNat] using hmem2222 1 zero_lt_one⟩
/-- At `n = 7, x = 1, w = 11/5`, `remainderR = 1/5 ≠ 0` while `tauL 7 2 = 2 = tauL 7 3`. -/
theorem example2_only_pos_remainder_applies :
    quotientM 1 (11 / 5) = 2 ∧ remainderR 1 (11 / 5) = 1 / 5 ∧ remainderR 1 (11 / 5) ≠ 0 ∧
      tauL 7 2 = 2 ∧ tauL 7 3 = 2 ∧ IsLeast (objF 1 '' lambdaSet 7 (11 / 5)) (32 / 5) := by
  obtain ⟨_, _, _, hL, hmin, hval, _, _, _, _⟩ := example1_suboptimal_and_decomposition
  exact ⟨by rw [quotientM_apply]; norm_num, by rw [remainderR_apply]; norm_num,
    by rw [remainderR_apply]; norm_num, by rw [tauL_eq_div], by rw [tauL_eq_div],
    ⟨⟨example1ContVec, hL, hval⟩, fun _ ⟨v, hv, hfv⟩ ↦ hfv ▸ hval ▸ isMinOn_iff.mp hmin v hv⟩⟩
/-- At `n = 8, x = 1, w = 3`, `remainderR = 0` (`f* = 6`), while both gap equalities fail. -/
theorem example3_only_zero_remainder_applies :
    quotientM 1 3 = 3 ∧ remainderR 1 3 = 0 ∧ tauL 8 3 = 2 ∧ tauL 8 4 = 1 ∧ tauL 8 3 ≠ tauL 8 4 ∧
      tauU 8 3 = 3 ∧ tauU 8 4 = 2 ∧ tauU 8 3 ≠ tauU 8 4 ∧
      IsLeast (objF 1 '' lambdaSet 8 3) 6 := by
  have hrm : remainderR 1 3 = 0 := by rw [remainderR_apply]; norm_num
  have htu3 : tauU 8 3 = 3 := by rw [tauU_eq_div]
  obtain ⟨_, _, _, _, hleast⟩ := continuous_min_zero_remainder (n := 8) (x := 1) (w := 3)
    zero_lt_one (by norm_num) (by norm_num) hrm
  rw [show quotientM 1 3 = 3 by rw [quotientM_apply]; norm_num,
    show continuousOptValue 8 1 3 (tauU 8 3) = 6 by
      rw [htu3, continuousOptValue_apply]; norm_num] at hleast
  exact ⟨by rw [quotientM_apply]; norm_num, hrm, by rw [tauL_eq_div], by rw [tauL_eq_div],
    by rw [tauL_eq_div, tauL_eq_div]; decide, htu3, by rw [tauU_eq_div],
    by rw [htu3, tauU_eq_div]; decide, hleast⟩

end Papers.arxiv_2308_08189
