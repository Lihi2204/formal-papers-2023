

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, François Glineur, "Exact
   convergence rate of the last iterate in subgradient methods", arXiv:2307.11134v1,
   https://arxiv.org/abs/2307.11134v1. Original paper copyright (c) 2023 Moslem Zamani, François
   Glineur, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.FirstOrder.ReciprocalStepSeq

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize

/-!
# Constant Step-Size Projected Subgradient Last-Iterate Convergence

Constant normalized step-size schedules `h_k = h * R / B`, the piecewise dimensionless last-iterate
convergence rate profile `constStepLastRate`, the optimal constant step-size parameter
`optConstStep` with strict uniqueness for `1 ≤ N`, general Hilbert-space last-iterate suboptimality
bounds, best-iterate comparisons, sublevel-set guarantees, and explicit logarithmic rate bounds.

## Main declarations

- **Constant normalized step-size schedule**:
  `Papers.arxiv_2307_11134.constNormStep`, `Papers.arxiv_2307_11134.constNormStep_def`,
  `Papers.arxiv_2307_11134.constNormStep_apply`.
- **Piecewise dimensionless rate profile**:
  `Papers.arxiv_2307_11134.constStepLastRate`, `Papers.arxiv_2307_11134.constStepLastRate_def`,
  `Papers.arxiv_2307_11134.constStepLastRate_of_le`,
  `Papers.arxiv_2307_11134.constStepLastRate_of_ge`,
  `Papers.arxiv_2307_11134.constStepLastRate_pos`,
  `Papers.arxiv_2307_11134.continuousOn_constStepLastRate`,
  `Papers.arxiv_2307_11134.exists_ge_one_recipStepSeq_rate_eq_constStepLastRate`.
- **Optimal constant step-size parameter and strict minimization**:
  `Papers.arxiv_2307_11134.optConstStep`, `Papers.arxiv_2307_11134.optConstStep_def`,
  `Papers.arxiv_2307_11134.optConstStep_pos`, `Papers.arxiv_2307_11134.optConstStep_zero`,
  `Papers.arxiv_2307_11134.optConstStep_one`,
  `Papers.arxiv_2307_11134.inv_stdRecipStepSeq_sq_le_optConstStep`,
  `Papers.arxiv_2307_11134.inv_stdRecipStepSeq_sq_lt_optConstStep`,
  `Papers.arxiv_2307_11134.constStepLastRate_optConstStep`,
  `Papers.arxiv_2307_11134.constStepLastRate_optConstStep_one`,
  `Papers.arxiv_2307_11134.constStepLastRate_ge_of_pos`,
  `Papers.arxiv_2307_11134.constStepLastRate_eq_min_iff_eq_optConstStep`,
  `Papers.arxiv_2307_11134.exists_constStepLastRate_zero_eq_min_ne_optConstStep`,
  `Papers.arxiv_2307_11134.constStepLastRate_optConstStep_le_sqrt_log`.
- **Hilbert-space last-iterate convergence and logarithmic bounds**:
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormStep_of_alpha`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constStepLastRate`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormStep_of_le`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormStep_of_ge`,
  `Papers.arxiv_2307_11134.best_iterate_sub_le_constNormStep`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormStep_log`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_inv_sqrt_constNormStep_log`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constStepLastRate_of_le`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optConstStep`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optConstStep_log`,
  `Papers.arxiv_2307_11134.exists_constNormStep_traj_witness`.

## Source correspondence

Read against Sections 3.2 and 3.4 of
`subgradient-last-arxiv.tex`
(Moslem Zamani and François Glineur, *Exact convergence rate of the last iterate in subgradient
methods*, arXiv:2307.11134v1):
- Algorithm 2: `Papers.arxiv_2307_11134.constNormStep`.
- Lemma 3.3, Eq. (3.2): `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormStep_of_alpha`.
- Theorem 3.4: `Papers.arxiv_2307_11134.constStepLastRate`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constStepLastRate`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormStep_of_le`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormStep_of_ge`.
- Section 3.2 remarks (lines 396–407):
  `Papers.arxiv_2307_11134.best_iterate_sub_le_constNormStep`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constNormStep_log`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_inv_sqrt_constNormStep_log`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_constStepLastRate_of_le`.
- Theorem 3.5 and Section 3.4 logarithmic bound (line 490):
  `Papers.arxiv_2307_11134.optConstStep`, `Papers.arxiv_2307_11134.constStepLastRate_optConstStep`,
  `Papers.arxiv_2307_11134.constStepLastRate_ge_of_pos`,
  `Papers.arxiv_2307_11134.constStepLastRate_eq_min_iff_eq_optConstStep`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optConstStep`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optConstStep_log`.
-/

public section

open Set BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2307_11134

private lemma finset_Icc_one_succ_recip (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma le_recipStepSeq {α : ℝ} (hα : 0 < α) (k : ℕ) : α ≤ recipStepSeq α k := by
  induction k with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero => exact le_rfl
    | succ n =>
      rw [recipStepSeq_add_two]
      exact ih.trans (le_add_of_nonneg_right (inv_nonneg.mpr (recipStepSeq_pos hα (n + 1)).le))

private lemma one_le_recipStepSeq {α : ℝ} (hα : 1 ≤ α) (k : ℕ) : 1 ≤ recipStepSeq α k :=
  hα.trans (le_recipStepSeq (lt_of_lt_of_le zero_lt_one hα) k)

private lemma recipStepSeq_lt_succ {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    recipStepSeq α k < recipStepSeq α (k + 1) := by
  rw [recipStepSeq_succ hk]; exact lt_add_of_pos_right _ (inv_pos.mpr (recipStepSeq_pos hα k))

private lemma stdRecipStepSeq_pos (k : ℕ) : 0 < stdRecipStepSeq k :=
  recipStepSeq_pos zero_lt_one k

private lemma recipStepSeq_succ_eq_add_sum_inv (α : ℝ) (k : ℕ) :
    recipStepSeq α (k + 1) = α + ∑ i ∈ Finset.Icc 1 k, (recipStepSeq α i)⁻¹ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [recipStepSeq_add_two, finset_Icc_one_succ_recip m, Finset.sum_insert (by simp)]
    linarith [ih]

private lemma recipStepSeq_succ_sq_eq {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (recipStepSeq α (k + 1)) ^ 2 =
      α ^ 2 + 2 * (k : ℝ) + ∑ i ∈ Finset.Icc 1 k, ((recipStepSeq α i) ^ 2)⁻¹ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hs_pos : 0 < recipStepSeq α (m + 1) := recipStepSeq_pos hα (m + 1)
    rw [recipStepSeq_add_two, add_sq, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one, inv_pow,
      finset_Icc_one_succ_recip m, Finset.sum_insert (by simp)]
    push_cast; linarith [ih]

private lemma one_add_two_mul_le_stdRecipStepSeq_succ_sq (k : ℕ) :
    1 + 2 * (k : ℝ) ≤ (stdRecipStepSeq (k + 1)) ^ 2 := by
  rw [stdRecipStepSeq_def, recipStepSeq_succ_sq_eq zero_lt_one k]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 1 k) ↦
    inv_nonneg.mpr (sq_nonneg (recipStepSeq 1 i))]

private lemma continuousOn_recipStepSeq (k : ℕ) :
    ContinuousOn (fun α ↦ recipStepSeq α k) (Set.Ici 1) := by
  induction k with
  | zero => exact continuousOn_id
  | succ m ih =>
    cases m with
    | zero => exact continuousOn_id
    | succ n =>
      exact ih.add (ih.inv₀ fun α hα ↦
        (lt_of_lt_of_le zero_lt_one (one_le_recipStepSeq hα (n + 1))).ne')

private lemma tendsto_recipStepSeq_atTop {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun α ↦ recipStepSeq α k) Filter.atTop Filter.atTop := by
  induction k, hk using Nat.le_induction with
  | base => exact Filter.tendsto_id
  | succ m hm ih =>
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ ih
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    exact (recipStepSeq_lt_succ hα hm).le

private lemma exists_recipStepSeq_eq {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : stdRecipStepSeq k ≤ y) :
    ∃ α ≥ 1, recipStepSeq α k = y := by
  obtain ⟨b, hyb, hb1⟩ := (((tendsto_recipStepSeq_atTop hk).eventually_ge_atTop y).and
    (Filter.eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨α, hαIcc, hα_eq⟩ := intermediate_value_Icc hb1
    ((continuousOn_recipStepSeq k).mono Set.Icc_subset_Ici_self) ⟨hy, hyb⟩
  exact ⟨α, hαIcc.1, hα_eq⟩

private lemma stdRecipStepSeq_succ_sq_eq_two_mul_add_sum {m : ℕ} (hm : 1 ≤ m) :
    (stdRecipStepSeq (m + 1)) ^ 2 =
      2 * ((m : ℝ) + 1) + ∑ i ∈ Finset.Icc 2 m, ((stdRecipStepSeq i) ^ 2)⁻¹ := by
  rw [stdRecipStepSeq_def, recipStepSeq_succ_sq_eq zero_lt_one m]
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [recipStepSeq_one, one_pow, inv_one, stdRecipStepSeq_def]; ring

private lemma two_mul_le_stdRecipStepSeq_sq {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℝ) ≤ (stdRecipStepSeq k) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [stdRecipStepSeq_succ_sq_eq_two_mul_add_sum (by omega)]
  push_cast
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 2 m) ↦
    inv_nonneg.mpr (sq_nonneg (stdRecipStepSeq i))]

private lemma stdRecipStepSeq_sq_le_two_mul_add_half_log {k : ℕ} (hk : 2 ≤ k) :
    (stdRecipStepSeq k) ^ 2 ≤ 2 * (k : ℝ) + (1 / 2) * Real.log ((k : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  rw [stdRecipStepSeq_succ_sq_eq_two_mul_add_sum hm1]
  have hsum_le : ∑ i ∈ Finset.Icc 2 m, ((stdRecipStepSeq i) ^ 2)⁻¹ ≤
      (1 / 2) * ∑ i ∈ Finset.Icc 2 m, (1 : ℝ) / (i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_pos : (0 : ℝ) < 2 * (i : ℝ) := by
      have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
      positivity
    have hinv := inv_anti₀ hi_pos (two_mul_le_stdRecipStepSeq_sq hi2)
    rwa [show (2 * (i : ℝ))⁻¹ = (1 / 2) * ((1 : ℝ) / (i : ℝ)) by ring] at hinv
  have hbij : ∑ i ∈ Finset.Icc 2 m, (1 : ℝ) / (i : ℝ) =
      ∑ t ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((t : ℝ) + 1) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by
        obtain ⟨a, b⟩ := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := (Finset.mem_Icc.mp hi₁).1; have := (Finset.mem_Icc.mp hi₂).1; omega)
      (fun t ht ↦ by
        obtain ⟨a, b⟩ := Finset.mem_Icc.mp ht
        exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
    rw [show ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) by exact_mod_cast Nat.sub_add_cancel hi1]
  have hlog := sum_inv_succ_le_log (m - 1)
  rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast Nat.sub_add_cancel hm1] at hlog
  rw [hbij] at hsum_le
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring]
  push_cast; linarith

private lemma two_mul_succ_le_stdRecipStepSeq_succ_sq {N : ℕ} (hN : 1 ≤ N) :
    2 * ((N : ℝ) + 1) ≤ (stdRecipStepSeq (N + 1)) ^ 2 := by
  simpa [Nat.cast_add, Nat.cast_one] using two_mul_le_stdRecipStepSeq_sq (k := N + 1) (by omega)

private lemma stdRecipStepSeq_succ_sq_le_two_mul_succ_add_half_log {N : ℕ} (hN : 1 ≤ N) :
    (stdRecipStepSeq (N + 1)) ^ 2 ≤ 2 * ((N : ℝ) + 1) + (1 / 2) * Real.log (N : ℝ) := by
  have h := stdRecipStepSeq_sq_le_two_mul_add_half_log (k := N + 1) (by omega)
  rw [show ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) by push_cast; ring] at h
  simpa [Nat.cast_add, Nat.cast_one] using h

/-! ### 1. Constant normalized step-size schedule -/

/-- Constant normalized step-size schedule `k ↦ h * R / B` scaling a dimensionless step-size
parameter `h` by `R / B`. When `0 < B`, every step uses `h * R / B`; at `B = 0` real division
reduces the schedule to `0`. -/
@[expose] noncomputable def constNormStep (B R h : ℝ) : ℕ → ℝ := fun _ ↦ h * R / B

/-- Definitional unfolding of `constNormStep`. -/
theorem constNormStep_def (B R h : ℝ) : constNormStep B R h = fun _ ↦ h * R / B := rfl

@[simp, grind =]
theorem constNormStep_apply (B R h : ℝ) (k : ℕ) : constNormStep B R h k = h * R / B := rfl

/-! ### 2. Piecewise dimensionless last-iterate rate profile -/

/-- Dimensionless worst-case last-iterate rate profile for `N` projected subgradient steps with
normalized constant step-size parameter `h`: equal to `1 - N * h` for
`h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹`, and
`((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - N) * h + 1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h)`
for `((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h`. -/
@[expose] noncomputable def constStepLastRate (N : ℕ) (h : ℝ) : ℝ :=
  if h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ then 1 - (N : ℝ) * h
  else ((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - (N : ℝ)) * h +
    1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h)

/-- Definitional unfolding of `constStepLastRate`. -/
theorem constStepLastRate_def (N : ℕ) (h : ℝ) :
    constStepLastRate N h =
      if h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ then 1 - (N : ℝ) * h
      else ((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - (N : ℝ)) * h +
        1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h) := rfl

/-- Short-step formula `constStepLastRate N h = 1 - N * h` when
`h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹`. -/
theorem constStepLastRate_of_le {N : ℕ} {h : ℝ}
    (hh : h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹) :
    constStepLastRate N h = 1 - (N : ℝ) * h := by
  rw [constStepLastRate_def, ite_eq_left hh]

/-- Long-step formula for `constStepLastRate N h` when `((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ h`,
including continuous agreement at the transition point `h = ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹`. -/
theorem constStepLastRate_of_ge {N : ℕ} {h : ℝ}
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ h) :
    constStepLastRate N h =
      ((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - (N : ℝ)) * h +
        1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h) := by
  rcases lt_or_eq_of_le hh with hlt | rfl
  · rw [constStepLastRate_def, ite_eq_right (not_le_of_gt hlt)]
  · rw [constStepLastRate_def, ite_eq_left le_rfl]
    set S : ℝ := (stdRecipStepSeq (N + 1)) ^ 2
    have hS_pos : 0 < S := sq_pos_of_pos (stdRecipStepSeq_pos (N + 1))
    rw [mul_assoc 2 S S⁻¹, mul_inv_cancel₀ hS_pos.ne', mul_one, sub_mul,
      mul_assoc (1 / 2) S S⁻¹, mul_inv_cancel₀ hS_pos.ne']
    ring

/-- For every `N : ℕ` and `0 < h`, `constStepLastRate N h` is strictly positive. -/
theorem constStepLastRate_pos {N : ℕ} {h : ℝ} (hh : 0 < h) :
    0 < constStepLastRate N h := by
  have hs_sq_ge : 1 + 2 * (N : ℝ) ≤ (stdRecipStepSeq (N + 1)) ^ 2 :=
    one_add_two_mul_le_stdRecipStepSeq_succ_sq N
  have hs_pos : 0 < (stdRecipStepSeq (N + 1)) ^ 2 := sq_pos_of_pos (stdRecipStepSeq_pos (N + 1))
  rcases le_or_gt h ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ with hle | hgt
  · rw [constStepLastRate_of_le hle]
    have hNh : (N : ℝ) * h ≤ (N : ℝ) * ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)
    have hN_lt : (N : ℝ) * ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hs_pos]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    linarith
  · rw [constStepLastRate_of_ge hgt.le]
    have hcoef_pos : 0 < (1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - (N : ℝ) := by linarith
    have hterm2_pos : 0 < 1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h) := by positivity
    nlinarith

/-- Continuity of `constStepLastRate N` on `(0, ∞)`. -/
theorem continuousOn_constStepLastRate (N : ℕ) :
    ContinuousOn (constStepLastRate N) (Set.Ioi 0) := by
  set S : ℝ := (stdRecipStepSeq (N + 1)) ^ 2
  have hS_pos : 0 < S := sq_pos_of_pos (stdRecipStepSeq_pos (N + 1))
  have hcont : Continuous fun h ↦ constStepLastRate N h := by
    simp_rw [constStepLastRate_def]
    refine continuous_if_le continuous_id continuous_const (by fun_prop) ?_ fun h hh ↦ ?_
    · refine ContinuousOn.add (by fun_prop) (continuousOn_const.div (by fun_prop) fun h hh ↦ ?_)
      have hh_pos : 0 < h := (inv_pos.mpr hS_pos).trans_le hh
      positivity
    · rw [hh]
      change 1 - (N : ℝ) * S⁻¹ = ((1 / 2) * S - (N : ℝ)) * S⁻¹ + 1 / (2 * S * S⁻¹)
      rw [mul_assoc 2 S S⁻¹, mul_inv_cancel₀ hS_pos.ne', mul_one, sub_mul,
        mul_assoc (1 / 2) S S⁻¹, mul_inv_cancel₀ hS_pos.ne']
      ring
  exact hcont.continuousOn

/-! ### 3. Optimal constant step-size parameter and strict minimization -/

/-- Optimal dimensionless constant step-size parameter
`1 / (stdRecipStepSeq (N + 1) * √((stdRecipStepSeq (N + 1)) ^ 2 - 2 * N))` minimizing
`constStepLastRate N` over `(0, ∞)`. -/
@[expose] noncomputable def optConstStep (N : ℕ) : ℝ :=
  1 / (stdRecipStepSeq (N + 1) * Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)))

/-- Definitional unfolding of `optConstStep`. -/
theorem optConstStep_def (N : ℕ) :
    optConstStep N =
      1 / (stdRecipStepSeq (N + 1) * Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ))) :=
  rfl

private lemma stdRecipStepSeq_succ_sq_sub_two_mul_pos (N : ℕ) :
    0 < (stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ) := by
  linarith [one_add_two_mul_le_stdRecipStepSeq_succ_sq N]

/-- Strict positivity of `optConstStep N` for every horizon `N : ℕ`. -/
theorem optConstStep_pos (N : ℕ) : 0 < optConstStep N := by
  rw [optConstStep_def]
  have hs : 0 < stdRecipStepSeq (N + 1) := stdRecipStepSeq_pos (N + 1)
  have hd : 0 < Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (stdRecipStepSeq_succ_sq_sub_two_mul_pos N)
  positivity

@[simp, grind =]
theorem optConstStep_zero : optConstStep 0 = 1 := by
  rw [optConstStep_def, Nat.zero_add, stdRecipStepSeq_one]
  norm_num

/-- Explicit value `optConstStep 1 = 1 / (2 * √2)`. -/
theorem optConstStep_one : optConstStep 1 = 1 / (2 * Real.sqrt 2) := by
  rw [optConstStep_def, stdRecipStepSeq_two]
  norm_num

/-- The optimal constant step-size parameter lies in the long-step regime
`((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ optConstStep N` for all `N : ℕ`. -/
theorem inv_stdRecipStepSeq_sq_le_optConstStep (N : ℕ) :
    ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ optConstStep N := by
  rw [optConstStep_def, ← one_div]
  have hs_pos : 0 < stdRecipStepSeq (N + 1) := stdRecipStepSeq_pos (N + 1)
  have hd_pos : 0 < Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (stdRecipStepSeq_succ_sq_sub_two_mul_pos N)
  have hd_le : Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) ≤
      stdRecipStepSeq (N + 1) :=
    calc Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ))
        ≤ Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
      _ = stdRecipStepSeq (N + 1) := Real.sqrt_sq hs_pos.le
  refine one_div_le_one_div_of_le (mul_pos hs_pos hd_pos) ?_
  calc stdRecipStepSeq (N + 1) * Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ))
      ≤ stdRecipStepSeq (N + 1) * stdRecipStepSeq (N + 1) :=
        mul_le_mul_of_nonneg_left hd_le hs_pos.le
    _ = (stdRecipStepSeq (N + 1)) ^ 2 := (sq _).symm

/-- For `1 ≤ N`, `optConstStep N` lies strictly above the regime boundary
`((stdRecipStepSeq (N + 1)) ^ 2)⁻¹`. -/
theorem inv_stdRecipStepSeq_sq_lt_optConstStep {N : ℕ} (hN : 1 ≤ N) :
    ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < optConstStep N := by
  rw [optConstStep_def, ← one_div]
  have hs_pos : 0 < stdRecipStepSeq (N + 1) := stdRecipStepSeq_pos (N + 1)
  have hd_sub_pos : 0 < (stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ) :=
    stdRecipStepSeq_succ_sq_sub_two_mul_pos N
  have hd_pos : 0 < Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) :=
    Real.sqrt_pos.mpr hd_sub_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd_lt : Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) <
      stdRecipStepSeq (N + 1) :=
    calc Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ))
        < Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2) :=
          Real.sqrt_lt_sqrt hd_sub_pos.le (by linarith)
      _ = stdRecipStepSeq (N + 1) := Real.sqrt_sq hs_pos.le
  refine one_div_lt_one_div_of_lt (mul_pos hs_pos hd_pos) ?_
  calc stdRecipStepSeq (N + 1) * Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ))
      < stdRecipStepSeq (N + 1) * stdRecipStepSeq (N + 1) :=
        mul_lt_mul_of_pos_left hd_lt hs_pos
    _ = (stdRecipStepSeq (N + 1)) ^ 2 := (sq _).symm

private lemma sqrt_one_sub_two_mul_div_stdRecipStepSeq_sq (N : ℕ) :
    Real.sqrt (1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2) =
      Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) / stdRecipStepSeq (N + 1) := by
  have hs_pos : 0 < stdRecipStepSeq (N + 1) := stdRecipStepSeq_pos (N + 1)
  have hd_pos : 0 < (stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ) :=
    stdRecipStepSeq_succ_sq_sub_two_mul_pos N
  have hrew : 1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2 =
      ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) / (stdRecipStepSeq (N + 1)) ^ 2 := by
    field_simp [hs_pos.ne']
  rw [hrew, Real.sqrt_div hd_pos.le, Real.sqrt_sq hs_pos.le]

private lemma long_step_rate_sub_opt_eq_sq {N : ℕ} {h : ℝ} (hh : 0 < h) :
    (((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - (N : ℝ)) * h +
        1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h)) -
      Real.sqrt (1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2) =
      (stdRecipStepSeq (N + 1) *
          Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) * h - 1) ^ 2 /
        (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h) := by
  set s : ℝ := stdRecipStepSeq (N + 1)
  set d : ℝ := Real.sqrt (s ^ 2 - 2 * (N : ℝ))
  have hs_pos : 0 < s := stdRecipStepSeq_pos (N + 1)
  have hd_sq : d ^ 2 = s ^ 2 - 2 * (N : ℝ) :=
    Real.sq_sqrt (stdRecipStepSeq_succ_sq_sub_two_mul_pos N).le
  rw [sqrt_one_sub_two_mul_div_stdRecipStepSeq_sq N]
  change (((1 / 2) * s ^ 2 - (N : ℝ)) * h + 1 / (2 * s ^ 2 * h)) - d / s =
    (s * d * h - 1) ^ 2 / (2 * s ^ 2 * h)
  have hcoef : (1 / 2) * s ^ 2 - (N : ℝ) = d ^ 2 / 2 := by linarith [hd_sq]
  rw [hcoef]
  field_simp [hs_pos.ne', hh.ne']
  ring

/-- Value of `constStepLastRate N` at `optConstStep N`:
`√(1 - 2 * N / (stdRecipStepSeq (N + 1)) ^ 2)`. -/
theorem constStepLastRate_optConstStep (N : ℕ) :
    constStepLastRate N (optConstStep N) =
      Real.sqrt (1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2) := by
  rw [constStepLastRate_of_ge (inv_stdRecipStepSeq_sq_le_optConstStep N)]
  have hdiff := long_step_rate_sub_opt_eq_sq (N := N) (optConstStep_pos N)
  have hs_pos : 0 < stdRecipStepSeq (N + 1) := stdRecipStepSeq_pos (N + 1)
  have hd_pos : 0 < Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) :=
    Real.sqrt_pos.mpr (stdRecipStepSeq_succ_sq_sub_two_mul_pos N)
  have hprod : stdRecipStepSeq (N + 1) *
      Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) * optConstStep N = 1 := by
    rw [optConstStep_def]
    exact mul_one_div_cancel (mul_pos hs_pos hd_pos).ne'
  rw [hprod, sub_self, zero_pow two_ne_zero, zero_div] at hdiff
  linarith

/-- Explicit optimal rate at `N = 1`: `constStepLastRate 1 (optConstStep 1) = 1 / √2`. -/
theorem constStepLastRate_optConstStep_one :
    constStepLastRate 1 (optConstStep 1) = 1 / Real.sqrt 2 := by
  rw [constStepLastRate_optConstStep, stdRecipStepSeq_two, Nat.cast_one]
  have hrew : (1 : ℝ) - 2 * 1 / 2 ^ 2 = 1 / 2 := by norm_num
  rw [hrew, Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Global minimization of `constStepLastRate N` over `(0, ∞)`: for every `0 < h`,
`√(1 - 2 * N / (stdRecipStepSeq (N + 1)) ^ 2) ≤ constStepLastRate N h`. -/
theorem constStepLastRate_ge_of_pos {N : ℕ} {h : ℝ} (hh : 0 < h) :
    Real.sqrt (1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2) ≤ constStepLastRate N h := by
  set h₀ : ℝ := ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹
  have hh₀_pos : 0 < h₀ := inv_pos.mpr (sq_pos_of_pos (stdRecipStepSeq_pos (N + 1)))
  rcases le_or_gt h₀ h with hge | hlt
  · rw [constStepLastRate_of_ge hge]
    have hdiff := long_step_rate_sub_opt_eq_sq (N := N) hh
    have hsq_nn : 0 ≤ (stdRecipStepSeq (N + 1) *
        Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) * h - 1) ^ 2 /
          (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hh.le)
    linarith
  · have h_at_h₀ : Real.sqrt (1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2) ≤
        1 - (N : ℝ) * h₀ := by
      rw [← constStepLastRate_of_le (le_rfl : h₀ ≤ h₀),
        constStepLastRate_of_ge (le_rfl : h₀ ≤ h₀)]
      have hdiff := long_step_rate_sub_opt_eq_sq (N := N) hh₀_pos
      have hsq_nn : 0 ≤ (stdRecipStepSeq (N + 1) *
          Real.sqrt ((stdRecipStepSeq (N + 1)) ^ 2 - 2 * (N : ℝ)) * h₀ - 1) ^ 2 /
            (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h₀) :=
        div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hh₀_pos.le)
      linarith
    rw [constStepLastRate_of_le hlt.le]
    have hmono : (N : ℝ) * h ≤ (N : ℝ) * h₀ :=
      mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg N)
    linarith

/-- Strict uniqueness of the optimal constant step-size parameter for `1 ≤ N`: among `0 < h`,
`constStepLastRate N h` attains its minimum `√(1 - 2 * N / (stdRecipStepSeq (N + 1)) ^ 2)` if and
only if `h = optConstStep N`. -/
theorem constStepLastRate_eq_min_iff_eq_optConstStep {N : ℕ} {h : ℝ} (hN : 1 ≤ N) (hh : 0 < h) :
    constStepLastRate N h ≤
      Real.sqrt (1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2) ↔ h = optConstStep N := by
  refine ⟨fun hle ↦ ?_, fun heq ↦ by rw [heq, constStepLastRate_optConstStep]⟩
  set s : ℝ := stdRecipStepSeq (N + 1)
  set d : ℝ := Real.sqrt (s ^ 2 - 2 * (N : ℝ))
  have hs_pos : 0 < s := stdRecipStepSeq_pos (N + 1)
  set h₀ : ℝ := (s ^ 2)⁻¹
  have hh₀_pos : 0 < h₀ := inv_pos.mpr (sq_pos_of_pos hs_pos)
  rcases le_or_gt h₀ h with hge | hlt
  · rw [constStepLastRate_of_ge hge] at hle
    have hdiff := long_step_rate_sub_opt_eq_sq (N := N) hh
    have hdenom_pos : 0 < 2 * s ^ 2 * h := by positivity
    have hdiv_le : (s * d * h - 1) ^ 2 / (2 * s ^ 2 * h) ≤ 0 := by linarith
    have hsq_le : (s * d * h - 1) ^ 2 ≤ 0 := by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv_le hdenom_pos.le
      rwa [div_mul_cancel₀ _ hdenom_pos.ne'] at hmul
    have hmul_eq : s * d * h = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hsq_le (sq_nonneg _)))
    rw [optConstStep_def]
    exact eq_one_div_of_mul_eq_one_right hmul_eq
  · exfalso
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hstrict : (N : ℝ) * h < (N : ℝ) * h₀ := mul_lt_mul_of_pos_left hlt hN_pos
    have h_at_h₀ := constStepLastRate_ge_of_pos (N := N) hh₀_pos
    rw [constStepLastRate_of_le (le_rfl : h₀ ≤ h₀)] at h_at_h₀
    rw [constStepLastRate_of_le hlt.le] at hle
    linarith

/-- Sharpness of `1 ≤ N` in `constStepLastRate_eq_min_iff_eq_optConstStep`: at `N = 0`,
`h = 1 / 2 > 0` attains the minimal rate `1` while `1 / 2 ≠ 1 = optConstStep 0`. -/
theorem exists_constStepLastRate_zero_eq_min_ne_optConstStep :
    ∃ h > 0,
      constStepLastRate 0 h ≤ Real.sqrt (1 - 2 * (0 : ℝ) / (stdRecipStepSeq 1) ^ 2) ∧
        h ≠ optConstStep 0 := by
  refine ⟨1 / 2, by norm_num, ?_, ?_⟩
  · have hle : (1 / 2 : ℝ) ≤ ((stdRecipStepSeq 1) ^ 2)⁻¹ := by
      rw [stdRecipStepSeq_one]; norm_num
    rw [constStepLastRate_of_le hle, stdRecipStepSeq_one]
    norm_num
  · rw [optConstStep_zero]; norm_num

/-! ### 4. Hilbert-space last-iterate convergence and logarithmic bounds -/

section HilbertConvergence

private lemma finset_Icc_succ_right {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private noncomputable def constStepRefWeight (N : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  if k ≤ N then (recipStepSeq α (N + 1 - k))⁻¹ else α

private lemma constStepRefWeight_properties {N : ℕ} (B R h : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    let v := constStepRefWeight N α
    let η := h * R / B
    0 < v 0 ∧
      (∀ k ≤ N, v k ≤ v (k + 1)) ∧
      (∀ k ∈ Finset.Icc 1 N, subgradRefCoeff N (constNormStep B R h) v k = 0) ∧
      subgradRefCoeff N (constNormStep B R h) v (N + 1) = η ∧
      ∑ k ∈ Finset.Icc 1 (N + 1), (v k) ^ 2 = (recipStepSeq α (N + 1)) ^ 2 - 2 * (N : ℝ) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  dsimp only
  set v := constStepRefWeight N α
  have hv0 : 0 < v 0 := by
    simp only [v, constStepRefWeight, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact inv_pos.mpr (recipStepSeq_pos hα_pos (N + 1))
  have hv_mono : ∀ k ≤ N, v k ≤ v (k + 1) := fun k hk ↦ by
    rcases lt_or_eq_of_le hk with hlt | hk_eq
    · have hk1 : k + 1 ≤ N := hlt
      simp only [v, constStepRefWeight, hk, hk1, ↓reduceIte]
      have hm1 : 1 ≤ N - k := by omega
      have hsub_eq : N + 1 - k = (N - k) + 1 := by omega
      have hsub_eq2 : N + 1 - (k + 1) = N - k := by omega
      rw [hsub_eq, hsub_eq2]
      exact inv_anti₀ (recipStepSeq_pos hα_pos (N - k))
        (recipStepSeq_lt_succ hα_pos hm1).le
    · rw [hk_eq]
      have hvN : v N = α⁻¹ := by simp [v, constStepRefWeight, recipStepSeq_one]
      have hv_last : v (N + 1) = α := by
        simp [v, constStepRefWeight, show ¬(N + 1 ≤ N) by omega]
      rw [hvN, hv_last]
      exact (inv_le_one_of_one_le₀ hα).trans hα
  have hsum_tail : ∀ k ∈ Finset.Icc 1 N,
      ∑ i ∈ Finset.Icc k (N + 1), v i = recipStepSeq α (N + 2 - k) := fun k hk ↦ by
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    rw [finset_Icc_succ_right (by omega), Finset.sum_insert (by simp)]
    have hv_last : v (N + 1) = α := by
      simp [v, constStepRefWeight, show ¬(N + 1 ≤ N) by omega]
    have hbij : ∑ i ∈ Finset.Icc k N, v i =
        ∑ j ∈ Finset.Icc 1 (N + 1 - k), (recipStepSeq α j)⁻¹ := by
      refine Finset.sum_bij (fun i _ ↦ N + 1 - i)
        (fun i hi ↦ by
          obtain ⟨a, b⟩ := Finset.mem_Icc.mp hi
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have := (Finset.mem_Icc.mp hi₁).2; have := (Finset.mem_Icc.mp hi₂).2; omega)
        (fun j hj ↦ by
          obtain ⟨a, b⟩ := Finset.mem_Icc.mp hj
          exact ⟨N + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ ?_)
      have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
      simp [v, constStepRefWeight, hiN]
    rw [hv_last, hbij, ← recipStepSeq_succ_eq_add_sum_inv α (N + 1 - k)]
    congr 1; omega
  have hcoeff_zero : ∀ k ∈ Finset.Icc 1 N,
      subgradRefCoeff N (constNormStep B R h) v k = 0 := fun k hk ↦ by
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    rw [subgradRefCoeff_def]
    simp_rw [constNormStep_apply, ← Finset.mul_sum]
    rw [hsum_tail k hk]
    set m : ℕ := N + 1 - k
    have hm1 : 1 ≤ m := by omega
    have hvk : v k = (recipStepSeq α m)⁻¹ := by simp [v, constStepRefWeight, hkN, m]
    have hvk_pred : v (k - 1) = (recipStepSeq α (m + 1))⁻¹ := by
      have hk_pred : k - 1 ≤ N := by omega
      have hidx : N + 1 - (k - 1) = m + 1 := by omega
      simp [v, constStepRefWeight, hk_pred, hidx]
    have hm_idx : N + 2 - k = m + 1 := by omega
    rw [hvk, hvk_pred, hm_idx]
    have hsm_pos : 0 < recipStepSeq α m := recipStepSeq_pos hα_pos m
    have hsm1_pos : 0 < recipStepSeq α (m + 1) := recipStepSeq_pos hα_pos (m + 1)
    have hrec := recipStepSeq_succ (α := α) hm1
    have hvanish : ((recipStepSeq α m)⁻¹) ^ 2 -
        ((recipStepSeq α m)⁻¹ - (recipStepSeq α (m + 1))⁻¹) * recipStepSeq α (m + 1) = 0 := by
      field_simp [hsm_pos.ne', hsm1_pos.ne']
      rw [hrec]
      field_simp [hsm_pos.ne']
      ring
    calc h * R / B * ((recipStepSeq α m)⁻¹) ^ 2 -
          ((recipStepSeq α m)⁻¹ - (recipStepSeq α (m + 1))⁻¹) *
            (h * R / B * recipStepSeq α (m + 1))
        = (h * R / B) * (((recipStepSeq α m)⁻¹) ^ 2 -
            ((recipStepSeq α m)⁻¹ - (recipStepSeq α (m + 1))⁻¹) * recipStepSeq α (m + 1)) := by
          ring
      _ = 0 := by rw [hvanish, mul_zero]
  have hcoeff_last : subgradRefCoeff N (constNormStep B R h) v (N + 1) = h * R / B := by
    rw [subgradRefCoeff_last, constNormStep_apply]
    have hv_last : v (N + 1) = α := by
      simp [v, constStepRefWeight, show ¬(N + 1 ≤ N) by omega]
    have hvN : v N = α⁻¹ := by
      simp [v, constStepRefWeight, recipStepSeq_one]
    rw [hv_last, hvN, mul_assoc, mul_inv_cancel₀ hα_pos.ne', mul_one]
  have hsum_sq : ∑ k ∈ Finset.Icc 1 (N + 1), (v k) ^ 2 =
      (recipStepSeq α (N + 1)) ^ 2 - 2 * (N : ℝ) := by
    rw [finset_Icc_succ_right (by omega), Finset.sum_insert (by simp)]
    have hv_last : v (N + 1) = α := by
      simp [v, constStepRefWeight, show ¬(N + 1 ≤ N) by omega]
    have hbij_sq : ∑ k ∈ Finset.Icc 1 N, (v k) ^ 2 =
        ∑ j ∈ Finset.Icc 1 N, ((recipStepSeq α j) ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun k _ ↦ N + 1 - k)
        (fun k hk ↦ by
          obtain ⟨a, b⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have := (Finset.mem_Icc.mp hk₁).2; have := (Finset.mem_Icc.mp hk₂).2; omega)
        (fun j hj ↦ by
          obtain ⟨a, b⟩ := Finset.mem_Icc.mp hj
          exact ⟨N + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k hk ↦ ?_)
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      simp [v, constStepRefWeight, hkN, inv_pow]
    rw [hv_last, hbij_sq, recipStepSeq_succ_sq_eq hα_pos N]
    ring
  exact ⟨hv0, hv_mono, hcoeff_zero, hcoeff_last, hsum_sq⟩

/-- For every `N : ℕ` and `0 < h`, there exists `α ≥ 1` such that the `α`-parameterized
moving-reference rate expression evaluates to `constStepLastRate N h`. -/
theorem exists_ge_one_recipStepSeq_rate_eq_constStepLastRate {N : ℕ} {h : ℝ} (hh : 0 < h) :
    ∃ α ≥ 1,
      (1 / 2) * (recipStepSeq α (N + 1) * Real.sqrt h -
        1 / (recipStepSeq α (N + 1) * Real.sqrt h)) ^ 2 + 1 - (N : ℝ) * h =
        constStepLastRate N h := by
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsh_sq : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hh.le
  rcases le_or_gt h ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ with hle | hgt
  · have hs_pos : 0 < stdRecipStepSeq (N + 1) := stdRecipStepSeq_pos (N + 1)
    have hsq_le : (stdRecipStepSeq (N + 1)) ^ 2 ≤ ((Real.sqrt h)⁻¹) ^ 2 := by
      rw [inv_pow, hsh_sq]; exact (le_inv_comm₀ (sq_pos_of_pos hs_pos) hh).mpr hle
    have hy_ge : stdRecipStepSeq (N + 1) ≤ (Real.sqrt h)⁻¹ := by
      rw [← Real.sqrt_sq hs_pos.le, ← Real.sqrt_sq (inv_nonneg.mpr hsh_pos.le)]
      exact Real.sqrt_le_sqrt hsq_le
    obtain ⟨α, hα, hα_eq⟩ := exists_recipStepSeq_eq (Nat.succ_pos N) hy_ge
    refine ⟨α, hα, ?_⟩
    rw [hα_eq, inv_mul_cancel₀ hsh_pos.ne', div_one, sub_self, zero_pow two_ne_zero, mul_zero,
      zero_add, constStepLastRate_of_le hle]
  · refine ⟨1, le_rfl, ?_⟩
    rw [← stdRecipStepSeq_def (N + 1), constStepLastRate_of_ge hgt.le]
    set S : ℝ := stdRecipStepSeq (N + 1)
    have hS_pos : 0 < S := stdRecipStepSeq_pos (N + 1)
    field_simp [hS_pos.ne', hh.ne', hsh_pos.ne']
    rw [hsh_sq]; ring

/-- Logarithmic upper bound on the optimal dimensionless constant-step rate for `1 ≤ N`:
`√(1 - 2 * N / s_{N+1}^2) ≤ √(1 + (1 / 4) * log N) / √(N + 1)`. -/
theorem constStepLastRate_optConstStep_le_sqrt_log {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2) ≤
      Real.sqrt (1 + (1 / 4) * Real.log (N : ℝ)) / Real.sqrt ((N : ℝ) + 1) := by
  set S : ℝ := (stdRecipStepSeq (N + 1)) ^ 2
  set M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hS_lo : 2 * M ≤ S := two_mul_succ_le_stdRecipStepSeq_succ_sq hN
  have hS_hi : S ≤ 2 * M + (1 / 2) * Real.log (N : ℝ) :=
    stdRecipStepSeq_succ_sq_le_two_mul_succ_add_half_log hN
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_lo
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hnum_nn : 0 ≤ 2 + (1 / 2) * Real.log (N : ℝ) := by positivity
  have hfrac_le : 1 - 2 * (N : ℝ) / S ≤ (1 + (1 / 4) * Real.log (N : ℝ)) / M := by
    have hrew : 1 - 2 * (N : ℝ) / S = (S - 2 * (N : ℝ)) / S := by field_simp [hS_pos.ne']
    have hstep1 : (S - 2 * (N : ℝ)) / S ≤ (2 + (1 / 2) * Real.log (N : ℝ)) / S :=
      div_le_div_of_nonneg_right (by dsimp [M] at hS_hi; linarith) hS_pos.le
    have hstep2 : (2 + (1 / 2) * Real.log (N : ℝ)) / S ≤
        (2 + (1 / 2) * Real.log (N : ℝ)) / (2 * M) :=
      div_le_div_of_nonneg_left hnum_nn (by positivity) hS_lo
    have hstep3 : (2 + (1 / 2) * Real.log (N : ℝ)) / (2 * M) =
        (1 + (1 / 4) * Real.log (N : ℝ)) / M := by field_simp [hM_pos.ne']; ring
    linarith
  rw [← Real.sqrt_div (by positivity)]
  exact Real.sqrt_le_sqrt hfrac_le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Parameterized last-iterate suboptimality bound along a constant normalized step-size projected
subgradient trajectory on a closed convex set `X` for any `1 ≤ α` and `0 < h`. -/
theorem last_iterate_sub_le_constNormStep_of_alpha {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R h α : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R h) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (hα : 1 ≤ α) (hh : 0 < h) :
    f (x (N + 1)) - f xHat ≤
      B * R * ((1 / 2) * (recipStepSeq α (N + 1) * Real.sqrt h -
        1 / (recipStepSeq α (N + 1) * Real.sqrt h)) ^ 2 + 1 - (N : ℝ) * h) := by
  have hB_nn : 0 ≤ B := hb.nonneg htraj.nonempty hsub
  have hR_nn : 0 ≤ R := (norm_nonneg (x 1 - xHat)).trans hR
  have hx_last : x (N + 1) ∈ X := htraj.mem_of_le hclosed hconv (by simp)
  rcases eq_or_lt_of_le hB_nn with rfl | hB_pos
  · simp only [zero_mul]
    linarith [hb.eq_of_zero hsub hx_last hxHat]
  · rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
    · simp only [mul_zero, zero_mul]
      have hx1_eq : x 1 = xHat := sub_eq_zero.mp (norm_le_zero_iff.mp hR)
      have hx_eq : x (N + 1) = x 1 :=
        htraj.eq_init_of_forall_step_eq_zero (fun k _ ↦ by simp) (by simp)
      rw [hx_eq, hx1_eq, sub_self]
    · obtain ⟨g', htraj', hg'_last, hg'_norm⟩ := htraj.exists_extended_subgrad hclosed hconv hsub hb
      set v := constStepRefWeight N α
      obtain ⟨hv0, hv_mono, hcoeff_zero, hcoeff_last, hsum_sq⟩ :=
        constStepRefWeight_properties (N := N) B R h hα
      have hh_nn : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ constNormStep B R h k := fun k _ ↦ by
        rw [constNormStep_apply]; positivity
      have hgap := weighted_subgrad_ref_gap_ineq (v := v) hclosed (hsub.convexOn hconv) hxHat
        htraj' hg'_last hh_nn hv0 hv_mono
      have hlhs : ∑ k ∈ Finset.Icc 1 (N + 1),
          subgradRefCoeff N (constNormStep B R h) v k * (f (x k) - f xHat) =
          (h * R / B) * (f (x (N + 1)) - f xHat) := by
        rw [finset_Icc_succ_right (by omega), Finset.sum_insert (by simp), hcoeff_last,
          Finset.sum_eq_zero fun k hk ↦ by rw [hcoeff_zero k hk, zero_mul], add_zero]
      have hR_sq : ‖x 1 - xHat‖ ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x 1 - xHat)]) hR
      have hg_sq : ∑ k ∈ Finset.Icc 1 (N + 1),
          (constNormStep B R h k) ^ 2 * (v k) ^ 2 * ‖g' k‖ ^ 2 ≤
          (h * R) ^ 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (v k) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [constNormStep_apply]
        have hgk : ‖g' k‖ ^ 2 ≤ B ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (g' k), hg'_norm k hk]) (hg'_norm k hk)
        have hstep_sq : (h * R / B) ^ 2 * (v k) ^ 2 * B ^ 2 = (h * R) ^ 2 * (v k) ^ 2 := by
          field_simp [hB_pos.ne']
        nlinarith [sq_nonneg (h * R / B * v k)]
      set S : ℝ := recipStepSeq α (N + 1)
      have hS_pos : 0 < S := recipStepSeq_pos (lt_of_lt_of_le zero_lt_one hα) (N + 1)
      have hv0_eq : v 0 = S⁻¹ := by simp [v, constStepRefWeight, S]
      rw [hlhs, hv0_eq] at hgap
      rw [hsum_sq] at hg_sq
      have hcomb : (h * R / B) * (f (x (N + 1)) - f xHat) ≤
          (S⁻¹) ^ 2 / 2 * R ^ 2 + (1 / 2) * ((h * R) ^ 2 * (S ^ 2 - 2 * (N : ℝ))) := by
        nlinarith [sq_nonneg S⁻¹]
      have hη_pos : 0 < h * R / B := by positivity
      have hdiv : f (x (N + 1)) - f xHat ≤
          ((S⁻¹) ^ 2 / 2 * R ^ 2 + (1 / 2) * ((h * R) ^ 2 * (S ^ 2 - 2 * (N : ℝ)))) /
            (h * R / B) :=
        (le_div_iff₀ hη_pos).mpr (by linarith [hcomb])
      have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
      have halg : ((S⁻¹) ^ 2 / 2 * R ^ 2 + (1 / 2) * ((h * R) ^ 2 * (S ^ 2 - 2 * (N : ℝ)))) /
            (h * R / B) =
          B * R * ((1 / 2) * (S * Real.sqrt h - 1 / (S * Real.sqrt h)) ^ 2 + 1 - (N : ℝ) * h) := by
        field_simp [hB_pos.ne', hR_pos.ne', hh.ne', hS_pos.ne', hsh_pos.ne']
        rw [Real.sq_sqrt hh.le]; ring
      linarith [hdiv, halg]

/-- Exact worst-case last-iterate suboptimality bound `B * R * constStepLastRate N h` along any
constant normalized step-size projected subgradient trajectory on a closed convex set `X`. -/
theorem last_iterate_sub_le_constStepLastRate {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R h : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R h) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (hh : 0 < h) :
    f (x (N + 1)) - f xHat ≤ B * R * constStepLastRate N h := by
  obtain ⟨α, hα, hrate⟩ := exists_ge_one_recipStepSeq_rate_eq_constStepLastRate (N := N) hh
  rw [← hrate]
  exact last_iterate_sub_le_constNormStep_of_alpha hclosed hconv hsub hb hxHat htraj hR hα hh

/-- Short-step last-iterate convergence bound `B * R * (1 - N * h)` when
`0 < h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹`. -/
theorem last_iterate_sub_le_constNormStep_of_le {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R h : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R h) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (hh : 0 < h) (hh_le : h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹) :
    f (x (N + 1)) - f xHat ≤ B * R * (1 - (N : ℝ) * h) := by
  rw [← constStepLastRate_of_le hh_le]
  exact last_iterate_sub_le_constStepLastRate hclosed hconv hsub hb hxHat htraj hR hh

/-- Long-step last-iterate convergence bound when `((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ h`. -/
theorem last_iterate_sub_le_constNormStep_of_ge {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R h : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R h) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (hh_ge : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ h) :
    f (x (N + 1)) - f xHat ≤
      B * R * (((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - (N : ℝ)) * h +
        1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h)) := by
  have hh : 0 < h :=
    (inv_pos.mpr (sq_pos_of_pos (stdRecipStepSeq_pos (N + 1)))).trans_le hh_ge
  rw [← constStepLastRate_of_ge hh_ge]
  exact last_iterate_sub_le_constStepLastRate hclosed hconv hsub hb hxHat htraj hR hh

/-- Best-iterate suboptimality bound `B * R * (1 / (2 * (N + 1) * h) + h / 2)` for constant
normalized step sizes `constNormStep B R h` (`0 < h`). -/
theorem best_iterate_sub_le_constNormStep {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R h : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R h) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (hh : 0 < h) :
    (Finset.Icc 1 (N + 1)).inf' (by simp) (fun k ↦ f (x k)) - f xHat ≤
      B * R * (1 / (2 * ((N : ℝ) + 1) * h) + h / 2) := by
  have hB_nn : 0 ≤ B := hb.nonneg htraj.nonempty hsub
  have hR_nn : 0 ≤ R := (norm_nonneg (x 1 - xHat)).trans hR
  have hinf := Finset.inf'_le (fun k ↦ f (x k)) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 N⟩)
  rcases eq_or_lt_of_le hB_nn with rfl | hB_pos
  · simp only [zero_mul]
    linarith [hb.eq_of_zero hsub htraj.1 hxHat]
  · rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
    · simp only [mul_zero, zero_mul]
      have hx1_eq : x 1 = xHat := sub_eq_zero.mp (norm_le_zero_iff.mp hR)
      rw [hx1_eq] at hinf
      linarith
    · set M : ℝ := (N : ℝ) + 1
      set η : ℝ := h * R / B
      have hM_pos : 0 < M := by positivity
      have hη_pos : 0 < η := by positivity
      have hcard : ((Finset.Icc 1 (N + 1)).card : ℝ) = M := by
        rw [Nat.card_Icc]; push_cast; ring
      have hsum_h : ∑ k ∈ Finset.Icc 1 (N + 1), constNormStep B R h k = M * η := by
        simp_rw [constNormStep_apply, Finset.sum_const, nsmul_eq_mul, hcard]; rfl
      have hsum_sq : ∑ k ∈ Finset.Icc 1 (N + 1), (constNormStep B R h k) ^ 2 = M * η ^ 2 := by
        simp_rw [constNormStep_apply, Finset.sum_const, nsmul_eq_mul, hcard]; rfl
      have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (N + 1), constNormStep B R h k := by
        rw [hsum_h]; positivity
      have hbest := best_iterate_sub_le_of_isProjSubgradTraj hclosed hconv hsub hb hxHat htraj
        (fun k _ ↦ by rw [constNormStep_apply]; positivity) hsum_pos hR
      rw [hsum_h, hsum_sq] at hbest
      have halg : (R ^ 2 + B ^ 2 * (M * η ^ 2)) / (2 * (M * η)) =
          B * R * (1 / (2 * M * h) + h / 2) := by
        dsimp [η]; field_simp [hB_pos.ne', hR_pos.ne', hM_pos.ne', hh.ne']
      linarith

/-- Logarithmic long-step last-iterate upper bound for `1 ≤ N` and
`((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ h`:
`f (x (N + 1)) - f xHat ≤ B * R * ((1 + (1 / 4) * Real.log N) * h + 1 / (4 * (N + 1) * h))`. -/
theorem last_iterate_sub_le_constNormStep_log {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R h : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R h) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (hN : 1 ≤ N) (hh_ge : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ h) :
    f (x (N + 1)) - f xHat ≤
      B * R * ((1 + (1 / 4) * Real.log (N : ℝ)) * h + 1 / (4 * ((N : ℝ) + 1) * h)) := by
  have hbase := last_iterate_sub_le_constNormStep_of_ge hclosed hconv hsub hb hxHat htraj hR hh_ge
  have hh_pos : 0 < h :=
    (inv_pos.mpr (sq_pos_of_pos (stdRecipStepSeq_pos (N + 1)))).trans_le hh_ge
  have hs_lo := two_mul_succ_le_stdRecipStepSeq_succ_sq hN
  have hs_hi := stdRecipStepSeq_succ_sq_le_two_mul_succ_add_half_log hN
  have hterm1 : ((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - (N : ℝ)) * h ≤
      (1 + (1 / 4) * Real.log (N : ℝ)) * h :=
    mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
  have hdenom_pos : 0 < 4 * ((N : ℝ) + 1) * h := by positivity
  have hterm2 : 1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h) ≤ 1 / (4 * ((N : ℝ) + 1) * h) :=
    one_div_le_one_div_of_le hdenom_pos (by nlinarith)
  have hBR_nn : 0 ≤ B * R :=
    mul_nonneg (hb.nonneg htraj.nonempty hsub) ((norm_nonneg (x 1 - xHat)).trans hR)
  exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hBR_nn)

/-- Last-iterate bound `(B * R / √(N + 1)) * (5 / 4 + (1 / 4) * Real.log N)` for `1 ≤ N` at the
best-iterate-optimal constant step size `h = 1 / √(N + 1)`. -/
theorem last_iterate_sub_le_inv_sqrt_constNormStep_log {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R (1 / Real.sqrt ((N : ℝ) + 1))) x g)
    (hR : ‖x 1 - xHat‖ ≤ R) (hN : 1 ≤ N) :
    f (x (N + 1)) - f xHat ≤
      (B * R / Real.sqrt ((N : ℝ) + 1)) * (5 / 4 + (1 / 4) * Real.log (N : ℝ)) := by
  set M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsM_sq : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM_pos.le
  have hs_lo : 2 * M ≤ (stdRecipStepSeq (N + 1)) ^ 2 :=
    two_mul_succ_le_stdRecipStepSeq_succ_sq hN
  have hsM_le : Real.sqrt M ≤ (stdRecipStepSeq (N + 1)) ^ 2 := by
    have hM_one : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hle_2M : Real.sqrt M ≤ 2 * M := by nlinarith [sq_nonneg (Real.sqrt M - 1), hsM_sq, hM_one]
    exact hle_2M.trans hs_lo
  have hh_ge : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ ≤ 1 / Real.sqrt M := by
    rw [← one_div]; exact one_div_le_one_div_of_le hsM_pos hsM_le
  have hlog_bound :=
    last_iterate_sub_le_constNormStep_log hclosed hconv hsub hb hxHat htraj hR hN hh_ge
  have hrecip : 1 / (4 * M * (1 / Real.sqrt M)) = (1 / 4) * (1 / Real.sqrt M) := by
    nth_rw 1 [← hsM_sq]; field_simp [hsM_pos.ne']
  have halg : B * R * ((1 + (1 / 4) * Real.log (N : ℝ)) * (1 / Real.sqrt M) +
        1 / (4 * M * (1 / Real.sqrt M))) =
      (B * R / Real.sqrt M) * (5 / 4 + (1 / 4) * Real.log (N : ℝ)) := by
    rw [hrecip]; ring
  linarith [hlog_bound, halg]

/-- Sublevel-set convergence bound: if `xHat ∈ X` satisfies `f xHat ≤ level` and
`‖x 1 - xHat‖ ≤ R`, then `f (x (N + 1)) - level ≤ B * R * constStepLastRate N h`. -/
theorem last_iterate_sub_le_constStepLastRate_of_le {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R h level : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X) (hlevel : f xHat ≤ level)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R h) x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (hh : 0 < h) :
    f (x (N + 1)) - level ≤ B * R * constStepLastRate N h := by
  linarith [last_iterate_sub_le_constStepLastRate hclosed hconv hsub hb hxHat htraj hR hh, hlevel]

/-- Last-iterate convergence rate `B * R * √(1 - 2 * N / (stdRecipStepSeq (N + 1)) ^ 2)` at the
optimal constant step-size parameter `optConstStep N`. -/
theorem last_iterate_sub_le_optConstStep {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R (optConstStep N)) x g)
    (hR : ‖x 1 - xHat‖ ≤ R) :
    f (x (N + 1)) - f xHat ≤
      B * R * Real.sqrt (1 - 2 * (N : ℝ) / (stdRecipStepSeq (N + 1)) ^ 2) := by
  rw [← constStepLastRate_optConstStep N]
  exact last_iterate_sub_le_constStepLastRate hclosed hconv hsub hb hxHat htraj hR
    (optConstStep_pos N)

/-- Logarithmic optimal constant step-size bound
`f (x (N + 1)) - f xHat ≤ (B * R / √(N + 1)) * √(1 + (1 / 4) * Real.log N)` for `1 ≤ N`. -/
theorem last_iterate_sub_le_optConstStep_log {X : Set H} {f : H → ℝ} {N : ℕ}
    {B R : ℝ} {x g : ℕ → H} {xHat : H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (constNormStep B R (optConstStep N)) x g)
    (hR : ‖x 1 - xHat‖ ≤ R) (hN : 1 ≤ N) :
    f (x (N + 1)) - f xHat ≤
      (B * R / Real.sqrt ((N : ℝ) + 1)) * Real.sqrt (1 + (1 / 4) * Real.log (N : ℝ)) := by
  have hbase := last_iterate_sub_le_optConstStep hclosed hconv hsub hb hxHat htraj hR
  have hBR_nn : 0 ≤ B * R :=
    mul_nonneg (hb.nonneg htraj.nonempty hsub) ((norm_nonneg (x 1 - xHat)).trans hR)
  have hmul := mul_le_mul_of_nonneg_left (constStepLastRate_optConstStep_le_sqrt_log hN) hBR_nn
  linarith [hbase, hmul, show B * R * (Real.sqrt (1 + (1 / 4) * Real.log (N : ℝ)) /
      Real.sqrt ((N : ℝ) + 1)) =
    (B * R / Real.sqrt ((N : ℝ) + 1)) * Real.sqrt (1 + (1 / 4) * Real.log (N : ℝ)) by ring]

/-- `[Nontrivial H]` witness exhibiting a nontrivial constant-step trajectory (`x 2 ≠ x 1`,
`‖g 1‖ = 1`) for `f z = ‖z‖` on the proper closed unit ball `X ≠ Set.univ` with constrained
minimizer `0 ∈ X` satisfying every hypothesis of `last_iterate_sub_le_optConstStep`. -/
theorem exists_constNormStep_traj_witness [Nontrivial H] :
    ∃ (X : Set H) (f : H → ℝ) (x g : ℕ → H),
      X ≠ Set.univ ∧ IsClosed X ∧ Convex ℝ X ∧ IsSubdifferentiableOn X f ∧
        HasBoundedSubgradOn X f 1 ∧ (0 : H) ∈ X ∧ IsMinOn f X 0 ∧
        IsProjSubgradTraj X f 1 (constNormStep 1 1 (optConstStep 1)) x g ∧
        ‖x 1 - (0 : H)‖ ≤ 1 ∧ ‖g 1‖ = 1 ∧ x 2 ≠ x 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  set u : H := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  set X : Set H := Metric.closedBall (0 : H) 1
  have hX_ne : X ≠ Set.univ := fun heq ↦ by
    have h2 : (2 : ℝ) • u ∈ X := heq ▸ mem_univ _
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm] at h2; norm_num at h2
  set f : H → ℝ := fun z ↦ ‖z‖
  have hsub : IsSubdifferentiableOn X f := isSubdifferentiableOn_iff.mpr fun z _ ↦ by
    by_cases hz : z = 0
    · refine ⟨0, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩; simp [f, hz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      refine ⟨‖z‖⁻¹ • z, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
      dsimp [f]
      rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hmul := mul_le_mul_of_nonneg_left (real_inner_le_norm z y) (inv_nonneg.mpr hz_pos.le)
      have hsq_c : ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hz_pos.ne', one_mul]
      have hy_c : ‖z‖⁻¹ * (‖z‖ * ‖y‖) = ‖y‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ hz_pos.ne', one_mul]
      linarith
  have hb : HasBoundedSubgradOn X f 1 := by
    simpa [f] using hasBoundedSubgradOn_of_lipschitzWith (lipschitzWith_one_norm (E := H)) X
  have hopt_pos : 0 < optConstStep 1 := optConstStep_pos 1
  have hopt_lt_one : optConstStep 1 < 1 := by
    rw [optConstStep_one]
    have hs2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    rw [div_lt_one (by linarith)]; linarith
  let x : ℕ → H := fun k ↦ if k ≤ 1 then u else (1 - optConstStep 1) • u
  let g : ℕ → H := fun _ ↦ u
  have hx1_mem : x 1 ∈ X := by simp [x, X, Metric.mem_closedBall, dist_zero_right, hu_norm]
  have hx2_mem : (1 - optConstStep 1) • u ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith),
      hu_norm, mul_one]; linarith
  have hu_subdiff : u ∈ hilbertSubdiff f u := mem_hilbertSubdiff_iff.mpr fun y ↦ by
    dsimp [f]; rw [inner_sub_right, real_inner_self_eq_norm_sq, hu_norm]
    have hcs := real_inner_le_norm u y; rw [hu_norm, one_mul] at hcs; linarith
  have htraj : IsProjSubgradTraj X f 1 (constNormStep 1 1 (optConstStep 1)) x g :=
    isProjSubgradTraj_iff.mpr ⟨hx1_mem, fun k hk ↦ by
      obtain rfl : k = 1 := by simpa using hk
      simpa [x, g] using hu_subdiff, fun k hk ↦ by
      obtain rfl : k = 1 := by simpa using hk
      simp only [x, show ¬(2 ≤ 1) by omega, ↓reduceIte, le_rfl, g, projSubgradStep_def,
        constNormStep_apply, mul_one, div_one,
        show u - optConstStep 1 • u = (1 - optConstStep 1) • u by module,
        metricProj_eq_self hx2_mem]⟩
  have hx2_ne : x 2 ≠ x 1 := fun heq ↦ by
    have hdiff : ‖x 2 - x 1‖ = optConstStep 1 := by
      rw [show x 2 - x 1 = (-optConstStep 1) • u by
          simp only [x, show ¬(2 ≤ 1) by omega, ↓reduceIte, le_rfl]; module,
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hopt_pos]
    rw [heq, sub_self, norm_zero] at hdiff; linarith
  refine ⟨X, f, x, g, hX_ne, Metric.isClosed_closedBall, convex_closedBall 0 1, hsub, hb,
    by simp [X], fun z _ ↦ by simp [f], htraj, by simp [x, hu_norm], by simp [g, hu_norm], hx2_ne⟩

end HilbertConvergence

end Papers.arxiv_2307_11134
