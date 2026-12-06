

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

import PaperLib.Optimization.FirstOrder.ReciprocalStepSeq

/-!
# Optimal Horizon-Dependent Subgradient Step-Size and Step-Length Schedules

Formalization of Section 5 (Sections 5.1, 5.2, and 5.4) of Zamani and Glineur
(`arXiv:2307.11134v1`), establishing the minimax lower bound `B * R / √(N + 1)` across general
linear-span black-box first-order methods (as well as arbitrary subgradient step-size and
step-length schedules) on `EuclideanSpace ℝ (Fin (N + 1))` together with the matching upper bounds
and exact attainment on complete real inner product spaces for both the linear-decay projected
subgradient step-size schedule (`Papers.arxiv_2307_11134.optSubgradStep`) and the linear-decay
projected normalized subgradient step-length schedule (`Papers.arxiv_2307_11134.optSubgradLength`).

## Main declarations

- **Optimal step-size schedule & last-iterate rate**:
  `Papers.arxiv_2307_11134.optSubgradStep`, `Papers.arxiv_2307_11134.optSubgradStep_def`,
  `Papers.arxiv_2307_11134.optSubgradStep_zero_left`,
  `Papers.arxiv_2307_11134.optSubgradStep_zero_right`,
  `Papers.arxiv_2307_11134.optSubgradStep_add_one`, `Papers.arxiv_2307_11134.optSubgradStep_pos`,
  `Papers.arxiv_2307_11134.optSubgradStep_nonneg`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optSubgradStep`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optSubgradStep_of_isMinOn`.
- **Optimal step-length schedule & last-iterate rate**:
  `Papers.arxiv_2307_11134.optSubgradLength`, `Papers.arxiv_2307_11134.optSubgradLength_def`,
  `Papers.arxiv_2307_11134.optSubgradLength_zero_left`,
  `Papers.arxiv_2307_11134.optSubgradLength_add_one`,
  `Papers.arxiv_2307_11134.optSubgradLength_pos`,
  `Papers.arxiv_2307_11134.optSubgradLength_nonneg`,
  `Papers.arxiv_2307_11134.optSubgradStep_eq_div_B`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optSubgradLength`,
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optSubgradLength_of_isMinOn`.
- **Minimax last-iterate lower bound & exactness**:
  `Papers.arxiv_2307_11134.exists_linearSpan_last_iterate_ge_div_sqrt`,
  `Papers.arxiv_2307_11134.exists_blackBox_linearSpan_last_iterate_ge_div_sqrt`,
  `Papers.arxiv_2307_11134.exists_linearSpan_last_iterate_ge_nesterov`,
  `Papers.arxiv_2307_11134.exists_last_iterate_ge_div_sqrt`,
  `Papers.arxiv_2307_11134.exists_optSubgradStep_tight`,
  `Papers.arxiv_2307_11134.exists_norm_last_iterate_ge_div_sqrt`,
  `Papers.arxiv_2307_11134.exists_optSubgradLength_tight`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2307_11134.exists_optSubgradStep_traj_witness`,
  `Papers.arxiv_2307_11134.exists_optSubgradLength_traj_witness`.

## Source correspondence

Read against Section 5 of `subgradient-last-arxiv.tex`; see `README.md#formalization-notes` for
Hilbert-space domain and expository proof notes:
- Section 5.1 lower bound (Eq. (5.1), lines 575–584):
  `Papers.arxiv_2307_11134.exists_linearSpan_last_iterate_ge_div_sqrt`,
  `Papers.arxiv_2307_11134.exists_blackBox_linearSpan_last_iterate_ge_div_sqrt`,
  `Papers.arxiv_2307_11134.exists_linearSpan_last_iterate_ge_nesterov`,
  `Papers.arxiv_2307_11134.exists_last_iterate_ge_div_sqrt`,
  `Papers.arxiv_2307_11134.exists_norm_last_iterate_ge_div_sqrt`,
  `Papers.arxiv_2307_11134.exists_optSubgradStep_tight`,
  `Papers.arxiv_2307_11134.exists_optSubgradLength_tight`.
- Algorithm 4: `Papers.arxiv_2307_11134.optSubgradStep` with `Optimization.IsProjSubgradTraj`.
- Theorem 5.1, Eq. (5.2):
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optSubgradStep` and
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optSubgradStep_of_isMinOn`.
- Algorithm 5: `Papers.arxiv_2307_11134.optSubgradLength` with
  `Optimization.IsProjNormSubgradTraj`.
- Theorem 5.3 (lines 760–796): `Papers.arxiv_2307_11134.last_iterate_sub_le_optSubgradLength` and
  `Papers.arxiv_2307_11134.last_iterate_sub_le_optSubgradLength_of_isMinOn`.
-/

public section

open Set BigOperators Optimization
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2307_11134

/-! ### 1. Backward reciprocal moving-reference weights -/

section BackwardWeights

private lemma finset_Icc_insert_left {a b : ℕ} (hab : a ≤ b) :
    Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma finset_Icc_one_succ_opt (N : ℕ) :
    Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private noncomputable def auxInvWeight (N : ℕ) (h : ℕ → ℝ) (sLast : ℝ) : ℕ → ℝ
  | 0 => sLast
  | r + 1 => auxInvWeight N h sLast r + h (N - r) / auxInvWeight N h sLast r

private lemma auxInvWeight_pos {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ} (hs : 0 < sLast)
    (hh : ∀ k ∈ Finset.Icc 1 N, 0 ≤ h k) {r : ℕ} (hr : r ≤ N) :
    0 < auxInvWeight N h sLast r := by
  induction r with
  | zero => exact hs
  | succ m ih =>
    have hm_pos : 0 < auxInvWeight N h sLast m := ih (by omega)
    have hhm : 0 ≤ h (N - m) := hh (N - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact add_pos_of_pos_of_nonneg hm_pos (div_nonneg hhm hm_pos.le)

private noncomputable def invRefWeight (N : ℕ) (h : ℕ → ℝ) (sLast : ℝ) (k : ℕ) : ℝ :=
  if k ≤ N then auxInvWeight N h sLast (N - k) else sLast

private noncomputable def backwardRefWeight (N : ℕ) (h : ℕ → ℝ) (sLast : ℝ) (k : ℕ) : ℝ :=
  (invRefWeight N h sLast k)⁻¹

private lemma invRefWeight_pos {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ} (hs : 0 < sLast)
    (hh : ∀ k ∈ Finset.Icc 1 N, 0 ≤ h k) (k : ℕ) :
    0 < invRefWeight N h sLast k := by
  dsimp only [invRefWeight]
  split_ifs with hk
  · exact auxInvWeight_pos hs hh (Nat.sub_le N k)
  · exact hs

private lemma invRefWeight_eq_sLast_of_ge {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ} {k : ℕ} (hk : N ≤ k) :
    invRefWeight N h sLast k = sLast := by
  dsimp only [invRefWeight]
  split_ifs with hle
  · obtain rfl : k = N := le_antisymm hle hk
    simp [auxInvWeight]
  · rfl

private lemma invRefWeight_pred_eq {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ} {k : ℕ}
    (hk : k ∈ Finset.Icc 1 N) :
    invRefWeight N h sLast (k - 1) =
      invRefWeight N h sLast k + h k / invRefWeight N h sLast k := by
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  have hk_pred : k - 1 ≤ N := by omega
  simp only [invRefWeight, hk_pred, hkN, ↓reduceIte]
  rw [show N - (k - 1) = (N - k) + 1 by omega]
  dsimp only [auxInvWeight]
  rw [show N - (N - k) = k by omega]

private lemma invRefWeight_succ_le {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ} (hs : 0 < sLast)
    (hh : ∀ k ∈ Finset.Icc 1 N, 0 ≤ h k) {k : ℕ} (hk : k ≤ N) :
    invRefWeight N h sLast (k + 1) ≤ invRefWeight N h sLast k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [invRefWeight_eq_sLast_of_ge (by omega), invRefWeight_eq_sLast_of_ge le_rfl]
  · have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpred := invRefWeight_pred_eq (h := h) (sLast := sLast) hk1
    rw [Nat.add_sub_cancel] at hpred
    rw [hpred]
    exact le_add_of_nonneg_right
      (div_nonneg (hh (k + 1) hk1) (invRefWeight_pos hs hh (k + 1)).le)

private lemma backwardRefWeight_pos {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ} (hs : 0 < sLast)
    (hh : ∀ k ∈ Finset.Icc 1 N, 0 ≤ h k) (k : ℕ) :
    0 < backwardRefWeight N h sLast k :=
  inv_pos.mpr (invRefWeight_pos hs hh k)

private lemma backwardRefWeight_mono {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ} (hs : 0 < sLast)
    (hh : ∀ k ∈ Finset.Icc 1 N, 0 ≤ h k) {k : ℕ} (hk : k ≤ N) :
    backwardRefWeight N h sLast k ≤ backwardRefWeight N h sLast (k + 1) :=
  inv_anti₀ (invRefWeight_pos hs hh (k + 1)) (invRefWeight_succ_le hs hh hk)

private lemma sum_mul_backwardRefWeight {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ}
    (hh_last : h (N + 1) = sLast ^ 2) (hs : 0 < sLast) {k : ℕ} (hk : k ∈ Finset.Icc 1 (N + 1)) :
    ∑ i ∈ Finset.Icc k (N + 1), h i * backwardRefWeight N h sLast i =
      invRefWeight N h sLast (k - 1) := by
  have hback : ∀ d ≤ N,
      ∑ i ∈ Finset.Icc (N + 1 - d) (N + 1), h i * backwardRefWeight N h sLast i =
        invRefWeight N h sLast (N + 1 - d - 1) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel,
        hh_last, backwardRefWeight, invRefWeight_eq_sLast_of_ge (Nat.le_succ N),
        invRefWeight_eq_sLast_of_ge le_rfl]
      field_simp [hs.ne']
    | succ r ih =>
      set m : ℕ := N + 1 - (r + 1)
      have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hm_succ : m + 1 = N + 1 - r := by omega
      rw [finset_Icc_insert_left (show m ≤ N + 1 by omega),
        Finset.sum_insert (by simp), hm_succ, ih (by omega),
        show N + 1 - r - 1 = m by omega, invRefWeight_pred_eq hm_mem]
      dsimp only [backwardRefWeight]
      ring
  obtain ⟨hk1, hkN1⟩ := Finset.mem_Icc.mp hk
  have hsub : N + 1 - (N + 1 - k) = k := by omega
  simpa only [hsub] using hback (N + 1 - k) (by omega)

private lemma subgradRefCoeff_backwardRefWeight_eq_zero {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ}
    (hh_last : h (N + 1) = sLast ^ 2) (hs : 0 < sLast)
    (hh : ∀ k ∈ Finset.Icc 1 N, 0 ≤ h k) {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    subgradRefCoeff N h (backwardRefWeight N h sLast) k = 0 := by
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  rw [subgradRefCoeff_def,
    sum_mul_backwardRefWeight hh_last hs (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)]
  dsimp only [backwardRefWeight]
  have hsk : 0 < invRefWeight N h sLast k := invRefWeight_pos hs hh k
  have hsk1 : 0 < invRefWeight N h sLast (k - 1) := invRefWeight_pos hs hh (k - 1)
  rw [sub_mul, inv_mul_cancel₀ hsk1.ne', inv_mul_eq_div, invRefWeight_pred_eq hk]
  field_simp [hsk.ne']
  ring

private lemma subgradRefCoeff_backwardRefWeight_last {N : ℕ} {h : ℕ → ℝ} {sLast : ℝ}
    (hh_last : h (N + 1) = sLast ^ 2) (hs : 0 < sLast) :
    subgradRefCoeff N h (backwardRefWeight N h sLast) (N + 1) = 1 := by
  rw [subgradRefCoeff_last, hh_last, backwardRefWeight, backwardRefWeight,
    invRefWeight_eq_sLast_of_ge (Nat.le_succ N), invRefWeight_eq_sLast_of_ge le_rfl]
  field_simp [hs.ne']

end BackwardWeights

/-! ### 2. Optimal horizon-dependent step-size schedule and last-iterate rate -/

section StepSizes

/-- Horizon-dependent linear-decay step-size schedule
`R * ((N : ℝ) + 1 - (k : ℝ)) / (B * √(((N : ℝ) + 1) ^ 3))` for optimal last-iterate projected
subgradient descent over `N` steps. -/
@[expose] noncomputable def optSubgradStep (B R : ℝ) (N k : ℕ) : ℝ :=
  R * ((N : ℝ) + 1 - (k : ℝ)) / (B * Real.sqrt (((N : ℝ) + 1) ^ 3))

/-- Definitional unfolding of `optSubgradStep`. -/
theorem optSubgradStep_def (B R : ℝ) (N k : ℕ) :
    optSubgradStep B R N k =
      R * ((N : ℝ) + 1 - (k : ℝ)) / (B * Real.sqrt (((N : ℝ) + 1) ^ 3)) := rfl

@[simp, grind =] theorem optSubgradStep_zero_left (R : ℝ) (N k : ℕ) :
    optSubgradStep 0 R N k = 0 := by
  simp [optSubgradStep_def]

@[simp, grind =] theorem optSubgradStep_zero_right (B : ℝ) (N k : ℕ) :
    optSubgradStep B 0 N k = 0 := by
  simp [optSubgradStep_def]

@[simp, grind =] theorem optSubgradStep_add_one (B R : ℝ) (N : ℕ) :
    optSubgradStep B R N (N + 1) = 0 := by
  rw [optSubgradStep_def]
  push_cast
  simp

/-- `optSubgradStep B R N k` is strictly positive whenever `0 < B`, `0 < R`, and `k ≤ N`. -/
theorem optSubgradStep_pos {B R : ℝ} {N k : ℕ} (hB : 0 < B) (hR : 0 < R) (hk : k ≤ N) :
    0 < optSubgradStep B R N k := by
  rw [optSubgradStep_def]
  have hk_cast : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
  have hnum : 0 < (N : ℝ) + 1 - (k : ℝ) := by linarith
  have hsqrt : 0 < Real.sqrt (((N : ℝ) + 1) ^ 3) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (mul_pos hR hnum) (mul_pos hB hsqrt)

/-- `optSubgradStep B R N k` is nonnegative whenever `0 ≤ B`, `0 ≤ R`, and `k ≤ N + 1`. -/
theorem optSubgradStep_nonneg {B R : ℝ} {N k : ℕ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hk : k ≤ N + 1) :
    0 ≤ optSubgradStep B R N k := by
  rw [optSubgradStep_def]
  have hk_cast : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
  have hnum : 0 ≤ (N : ℝ) + 1 - (k : ℝ) := by linarith
  exact div_nonneg (mul_nonneg hR hnum) (mul_nonneg hB (Real.sqrt_nonneg _))

private noncomputable def optModelStep (B R : ℝ) (N k : ℕ) : ℝ :=
  if k = N + 1 then R / (B * Real.sqrt (((N : ℝ) + 1) ^ 3)) else optSubgradStep B R N k

private lemma optModelStep_nonneg {B R : ℝ} {N k : ℕ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hk : k ≤ N + 1) : 0 ≤ optModelStep B R N k := by
  dsimp only [optModelStep]
  split_ifs
  · exact div_nonneg hR (mul_nonneg hB (Real.sqrt_nonneg _))
  · exact optSubgradStep_nonneg hB hR hk

private lemma optModelStep_eq_mul_sq {B R : ℝ} (N : ℕ) {k : ℕ} (hk : k ≤ N)
    {sLast : ℝ} (hs_sq : sLast ^ 2 = R / (B * Real.sqrt (((N : ℝ) + 1) ^ 3))) :
    optModelStep B R N k = ((N : ℝ) + 1 - (k : ℝ)) * sLast ^ 2 := by
  have hk_ne : k ≠ N + 1 := by omega
  simp only [optModelStep, hk_ne, ↓reduceIte, optSubgradStep_def, hs_sq]
  ring

private lemma auxInvWeight_optModelStep {B R : ℝ} {N : ℕ} {sLast : ℝ} (hs : 0 < sLast)
    (hs_sq : sLast ^ 2 = R / (B * Real.sqrt (((N : ℝ) + 1) ^ 3))) {r : ℕ} (hr : r ≤ N) :
    auxInvWeight N (optModelStep B R N) sLast r = ((r : ℝ) + 1) * sLast := by
  induction r with
  | zero => simp [auxInvWeight]
  | succ m ih =>
    have hm_eq := ih (by omega)
    have hstep := optModelStep_eq_mul_sq N (show N - m ≤ N by omega) hs_sq
    have hcast : (N : ℝ) + 1 - ((N - m : ℕ) : ℝ) = (m : ℝ) + 1 := by
      have hmN : m ≤ N := by omega
      rw [Nat.cast_sub hmN]
      ring
    rw [hcast] at hstep
    dsimp only [auxInvWeight]
    rw [hm_eq, hstep]
    have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
    field_simp [hs.ne', hm1_pos.ne']
    push_cast
    ring

private lemma auxInvWeight_le_of_step_le {B R : ℝ} (hB : 0 < B) (hR : 0 < R) {N : ℕ}
    {hEff : ℕ → ℝ} {sLast : ℝ} (hs : 0 < sLast)
    (hs_sq : sLast ^ 2 = R / (B * Real.sqrt (((N : ℝ) + 1) ^ 3)))
    (hle : ∀ k ∈ Finset.Icc 1 N, optModelStep B R N k ≤ hEff k) {r : ℕ} (hr : r ≤ N) :
    auxInvWeight N (optModelStep B R N) sLast r ≤ auxInvWeight N hEff sLast r := by
  induction r with
  | zero => exact le_rfl
  | succ m ih =>
    have hm_mem : N - m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm_closed := auxInvWeight_optModelStep hs hs_sq (show m ≤ N by omega)
    have hstep := optModelStep_eq_mul_sq N (show N - m ≤ N by omega) hs_sq
    have hcast : (N : ℝ) + 1 - ((N - m : ℕ) : ℝ) = (m : ℝ) + 1 := by
      rw [Nat.cast_sub (show m ≤ N by omega)]; ring
    rw [hcast] at hstep
    have ha_nn : 0 ≤ optModelStep B R N (N - m) :=
      optModelStep_nonneg hB.le hR.le (by omega)
    have hx_pos : 0 < auxInvWeight N (optModelStep B R N) sLast m := by
      rw [hm_closed]; positivity
    have hax : optModelStep B R N (N - m) ≤ (auxInvWeight N (optModelStep B R N) sLast m) ^ 2 := by
      rw [hstep, hm_closed]
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity, sq_nonneg sLast]
    dsimp only [auxInvWeight]
    exact add_div_le_add_div ha_nn (hle (N - m) hm_mem) hx_pos (ih (by omega)) hax

private lemma backwardRefWeight_le_optModelStep {B R : ℝ} (hB : 0 < B) (hR : 0 < R) {N : ℕ}
    {hEff : ℕ → ℝ} {sLast : ℝ} (hs : 0 < sLast)
    (hs_sq : sLast ^ 2 = R / (B * Real.sqrt (((N : ℝ) + 1) ^ 3)))
    (hle : ∀ k ∈ Finset.Icc 1 N, optModelStep B R N k ≤ hEff k) (k : ℕ) :
    backwardRefWeight N hEff sLast k ≤ backwardRefWeight N (optModelStep B R N) sLast k := by
  have hh_model : ∀ j ∈ Finset.Icc 1 N, 0 ≤ optModelStep B R N j := fun j hj ↦
    optModelStep_nonneg hB.le hR.le (by have := (Finset.mem_Icc.mp hj).2; omega)
  dsimp only [backwardRefWeight, invRefWeight]
  split_ifs with hk
  · exact inv_anti₀ (auxInvWeight_pos hs hh_model (Nat.sub_le N k))
      (auxInvWeight_le_of_step_le hB hR hs hs_sq hle (Nat.sub_le N k))
  · exact le_rfl

private lemma optModelStep_mul_backwardRefWeight {B R : ℝ} {N : ℕ} {sLast : ℝ} (hs : 0 < sLast)
    (hs_sq : sLast ^ 2 = R / (B * Real.sqrt (((N : ℝ) + 1) ^ 3)))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (N + 1)) :
    optModelStep B R N k * backwardRefWeight N (optModelStep B R N) sLast k = sLast := by
  obtain ⟨hk1, hkN1⟩ := Finset.mem_Icc.mp hk
  rcases eq_or_lt_of_le hkN1 with rfl | hlt
  · simp only [optModelStep, ↓reduceIte, backwardRefWeight,
      invRefWeight_eq_sLast_of_ge (Nat.le_succ N), ← hs_sq]
    field_simp [hs.ne']
  · have hkN : k ≤ N := by omega
    rw [optModelStep_eq_mul_sq N hkN hs_sq]
    simp only [backwardRefWeight, invRefWeight, hkN, ↓reduceIte,
      auxInvWeight_optModelStep hs hs_sq (Nat.sub_le N k)]
    have hcast : ((N - k : ℕ) : ℝ) + 1 = (N : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub hkN]; ring
    rw [hcast]
    have hpos : 0 < (N : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
      linarith
    field_simp [hs.ne', hpos.ne']

private lemma last_iterate_le_of_dominating_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H} {f : H → ℝ} {N : ℕ}
    {hEff : ℕ → ℝ} {x gExt : ℕ → H} {xHat : H} {B R : ℝ}
    (hB : 0 < B) (hR_pos : 0 < R) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hsub : IsSubdifferentiableOn X f) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N hEff x gExt)
    (hg_last : gExt (N + 1) ∈ hilbertSubdiff f (x (N + 1)))
    (hh_last : hEff (N + 1) = R / (B * Real.sqrt (((N : ℝ) + 1) ^ 3)))
    (hle : ∀ k ∈ Finset.Icc 1 N, optModelStep B R N k ≤ hEff k)
    (hquad : ∀ k ∈ Finset.Icc 1 (N + 1),
      (hEff k) ^ 2 * ‖gExt k‖ ^ 2 ≤ (optModelStep B R N k) ^ 2 * B ^ 2)
    (hR : ‖x 1 - xHat‖ ≤ R) :
    f (x (N + 1)) - f xHat ≤ B * R / Real.sqrt ((N : ℝ) + 1) := by
  set M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsqrt_cube : Real.sqrt (M ^ 3) = M * Real.sqrt M := by
    rw [show M ^ 3 = M ^ 2 * M by ring, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_pos.le]
  set η : ℝ := R / (B * Real.sqrt (M ^ 3))
  have hη_pos : 0 < η := by dsimp [η]; rw [hsqrt_cube]; positivity
  set sLast : ℝ := Real.sqrt η
  have hsLast_pos : 0 < sLast := Real.sqrt_pos.mpr hη_pos
  have hsLast_sq : sLast ^ 2 = η := Real.sq_sqrt hη_pos.le
  have hh_eff_N : ∀ k ∈ Finset.Icc 1 N, 0 ≤ hEff k := fun k hk ↦
    (optModelStep_nonneg hB.le hR_pos.le (by have := (Finset.mem_Icc.mp hk).2; omega)).trans
      (hle k hk)
  have hh_eff_all : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ hEff k := fun k hk ↦ by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with rfl | hlt
    · rw [hh_last]; exact hη_pos.le
    · exact hh_eff_N k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩)
  set uEff := backwardRefWeight N hEff sLast
  set uMod := backwardRefWeight N (optModelStep B R N) sLast
  have hgap := weighted_subgrad_ref_gap_ineq hclosed (hsub.convexOn hconv) hxHat htraj hg_last
    hh_eff_all (backwardRefWeight_pos hsLast_pos hh_eff_N 0)
    (fun k hk ↦ backwardRefWeight_mono hsLast_pos hh_eff_N hk)
  have hlhs : ∑ k ∈ Finset.Icc 1 (N + 1), subgradRefCoeff N hEff uEff k * (f (x k) - f xHat) =
      f (x (N + 1)) - f xHat := by
    rw [finset_Icc_one_succ_opt N, Finset.sum_insert (by simp),
      subgradRefCoeff_backwardRefWeight_last (hh_last.trans hsLast_sq.symm) hsLast_pos, one_mul,
      Finset.sum_eq_zero fun k hk ↦ by
        rw [subgradRefCoeff_backwardRefWeight_eq_zero (hh_last.trans hsLast_sq.symm) hsLast_pos
          hh_eff_N hk, zero_mul], add_zero]
  have hu0_le : uEff 0 ≤ uMod 0 :=
    backwardRefWeight_le_optModelStep hB hR_pos hsLast_pos hsLast_sq hle 0
  have huMod0 : uMod 0 = (M * sLast)⁻¹ := by
    simp only [uMod, backwardRefWeight, invRefWeight, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      auxInvWeight_optModelStep hsLast_pos hsLast_sq le_rfl, M]
  have hinit_bound : (uEff 0) ^ 2 / 2 * ‖x 1 - xHat‖ ^ 2 ≤ (uMod 0) ^ 2 / 2 * R ^ 2 := by
    have hu_sq : (uEff 0) ^ 2 ≤ (uMod 0) ^ 2 :=
      sq_le_sq' (by linarith [backwardRefWeight_pos hsLast_pos hh_eff_N 0, hu0_le]) hu0_le
    have hR_sq : ‖x 1 - xHat‖ ^ 2 ≤ R ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x 1 - xHat), hR]) hR
    nlinarith [sq_nonneg (uEff 0), sq_nonneg ‖x 1 - xHat‖]
  have hsum_bound : ∑ k ∈ Finset.Icc 1 (N + 1), (hEff k) ^ 2 * (uEff k) ^ 2 * ‖gExt k‖ ^ 2 ≤
      M * (η * B ^ 2) := by
    have hcard : ((Finset.Icc 1 (N + 1)).card : ℝ) = M := by
      rw [Nat.card_Icc]; dsimp [M]; push_cast; ring
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have huk_le : uEff k ≤ uMod k :=
      backwardRefWeight_le_optModelStep hB hR_pos hsLast_pos hsLast_sq hle k
    have huk_pos : 0 < uEff k := backwardRefWeight_pos hsLast_pos hh_eff_N k
    have huk_sq : (uEff k) ^ 2 ≤ (uMod k) ^ 2 := sq_le_sq' (by linarith) huk_le
    have hprod_le : ((hEff k) ^ 2 * ‖gExt k‖ ^ 2) * (uEff k) ^ 2 ≤
        ((optModelStep B R N k) ^ 2 * B ^ 2) * (uMod k) ^ 2 :=
      mul_le_mul (hquad k hk) huk_sq (sq_nonneg _) (by positivity)
    have hmod_prod : ((optModelStep B R N k) ^ 2 * B ^ 2) * (uMod k) ^ 2 = η * B ^ 2 := by
      rw [show ((optModelStep B R N k) ^ 2 * B ^ 2) * (uMod k) ^ 2 =
          (optModelStep B R N k * uMod k) ^ 2 * B ^ 2 by ring,
        optModelStep_mul_backwardRefWeight hsLast_pos hsLast_sq hk, hsLast_sq]
    linarith
  have hrhs_eval : (uMod 0) ^ 2 / 2 * R ^ 2 + (1 / 2) * (M * (η * B ^ 2)) =
      B * R / Real.sqrt M := by
    rw [huMod0, inv_pow, mul_pow, hsLast_sq]
    dsimp only [η]
    rw [hsqrt_cube]
    field_simp [hB.ne', hR_pos.ne', hM_pos.ne', hsM_pos.ne']
    rw [Real.sq_sqrt hM_pos.le]
    ring
  linarith

/-- **Optimal last-iterate rate for linear-decay subgradient step sizes**: on a closed convex
subset `X` of a complete real inner product space `H`, if `f` is subdifferentiable on `X` with
`B`-bounded subgradients, `xHat ∈ X`, `(x, g)` is a 1-based projected subgradient trajectory of
horizon `N` with step sizes `optSubgradStep B R N`, and `‖x 1 - xHat‖ ≤ R`, then
`f (x (N + 1)) - f xHat ≤ B * R / √(N + 1)`. -/
theorem last_iterate_sub_le_optSubgradStep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H} {f : H → ℝ} {N : ℕ}
    {x g : ℕ → H} {xHat : H} {B R : ℝ}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N (optSubgradStep B R N) x g) (hR : ‖x 1 - xHat‖ ≤ R) :
    f (x (N + 1)) - f xHat ≤ B * R / Real.sqrt ((N : ℝ) + 1) := by
  have hB_nn : 0 ≤ B := hb.nonneg htraj.nonempty hsub
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hR
  have hx_last : x (N + 1) ∈ X := htraj.mem_of_le hclosed hconv (by simp)
  rcases eq_or_lt_of_le hB_nn with rfl | hB_pos
  · simp only [zero_mul, zero_div]
    linarith [hb.eq_of_zero hsub hx_last hxHat]
  · rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
    · have hx1 : x 1 = xHat := sub_eq_zero.mp (norm_le_zero_iff.mp hR)
      have hxN1 : x (N + 1) = x 1 := htraj.eq_init_of_forall_step_eq_zero
        (fun k _ ↦ optSubgradStep_zero_right B N k) (by simp)
      simp [hxN1, hx1]
    · obtain ⟨gLast, hgLast⟩ := hsub (x (N + 1)) hx_last
      let gExt : ℕ → H := fun k ↦ if k = N + 1 then gLast else g k
      have htraj_ext : IsProjSubgradTraj X f N (optModelStep B R N) x gExt :=
        ⟨htraj.1, fun k hk ↦ by
          have hk_ne : k ≠ N + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
          simpa [gExt, hk_ne] using htraj.2.1 k hk, fun k hk ↦ by
          have hk_ne : k ≠ N + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
          simpa [optModelStep, gExt, hk_ne] using htraj.2.2 k hk⟩
      refine last_iterate_le_of_dominating_step hB_pos hR_pos hclosed hconv hsub hxHat htraj_ext
        (by simp [gExt, hgLast]) (by simp [optModelStep]) (fun _ _ ↦ le_rfl) (fun k hk ↦ ?_) hR
      have hxk : x k ∈ X := htraj.mem_of_le hclosed hconv hk
      have hgk_le : ‖gExt k‖ ≤ B := by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with rfl | hlt
        · simpa [gExt] using hb (x (N + 1)) hxk gLast hgLast
        · have hkN : k ∈ Finset.Icc 1 N :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩
          simpa [gExt, show k ≠ N + 1 by omega] using hb (x k) hxk (g k) (htraj.2.1 k hkN)
      have hgk_sq : ‖gExt k‖ ^ 2 ≤ B ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (gExt k), hgk_le]) hgk_le
      nlinarith [sq_nonneg (optModelStep B R N k)]

/-- Minimizer specialization of `last_iterate_sub_le_optSubgradStep`: when `xStar ∈ X` minimizes
`f` over `X` and `‖x 1 - xStar‖ ≤ R`, the last-iterate optimality gap satisfies
`0 ≤ f (x (N + 1)) - f xStar ≤ B * R / √(N + 1)`. -/
theorem last_iterate_sub_le_optSubgradStep_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H} {f : H → ℝ} {N : ℕ}
    {x g : ℕ → H} {xStar : H} {B R : ℝ}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (htraj : IsProjSubgradTraj X f N (optSubgradStep B R N) x g) (hR : ‖x 1 - xStar‖ ≤ R) :
    0 ≤ f (x (N + 1)) - f xStar ∧
      f (x (N + 1)) - f xStar ≤ B * R / Real.sqrt ((N : ℝ) + 1) :=
  ⟨sub_nonneg.mpr (isMinOn_iff.mp hmin (x (N + 1)) (htraj.mem_of_le hclosed hconv (by simp))),
    last_iterate_sub_le_optSubgradStep hclosed hconv hsub hb hxStar htraj hR⟩

end StepSizes

/-! ### 3. Optimal horizon-dependent step-length schedule and last-iterate rate -/

section StepLengths

/-- Horizon-dependent linear-decay step-length schedule
`R * ((N : ℝ) + 1 - (k : ℝ)) / √(((N : ℝ) + 1) ^ 3)` for optimal last-iterate projected normalized
subgradient descent over `N` steps. -/
@[expose] noncomputable def optSubgradLength (R : ℝ) (N k : ℕ) : ℝ :=
  R * ((N : ℝ) + 1 - (k : ℝ)) / Real.sqrt (((N : ℝ) + 1) ^ 3)

/-- Definitional unfolding of `optSubgradLength`. -/
theorem optSubgradLength_def (R : ℝ) (N k : ℕ) :
    optSubgradLength R N k = R * ((N : ℝ) + 1 - (k : ℝ)) / Real.sqrt (((N : ℝ) + 1) ^ 3) := rfl

@[simp, grind =] theorem optSubgradLength_zero_left (N k : ℕ) :
    optSubgradLength 0 N k = 0 := by
  simp [optSubgradLength_def]

@[simp, grind =] theorem optSubgradLength_add_one (R : ℝ) (N : ℕ) :
    optSubgradLength R N (N + 1) = 0 := by
  rw [optSubgradLength_def]
  push_cast
  simp

/-- `optSubgradLength R N k` is strictly positive whenever `0 < R` and `k ≤ N`. -/
theorem optSubgradLength_pos {R : ℝ} {N k : ℕ} (hR : 0 < R) (hk : k ≤ N) :
    0 < optSubgradLength R N k := by
  rw [optSubgradLength_def]
  have hk_cast : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
  have hnum : 0 < (N : ℝ) + 1 - (k : ℝ) := by linarith
  have hsqrt : 0 < Real.sqrt (((N : ℝ) + 1) ^ 3) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (mul_pos hR hnum) hsqrt

/-- `optSubgradLength R N k` is nonnegative whenever `0 ≤ R` and `k ≤ N + 1`. -/
theorem optSubgradLength_nonneg {R : ℝ} {N k : ℕ} (hR : 0 ≤ R) (hk : k ≤ N + 1) :
    0 ≤ optSubgradLength R N k := by
  rw [optSubgradLength_def]
  have hk_cast : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
  have hnum : 0 ≤ (N : ℝ) + 1 - (k : ℝ) := by linarith
  exact div_nonneg (mul_nonneg hR hnum) (Real.sqrt_nonneg _)

/-- For every subgradient norm bound `B : ℝ`, `optSubgradStep B R N k` equals
`optSubgradLength R N k / B`. -/
theorem optSubgradStep_eq_div_B (B R : ℝ) (N k : ℕ) :
    optSubgradStep B R N k = optSubgradLength R N k / B := by
  rw [optSubgradStep_def, optSubgradLength_def, div_div, mul_comm _ B]

/-- **Optimal last-iterate rate for linear-decay normalized subgradient step lengths**: on a closed
convex subset `X` of a complete real inner product space `H`, if `f` is subdifferentiable on `X`
with `B`-bounded subgradients, `xHat ∈ X`, `(x, g)` is a 1-based projected normalized subgradient
trajectory of horizon `N` with step lengths `optSubgradLength R N`, and `‖x 1 - xHat‖ ≤ R`, then
`f (x (N + 1)) - f xHat ≤ B * R / √(N + 1)`. -/
theorem last_iterate_sub_le_optSubgradLength {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H} {f : H → ℝ} {N : ℕ}
    {x g : ℕ → H} {xHat : H} {B R : ℝ}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjNormSubgradTraj X f N (optSubgradLength R N) x g) (hR : ‖x 1 - xHat‖ ≤ R) :
    f (x (N + 1)) - f xHat ≤ B * R / Real.sqrt ((N : ℝ) + 1) := by
  have hB_nn : 0 ≤ B := hb.nonneg htraj.nonempty hsub
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hR
  have hx_last : x (N + 1) ∈ X := htraj.mem_of_le hclosed hconv (by simp)
  rcases eq_or_lt_of_le hB_nn with rfl | hB_pos
  · simp only [zero_mul, zero_div]
    linarith [hb.eq_of_zero hsub hx_last hxHat]
  · rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
    · have hx1 : x 1 = xHat := sub_eq_zero.mp (norm_le_zero_iff.mp hR)
      have hxN1 : x (N + 1) = x 1 := htraj.eq_init_of_forall_step_eq_zero
        (fun k _ ↦ optSubgradLength_zero_left N k) (by simp)
      simp [hxN1, hx1]
    · have htraj_raw := htraj.isProjSubgradTraj (optSubgradStep B R N)
      obtain ⟨gLast, hgLast⟩ := hsub (x (N + 1)) hx_last
      let gExt : ℕ → H := fun k ↦ if k = N + 1 then gLast else g k
      let hEff : ℕ → ℝ := fun k ↦
        if k = N + 1 then R / (B * Real.sqrt (((N : ℝ) + 1) ^ 3))
        else @ite ℝ (g k = 0) (Classical.propDecidable _)
          (optSubgradStep B R N k) (optSubgradLength R N k / ‖g k‖)
      have htraj_ext : IsProjSubgradTraj X f N hEff x gExt :=
        ⟨htraj_raw.1, fun k hk ↦ by
          have hk_ne : k ≠ N + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
          simpa [gExt, hk_ne] using htraj_raw.2.1 k hk, fun k hk ↦ by
          have hk_ne : k ≠ N + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
          simpa [hEff, gExt, hk_ne] using htraj_raw.2.2 k hk⟩
      refine last_iterate_le_of_dominating_step hB_pos hR_pos hclosed hconv hsub hxHat htraj_ext
        (by simp [gExt, hgLast]) (by simp [hEff]) (fun k hk ↦ ?_) (fun k hk ↦ ?_) hR
      · obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
        have hk_ne : k ≠ N + 1 := by omega
        simp only [optModelStep, hEff, hk_ne, ↓reduceIte]
        by_cases hg0 : g k = 0
        · simp [hg0]
        · simp only [hg0, ↓reduceIte, optSubgradStep_eq_div_B]
          have hxk : x k ∈ X := htraj.mem_of_le hclosed hconv (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
          have hgk_le : ‖g k‖ ≤ B := hb (x k) hxk (g k) (htraj.2.1 k hk)
          exact div_le_div_of_nonneg_left (optSubgradLength_nonneg hR_pos.le (by omega))
            (norm_pos_iff.mpr hg0) hgk_le
      · obtain ⟨hk1, hkN1⟩ := Finset.mem_Icc.mp hk
        rcases eq_or_lt_of_le hkN1 with rfl | hlt
        · simp only [hEff, optModelStep, ↓reduceIte, gExt]
          have hgLast_le : ‖gLast‖ ≤ B := hb (x (N + 1)) hx_last gLast hgLast
          have hgLast_sq : ‖gLast‖ ^ 2 ≤ B ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg gLast, hgLast_le]) hgLast_le
          nlinarith [sq_nonneg (R / (B * Real.sqrt (((N : ℝ) + 1) ^ 3)))]
        · have hk_ne : k ≠ N + 1 := by omega
          simp only [hEff, optModelStep, hk_ne, ↓reduceIte, gExt]
          by_cases hg0 : g k = 0
          · simp only [hg0, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, mul_zero]
            positivity
          · simp only [hg0, ↓reduceIte, optSubgradStep_eq_div_B]
            have hgn : ‖g k‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
            have hprod : (optSubgradLength R N k / ‖g k‖) ^ 2 * ‖g k‖ ^ 2 =
                (optSubgradLength R N k / B) ^ 2 * B ^ 2 := by
              field_simp [hgn, hB_pos.ne']
            exact hprod.le

/-- Minimizer specialization of `last_iterate_sub_le_optSubgradLength`: when `xStar ∈ X` minimizes
`f` over `X` and `‖x 1 - xStar‖ ≤ R`, the last-iterate optimality gap satisfies
`0 ≤ f (x (N + 1)) - f xStar ≤ B * R / √(N + 1)`. -/
theorem last_iterate_sub_le_optSubgradLength_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H} {f : H → ℝ} {N : ℕ}
    {x g : ℕ → H} {xStar : H} {B R : ℝ}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hsub : IsSubdifferentiableOn X f)
    (hb : HasBoundedSubgradOn X f B) (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar)
    (htraj : IsProjNormSubgradTraj X f N (optSubgradLength R N) x g) (hR : ‖x 1 - xStar‖ ≤ R) :
    0 ≤ f (x (N + 1)) - f xStar ∧
      f (x (N + 1)) - f xStar ≤ B * R / Real.sqrt ((N : ℝ) + 1) :=
  ⟨sub_nonneg.mpr (isMinOn_iff.mp hmin (x (N + 1)) (htraj.mem_of_le hclosed hconv (by simp))),
    last_iterate_sub_le_optSubgradLength hclosed hconv hsub hb hxStar htraj hR⟩

end StepLengths

/-! ### 4. Minimax last-iterate lower bound and exactness of optimal schedules -/

section MinimaxLowerBound

private noncomputable def lowerSlope (B : ℝ) (N : ℕ) :
    Option (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1))
  | none => 0
  | some j => B • EuclideanSpace.single j (1 : ℝ)

private noncomputable def lowerObj (B : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
  TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty 0 (lowerSlope B N) 0

private lemma inner_lowerSlope_none (B : ℝ) {N : ℕ} (y : EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪lowerSlope B N none, y⟫_ℝ = 0 := by
  simp [lowerSlope]

private lemma inner_lowerSlope_some (B : ℝ) {N : ℕ} (j : Fin (N + 1))
    (y : EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪lowerSlope B N (some j), y⟫_ℝ = B * y j := by
  simp [lowerSlope, real_inner_smul_left, EuclideanSpace.inner_single_left]

private lemma norm_lowerSlope_le {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (idx : Option (Fin (N + 1))) :
    ‖lowerSlope B N idx‖ ≤ B := by
  cases idx with
  | none => simpa [lowerSlope] using hB
  | some j =>
    rw [lowerSlope, norm_smul, Real.norm_of_nonneg hB]
    have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    rw [hsingle, mul_one]

private lemma lowerObj_apply_zero (B : ℝ) (N : ℕ) : lowerObj B N 0 = 0 := by
  simpa [lowerObj, lowerSlope] using
    (maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty 0 (lowerSlope B N) 0
      (x := 0) (i := none) (Finset.mem_univ none) (fun idx _ ↦ by simp [lowerSlope])).1

private lemma isMinOn_lowerObj_zero (B : ℝ) (N : ℕ) :
    IsMinOn (lowerObj B N) Set.univ 0 := fun y _ ↦ by
  rw [lowerObj_apply_zero]
  simpa [lowerObj, lowerSlope] using TauCeti.le_maxAffineFun Finset.univ_nonempty 0
    (lowerSlope B N) 0 (Finset.mem_univ (none : Option (Fin (N + 1)))) y

private lemma lipschitzWith_lowerObj {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    LipschitzWith B.toNNReal (lowerObj B N) := by
  have hL : (⟨B, hB⟩ : ℝ≥0) = B.toNNReal := by ext; simp [Real.coe_toNNReal B hB]
  rw [← hL]
  exact TauCeti.lipschitzWith_maxAffineFun (L := ⟨B, hB⟩) Finset.univ_nonempty 0
    (lowerSlope B N) 0 fun idx _ ↦ norm_lowerSlope_le hB idx

private noncomputable def lowerInit (R : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun _ : Fin (N + 1) ↦ R / Real.sqrt ((N : ℝ) + 1)

private lemma norm_lowerInit {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    ‖lowerInit R N - 0‖ = R := by
  rw [sub_zero, EuclideanSpace.norm_eq]
  have hM_pos : 0 < (N : ℝ) + 1 := by positivity
  have hsum : (∑ _i : Fin (N + 1), ‖(lowerInit R N) _i‖ ^ 2) = R ^ 2 := by
    simp only [lowerInit, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hM_pos.le]
    push_cast
    field_simp [hM_pos.ne']
  rw [hsum, Real.sqrt_sq hR]

private noncomputable def maxCoordIdx {N : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1))) :
    Fin (N + 1) :=
  (Finset.exists_max_image Finset.univ (fun j : Fin (N + 1) ↦ z j) Finset.univ_nonempty).choose

private lemma le_maxCoordIdx {N : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1))) (j : Fin (N + 1)) :
    z j ≤ z (maxCoordIdx z) :=
  (Finset.exists_max_image Finset.univ (fun j : Fin (N + 1) ↦ z j)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

private noncomputable def shiftedLowerObj (B : ℝ) (N : ℕ)
    (xStar : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
  TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty 0 (lowerSlope B N) (fun _ ↦ xStar)

private lemma shiftedLowerObj_apply_self (B : ℝ) (N : ℕ)
    (xStar : EuclideanSpace ℝ (Fin (N + 1))) :
    shiftedLowerObj B N xStar xStar = 0 := by
  simpa [shiftedLowerObj, lowerSlope] using
    (maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty 0 (lowerSlope B N)
      (fun _ ↦ xStar) (x := xStar) (i := none) (Finset.mem_univ none)
      (fun idx _ ↦ by simp [lowerSlope])).1

private lemma isMinOn_shiftedLowerObj (B : ℝ) (N : ℕ)
    (xStar : EuclideanSpace ℝ (Fin (N + 1))) :
    IsMinOn (shiftedLowerObj B N xStar) Set.univ xStar := fun y _ ↦ by
  rw [shiftedLowerObj_apply_self]
  simpa [shiftedLowerObj, lowerSlope] using TauCeti.le_maxAffineFun Finset.univ_nonempty 0
    (lowerSlope B N) (fun _ ↦ xStar) (Finset.mem_univ (none : Option (Fin (N + 1)))) y

private lemma lipschitzWith_shiftedLowerObj {B : ℝ} (hB : 0 ≤ B) (N : ℕ)
    (xStar : EuclideanSpace ℝ (Fin (N + 1))) :
    LipschitzWith B.toNNReal (shiftedLowerObj B N xStar) := by
  have hL : (⟨B, hB⟩ : ℝ≥0) = B.toNNReal := by ext; simp [Real.coe_toNNReal B hB]
  rw [← hL]
  exact TauCeti.lipschitzWith_maxAffineFun (L := ⟨B, hB⟩) Finset.univ_nonempty 0
    (lowerSlope B N) (fun _ ↦ xStar) fun idx _ ↦ norm_lowerSlope_le hB idx

private noncomputable def lowerOracle (B : ℝ) (N : ℕ)
    (xStar z : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin (N + 1)) :=
  let y := z - xStar
  if 0 ≤ y (maxCoordIdx y) then B • EuclideanSpace.single (maxCoordIdx y) (1 : ℝ) else 0

private lemma lowerOracle_mem_hilbertSubdiff {B : ℝ} (hB : 0 ≤ B) (N : ℕ)
    (xStar z : EuclideanSpace ℝ (Fin (N + 1))) :
    lowerOracle B N xStar z ∈ hilbertSubdiff (shiftedLowerObj B N xStar) z := by
  set y := z - xStar
  by_cases hy : 0 ≤ y (maxCoordIdx y)
  · set j₀ := maxCoordIdx y
    have hact := maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty 0 (lowerSlope B N)
      (fun _ ↦ xStar) (x := z) (i := some j₀) (Finset.mem_univ (some j₀)) fun idx _ ↦ by
        cases idx with
        | none =>
          simp only [Pi.zero_apply, zero_add, inner_lowerSlope_none, inner_lowerSlope_some]
          exact mul_nonneg hB hy
        | some j =>
          simp only [Pi.zero_apply, zero_add, inner_lowerSlope_some]
          exact mul_le_mul_of_nonneg_left (le_maxCoordIdx y j) hB
    have hmem := mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet
      Finset.univ_nonempty 0 (lowerSlope B N) (fun _ ↦ xStar) hact.2
    change B • EuclideanSpace.single j₀ (1 : ℝ) ∈
      hilbertSubdiff (shiftedLowerObj B N xStar) z at hmem
    rwa [lowerOracle, show z - xStar = y from rfl, ite_eq_left hy]
  · have hact := maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty 0 (lowerSlope B N)
      (fun _ ↦ xStar) (x := z) (i := none) (Finset.mem_univ none) fun idx _ ↦ by
        cases idx with
        | none => simp [lowerSlope]
        | some j =>
          simp only [Pi.zero_apply, zero_add, inner_lowerSlope_none, inner_lowerSlope_some]
          have hj_neg : y j ≤ 0 := (le_maxCoordIdx y j).trans (le_of_not_ge hy)
          exact mul_nonpos_of_nonneg_of_nonpos hB hj_neg
    have hmem := mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet
      Finset.univ_nonempty 0 (lowerSlope B N) (fun _ ↦ xStar) hact.2
    change (0 : EuclideanSpace ℝ (Fin (N + 1))) ∈
      hilbertSubdiff (shiftedLowerObj B N xStar) z at hmem
    rwa [lowerOracle, show z - xStar = y from rfl, ite_eq_right hy]

private lemma sub_init_mem_span_of_linearSpan {N : ℕ} {x₁ : EuclideanSpace ℝ (Fin (N + 1))}
    {oracle : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1))}
    {x : ℕ → EuclideanSpace ℝ (Fin (N + 1))} (hx1 : x 1 = x₁)
    (hspan : ∀ k ∈ Finset.Icc 1 N,
      x (k + 1) - x k ∈ Submodule.span ℝ ((fun i ↦ oracle (x i)) '' Set.Icc 1 k)) :
    ∀ m ≤ N,
      x (m + 1) - x₁ ∈ Submodule.span ℝ ((fun i ↦ oracle (x i)) '' Set.Icc 1 m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [hx1]
  | succ m ih =>
    intro hm
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    have hprev := Submodule.span_mono
      (Set.image_mono (Set.Icc_subset_Icc_right (Nat.le_succ m))) (ih hm_le)
    have hstep := hspan (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hm⟩)
    have hadd : x (m + 2) - x₁ = (x (m + 2) - x (m + 1)) + (x (m + 1) - x₁) := by abel
    rw [hadd]
    exact Submodule.add_mem _ hstep hprev

/-- **Minimax last-iterate lower bound for general linear-span first-order trajectories
(Section 5.1, Eq. (5.1))**: for every horizon `N : ℕ`, `0 ≤ B`, `0 ≤ R`, and every initial
iterate `x₁ : EuclideanSpace ℝ (Fin (N + 1))`, there exist a convex `B`-Lipschitz globally
subdifferentiable objective `f`, a global minimizer `xStar` with `‖x₁ - xStar‖ = R`, and a
first-order subgradient oracle `oracle` (`∀ z, oracle z ∈ hilbertSubdiff f z`) such that **every**
`N`-step sequence `x` starting at `x 1 = x₁` whose increments `x (k + 1) - x k` lie in
`span {oracle (x 1), ..., oracle (x k)}` satisfies
`B * R / √(N + 1) ≤ f (x (N + 1)) - f xStar`. -/
theorem exists_linearSpan_last_iterate_ge_div_sqrt (N : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (x₁ : EuclideanSpace ℝ (Fin (N + 1))) :
    ∃ (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (N + 1)))
      (oracle : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1))),
      ConvexOn ℝ Set.univ f ∧ LipschitzWith B.toNNReal f ∧
        IsSubdifferentiableOn Set.univ f ∧ HasBoundedSubgradOn Set.univ f B ∧
        IsMinOn f Set.univ xStar ∧ ‖x₁ - xStar‖ = R ∧
        (∀ z, oracle z ∈ hilbertSubdiff f z) ∧
        ∀ x : ℕ → EuclideanSpace ℝ (Fin (N + 1)),
          x 1 = x₁ →
          (∀ k ∈ Finset.Icc 1 N,
            x (k + 1) - x k ∈ Submodule.span ℝ ((fun i ↦ oracle (x i)) '' Set.Icc 1 k)) →
          B * R / Real.sqrt ((N : ℝ) + 1) ≤ f (x (N + 1)) - f xStar := by
  let xStar : EuclideanSpace ℝ (Fin (N + 1)) := x₁ - lowerInit R N
  let f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := shiftedLowerObj B N xStar
  let oracle : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1)) :=
    lowerOracle B N xStar
  have hdist : ‖x₁ - xStar‖ = R := by
    rw [show x₁ - xStar = lowerInit R N - 0 by simp [xStar]]
    exact norm_lowerInit hR N
  refine ⟨f, xStar, oracle,
    TauCeti.convexOn_maxAffineFun Finset.univ_nonempty 0 (lowerSlope B N) (fun _ ↦ xStar),
    lipschitzWith_shiftedLowerObj hB N xStar,
    isSubdifferentiableOn_maxAffineFun Finset.univ_nonempty 0 (lowerSlope B N)
      (fun _ ↦ xStar) Set.univ,
    hasBoundedSubgradOn_univ_maxAffineFun Finset.univ_nonempty 0 (lowerSlope B N)
      (fun _ ↦ xStar) hB (fun idx _ ↦ norm_lowerSlope_le hB idx),
    isMinOn_shiftedLowerObj B N xStar, hdist,
    fun z ↦ lowerOracle_mem_hilbertSubdiff hB N xStar z, ?_⟩
  intro x hx1 hspan
  have hmem := sub_init_mem_span_of_linearSpan hx1 hspan N le_rfl
  let s := (Finset.Icc 1 N).image (fun i ↦ maxCoordIdx (x i - xStar))
  have hex : ∃ i₀ : Fin (N + 1), i₀ ∉ s := by
    by_contra hall
    push Not at hall
    have heq : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hcard : s.card ≤ (Finset.Icc 1 N).card := Finset.card_image_le
    rw [heq, Finset.card_univ, Fintype.card_fin, Nat.card_Icc] at hcard
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hcoord_zero : ∀ v ∈ Submodule.span ℝ ((fun i ↦ oracle (x i)) '' Set.Icc 1 N),
      v i₀ = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun w _ ↦ w i₀ = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, rfl⟩
      have hne : i₀ ≠ maxCoordIdx (x i - xStar) := fun heq ↦
        hi₀ (Finset.mem_image.mpr ⟨i, by simpa using hi, heq.symm⟩)
      dsimp only [oracle, lowerOracle]
      split_ifs <;> simp [EuclideanSpace.single, hne]
    · simp
    · intro u v _ _ hu hv; simp [hu, hv]
    · intro a u _ hu; simp [hu]
  have hxN1_coord : (x (N + 1) - x₁) i₀ = 0 := hcoord_zero _ hmem
  have hdiff_coord : (x (N + 1) - xStar) i₀ = R / Real.sqrt ((N : ℝ) + 1) := by
    have hsub : x (N + 1) - xStar = (x (N + 1) - x₁) + lowerInit R N := by
      dsimp only [xStar]; abel
    rw [hsub, PiLp.add_apply, hxN1_coord, zero_add]
    rfl
  have hle := TauCeti.le_maxAffineFun Finset.univ_nonempty 0 (lowerSlope B N) (fun _ ↦ xStar)
    (Finset.mem_univ (some i₀)) (x (N + 1))
  rw [show f (x (N + 1)) - f xStar =
      shiftedLowerObj B N xStar (x (N + 1)) - shiftedLowerObj B N xStar xStar from rfl,
    shiftedLowerObj_apply_self B N xStar, sub_zero]
  simp only [Pi.zero_apply, zero_add, inner_lowerSlope_some, hdiff_coord] at hle
  rwa [← mul_div_assoc] at hle

private noncomputable def blackBoxLinearSpanIter {H : Type*} [Add H] (f : H → ℝ) (oracle : H → H)
    (x₁ : H) (step : (k : ℕ) → (Fin k → H × ℝ × H) → H) : ℕ → H
  | 0 => x₁
  | m + 1 =>
    let z := blackBoxLinearSpanIter f oracle x₁ step m
    z + step (m + 1) (fun i : Fin (m + 1) ↦
      let xi := blackBoxLinearSpanIter f oracle x₁ step i.1
      (xi, f xi, oracle xi))

/-- **Minimax last-iterate lower bound for arbitrary adaptive linear-span black-box first-order
methods (Section 5.1, Eq. (5.1))**: for every horizon `N : ℕ`, `0 ≤ B`, `0 ≤ R`, every initial
iterate `x₁ : EuclideanSpace ℝ (Fin (N + 1))`, and every adaptive black-box update rule
`step : (k : ℕ) → (Fin k → H × ℝ × H) → H` whose displacement at iteration `k ∈ [1, N]` given full
history `(x i, f (x i), g i)_{1 ≤ i ≤ k}` lies in `span {g 1, ..., g k}`, there exist a convex
`B`-Lipschitz globally subdifferentiable objective `f`, a global minimizer `xStar`, and an `N`-step
first-order trajectory `(x, g)` starting at `x 1 = x₁` with `‖x 1 - xStar‖ = R` satisfying
`B * R / √(N + 1) ≤ f (x (N + 1)) - f xStar`. -/
theorem exists_blackBox_linearSpan_last_iterate_ge_div_sqrt (N : ℕ) {B R : ℝ} (hB : 0 ≤ B)
    (hR : 0 ≤ R) (x₁ : EuclideanSpace ℝ (Fin (N + 1)))
    (step : (k : ℕ) →
      (Fin k → EuclideanSpace ℝ (Fin (N + 1)) × ℝ × EuclideanSpace ℝ (Fin (N + 1))) →
      EuclideanSpace ℝ (Fin (N + 1)))
    (hspan : ∀ k ∈ Finset.Icc 1 N, ∀ hist,
      step k hist ∈ Submodule.span ℝ (Set.range (fun i : Fin k ↦ (hist i).2.2))) :
    ∃ (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (N + 1)))
      (x g : ℕ → EuclideanSpace ℝ (Fin (N + 1))),
      ConvexOn ℝ Set.univ f ∧ LipschitzWith B.toNNReal f ∧
        IsSubdifferentiableOn Set.univ f ∧ HasBoundedSubgradOn Set.univ f B ∧
        IsMinOn f Set.univ xStar ∧ x 1 = x₁ ∧ ‖x 1 - xStar‖ = R ∧
        (∀ k ∈ Finset.Icc 1 N, g k ∈ hilbertSubdiff f (x k)) ∧
        (∀ k ∈ Finset.Icc 1 N,
          x (k + 1) = x k +
            step k (fun i : Fin k ↦ (x (i.1 + 1), f (x (i.1 + 1)), g (i.1 + 1)))) ∧
        B * R / Real.sqrt ((N : ℝ) + 1) ≤ f (x (N + 1)) - f xStar := by
  obtain ⟨f, xStar, oracle, hcv, hlip, hsub, hb, hmin, hdist, horacle, hlow⟩ :=
    exists_linearSpan_last_iterate_ge_div_sqrt N hB hR x₁
  let x : ℕ → EuclideanSpace ℝ (Fin (N + 1)) := fun k ↦
    blackBoxLinearSpanIter f oracle x₁ step (k - 1)
  let g : ℕ → EuclideanSpace ℝ (Fin (N + 1)) := fun k ↦ oracle (x k)
  have hx1 : x 1 = x₁ := by simp only [x, Nat.sub_self, blackBoxLinearSpanIter]
  have hx_step : ∀ k ∈ Finset.Icc 1 N,
      x (k + 1) = x k +
        step k (fun i : Fin k ↦ (x (i.1 + 1), f (x (i.1 + 1)), g (i.1 + 1))) := by
    intro k hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simp only [x, g, blackBoxLinearSpanIter, Nat.add_sub_cancel]
  have hx_span : ∀ k ∈ Finset.Icc 1 N,
      x (k + 1) - x k ∈ Submodule.span ℝ ((fun i ↦ oracle (x i)) '' Set.Icc 1 k) := by
    intro k hk
    rw [hx_step k hk, add_sub_cancel_left]
    have hmem := hspan k hk (fun i : Fin k ↦ (x (i.1 + 1), f (x (i.1 + 1)), g (i.1 + 1)))
    have hsub_set : Set.range (fun i : Fin k ↦ oracle (x (i.1 + 1))) ⊆
        (fun i ↦ oracle (x i)) '' Set.Icc 1 k := by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1 + 1, ⟨Nat.succ_pos i.1, i.isLt⟩, rfl⟩
    exact Submodule.span_mono hsub_set hmem
  exact ⟨f, xStar, x, g, hcv, hlip, hsub, hb, hmin, hx1, hx1 ▸ hdist,
    fun k _ ↦ horacle (x k), hx_step, hlow x hx1 hx_span⟩

/-- **Nesterov linear-span lower bound (Section 5.1)**: immediate corollary of
`exists_linearSpan_last_iterate_ge_div_sqrt` matching Nesterov's
`B * R / (2 * (2 + √(N + 1)))` bound cited in Section 5.1 (`subgradient-last-arxiv.tex:577-580`). -/
theorem exists_linearSpan_last_iterate_ge_nesterov (N : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (x₁ : EuclideanSpace ℝ (Fin (N + 1))) :
    ∃ (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (N + 1)))
      (oracle : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1))),
      ConvexOn ℝ Set.univ f ∧ LipschitzWith B.toNNReal f ∧
        IsSubdifferentiableOn Set.univ f ∧ HasBoundedSubgradOn Set.univ f B ∧
        IsMinOn f Set.univ xStar ∧ ‖x₁ - xStar‖ = R ∧
        (∀ z, oracle z ∈ hilbertSubdiff f z) ∧
        ∀ x : ℕ → EuclideanSpace ℝ (Fin (N + 1)),
          x 1 = x₁ →
          (∀ k ∈ Finset.Icc 1 N,
            x (k + 1) - x k ∈ Submodule.span ℝ ((fun i ↦ oracle (x i)) '' Set.Icc 1 k)) →
          B * R / (2 * (2 + Real.sqrt ((N : ℝ) + 1))) ≤ f (x (N + 1)) - f xStar := by
  obtain ⟨f, xStar, oracle, hcv, hlip, hsub, hb, hmin, hdist, horacle, hlow⟩ :=
    exists_linearSpan_last_iterate_ge_div_sqrt N hB hR x₁
  refine ⟨f, xStar, oracle, hcv, hlip, hsub, hb, hmin, hdist, horacle, fun x hx1 hx_span ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hle_den : Real.sqrt ((N : ℝ) + 1) ≤ 2 * (2 + Real.sqrt ((N : ℝ) + 1)) := by linarith
  have hdiv_le : B * R / (2 * (2 + Real.sqrt ((N : ℝ) + 1))) ≤
      B * R / Real.sqrt ((N : ℝ) + 1) :=
    div_le_div_of_nonneg_left (mul_nonneg hB hR) hsqrt_pos hle_den
  exact hdiv_le.trans (hlow x hx1 hx_span)

private noncomputable def projStepIter {H : Type*} [Sub H] [SMul ℝ H] (oracle : H → H) (x₁ : H)
    (α : ℕ → H → ℝ) : ℕ → H
  | 0 => x₁
  | m + 1 =>
    let z := projStepIter oracle x₁ α m
    z - α (m + 1) (oracle z) • oracle z

/-- **Minimax last-iterate lower bound across arbitrary step-size schedules**: for every horizon
`N : ℕ`, `0 ≤ B`, `0 ≤ R`, and every step-size sequence `h : ℕ → ℝ`, there exist a convex
`B`-Lipschitz objective `f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ`, a global minimizer `xStar`, and an
`N`-step unconstrained subgradient trajectory `(x, g)` starting at distance `‖x 1 - xStar‖ = R`
such that `B * R / √(N + 1) ≤ f (x (N + 1)) - f xStar`. -/
theorem exists_last_iterate_ge_div_sqrt (N : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (h : ℕ → ℝ) :
    ∃ (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (N + 1)))
      (x g : ℕ → EuclideanSpace ℝ (Fin (N + 1))),
      ConvexOn ℝ Set.univ f ∧ LipschitzWith B.toNNReal f ∧
        IsSubdifferentiableOn Set.univ f ∧ HasBoundedSubgradOn Set.univ f B ∧
        IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ = R ∧
        IsProjSubgradTraj Set.univ f N h x g ∧
        B * R / Real.sqrt ((N : ℝ) + 1) ≤ f (x (N + 1)) - f xStar := by
  obtain ⟨f, xStar, oracle, hcv, hlip, hsub, hb, hmin, hdist, horacle, hlow⟩ :=
    exists_linearSpan_last_iterate_ge_div_sqrt N hB hR (lowerInit R N)
  let x : ℕ → EuclideanSpace ℝ (Fin (N + 1)) := fun k ↦
    projStepIter oracle (lowerInit R N) (fun m _ ↦ h m) (k - 1)
  let g : ℕ → EuclideanSpace ℝ (Fin (N + 1)) := fun k ↦ oracle (x k)
  have hx1 : x 1 = lowerInit R N := rfl
  have hx_step : ∀ k ∈ Finset.Icc 1 N, x (k + 1) = x k - h k • oracle (x k) := by
    intro k hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simp only [x, projStepIter, Nat.add_sub_cancel]
  have htraj : IsProjSubgradTraj Set.univ f N h x g := by
    refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k _ ↦ horacle (x k), fun k hk ↦ ?_⟩
    rw [projSubgradStep_univ]
    exact hx_step k hk
  have hx_span : ∀ k ∈ Finset.Icc 1 N,
      x (k + 1) - x k ∈ Submodule.span ℝ ((fun i ↦ oracle (x i)) '' Set.Icc 1 k) := by
    intro k hk
    rw [hx_step k hk, sub_sub_cancel_left, ← neg_smul]
    exact Submodule.smul_mem _ (-h k)
      (Submodule.subset_span ⟨k, by simpa using (Finset.mem_Icc.mp hk).1, rfl⟩)
  exact ⟨f, xStar, x, g, hcv, hlip, hsub, hb, hmin, hdist, htraj, hlow x hx1 hx_span⟩

/-- **Exactness of `last_iterate_sub_le_optSubgradStep`**: for every horizon `N : ℕ`, `0 ≤ B`, and
`0 ≤ R`, there exist a convex `B`-Lipschitz objective `f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ`, a
minimizer `xStar`, and an `N`-step trajectory `(x, g)` under `optSubgradStep B R N` with
`‖x 1 - xStar‖ = R` attaining `f (x (N + 1)) - f xStar = B * R / √(N + 1)`. -/
theorem exists_optSubgradStep_tight (N : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∃ (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (N + 1)))
      (x g : ℕ → EuclideanSpace ℝ (Fin (N + 1))),
      ConvexOn ℝ Set.univ f ∧ LipschitzWith B.toNNReal f ∧
        IsSubdifferentiableOn Set.univ f ∧ HasBoundedSubgradOn Set.univ f B ∧
        IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ = R ∧
        IsProjSubgradTraj Set.univ f N (optSubgradStep B R N) x g ∧
        f (x (N + 1)) - f xStar = B * R / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨f, xStar, x, g, hcv, hlip, hsub, hb, hmin, hdist, htraj, hge⟩ :=
    exists_last_iterate_ge_div_sqrt N hB hR (optSubgradStep B R N)
  have hle := last_iterate_sub_le_optSubgradStep isClosed_univ convex_univ hsub hb
    (mem_univ xStar) htraj hdist.le
  exact ⟨f, xStar, x, g, hcv, hlip, hsub, hb, hmin, hdist, htraj, le_antisymm hle hge⟩

/-- **Minimax last-iterate lower bound across arbitrary normalized step-length schedules**: for
every horizon `N : ℕ`, `0 ≤ B`, `0 ≤ R`, and every step-length sequence `t : ℕ → ℝ`, there exist a
convex `B`-Lipschitz objective `f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ`, a global minimizer
`xStar`, and an `N`-step normalized subgradient trajectory `(x, g)` starting at distance
`‖x 1 - xStar‖ = R` such that `B * R / √(N + 1) ≤ f (x (N + 1)) - f xStar`. -/
theorem exists_norm_last_iterate_ge_div_sqrt (N : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (t : ℕ → ℝ) :
    ∃ (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (N + 1)))
      (x g : ℕ → EuclideanSpace ℝ (Fin (N + 1))),
      ConvexOn ℝ Set.univ f ∧ LipschitzWith B.toNNReal f ∧
        IsSubdifferentiableOn Set.univ f ∧ HasBoundedSubgradOn Set.univ f B ∧
        IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ = R ∧
        IsProjNormSubgradTraj Set.univ f N t x g ∧
        B * R / Real.sqrt ((N : ℝ) + 1) ≤ f (x (N + 1)) - f xStar := by
  obtain ⟨f, xStar, oracle, hcv, hlip, hsub, hb, hmin, hdist, horacle, hlow⟩ :=
    exists_linearSpan_last_iterate_ge_div_sqrt N hB hR (lowerInit R N)
  let x : ℕ → EuclideanSpace ℝ (Fin (N + 1)) := fun k ↦
    projStepIter oracle (lowerInit R N) (fun m gk ↦ t m / ‖gk‖) (k - 1)
  let g : ℕ → EuclideanSpace ℝ (Fin (N + 1)) := fun k ↦ oracle (x k)
  have hx1 : x 1 = lowerInit R N := rfl
  have hx_step : ∀ k ∈ Finset.Icc 1 N,
      x (k + 1) = x k - (t k / ‖oracle (x k)‖) • oracle (x k) := by
    intro k hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simp only [x, projStepIter, Nat.add_sub_cancel]
  have htraj : IsProjNormSubgradTraj Set.univ f N t x g := by
    refine isProjNormSubgradTraj_iff.mpr ⟨mem_univ _, fun k _ ↦ horacle (x k), fun k hk ↦ ?_⟩
    rw [projNormSubgradStep_univ]
    exact hx_step k hk
  have hx_span : ∀ k ∈ Finset.Icc 1 N,
      x (k + 1) - x k ∈ Submodule.span ℝ ((fun i ↦ oracle (x i)) '' Set.Icc 1 k) := by
    intro k hk
    rw [hx_step k hk, sub_sub_cancel_left, ← neg_smul]
    exact Submodule.smul_mem _ (-(t k / ‖oracle (x k)‖))
      (Submodule.subset_span ⟨k, by simpa using (Finset.mem_Icc.mp hk).1, rfl⟩)
  exact ⟨f, xStar, x, g, hcv, hlip, hsub, hb, hmin, hdist, htraj, hlow x hx1 hx_span⟩

/-- **Exactness of `last_iterate_sub_le_optSubgradLength`**: for every horizon `N : ℕ`, `0 ≤ B`, and
`0 ≤ R`, there exist a convex `B`-Lipschitz objective `f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ`, a
minimizer `xStar`, and an `N`-step normalized trajectory `(x, g)` under `optSubgradLength R N` with
`‖x 1 - xStar‖ = R` attaining `f (x (N + 1)) - f xStar = B * R / √(N + 1)`. -/
theorem exists_optSubgradLength_tight (N : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∃ (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (N + 1)))
      (x g : ℕ → EuclideanSpace ℝ (Fin (N + 1))),
      ConvexOn ℝ Set.univ f ∧ LipschitzWith B.toNNReal f ∧
        IsSubdifferentiableOn Set.univ f ∧ HasBoundedSubgradOn Set.univ f B ∧
        IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ = R ∧
        IsProjNormSubgradTraj Set.univ f N (optSubgradLength R N) x g ∧
        f (x (N + 1)) - f xStar = B * R / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨f, xStar, x, g, hcv, hlip, hsub, hb, hmin, hdist, htraj, hge⟩ :=
    exists_norm_last_iterate_ge_div_sqrt N hB hR (optSubgradLength R N)
  have hle := last_iterate_sub_le_optSubgradLength isClosed_univ convex_univ hsub hb
    (mem_univ xStar) htraj hdist.le
  exact ⟨f, xStar, x, g, hcv, hlip, hsub, hb, hmin, hdist, htraj, le_antisymm hle hge⟩

end MinimaxLowerBound

/-! ### 5. Active multi-step `[Nontrivial H]` witnesses -/

section Witnesses

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have h1 := abs_nonneg (a - b)
  have h2 := le_abs_self (a - b)
  have h3 := neg_abs_le (a - b)
  rw [abs_le]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [max_eq_right, max_eq_left, ha, hb] <;> refine ⟨by linarith, by linarith⟩

private lemma exists_active_relu_traj_data {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (X : Set H) (f : H → ℝ) (x g : ℕ → H),
      X ≠ Set.univ ∧ IsClosed X ∧ Convex ℝ X ∧
        IsSubdifferentiableOn X f ∧ HasBoundedSubgradOn X f 1 ∧
        (0 : H) ∈ X ∧ IsMinOn f X (0 : H) ∧ ‖x 1 - (0 : H)‖ ≤ 1 ∧
        IsProjSubgradTraj X f 2 (optSubgradStep 1 1 2) x g ∧
        IsProjNormSubgradTraj X f 2 (optSubgradLength 1 2) x g ∧
        x 2 ≠ x 1 ∧ x 3 ≠ x 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  set u : H := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  set X : Set H := Metric.closedBall (0 : H) 1
  have hX_ne : X ≠ Set.univ := fun heq ↦ by
    have h2 : (2 : ℝ) • u ∈ X := heq ▸ mem_univ _
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm] at h2; norm_num at h2
  have hsmul_mem : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c • u ∈ X := fun c hc0 hc1 ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc0, hu_norm,
      mul_one]
    exact hc1
  set f : H → ℝ := fun z ↦ max 0 ⟪u, z⟫_ℝ
  have hsub : IsSubdifferentiableOn X f := by
    rw [isSubdifferentiableOn_iff]
    intro z _
    rcases le_or_gt 0 ⟪u, z⟫_ℝ with hge | hlt
    · refine ⟨u, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
      dsimp only [f]
      rw [max_eq_right hge, inner_sub_right]
      linarith [le_max_right 0 ⟪u, y⟫_ℝ]
    · refine ⟨0, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
      dsimp only [f]
      rw [max_eq_left hlt.le, inner_zero_left, add_zero]
      exact le_max_left 0 ⟪u, y⟫_ℝ
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (abs_max_zero_sub_le ⟪u, z₁⟫_ℝ ⟪u, z₂⟫_ℝ).trans
      (by rw [← inner_sub_right]; simpa [hu_norm] using abs_real_inner_le_norm u (z₁ - z₂))
  have hb : HasBoundedSubgradOn X f 1 := by
    simpa using hasBoundedSubgradOn_of_lipschitzWith hlip X
  have h0_mem : (0 : H) ∈ X := by simp [X]
  have hmin : IsMinOn f X (0 : H) := isMinOn_iff.mpr fun y _ ↦ by
    dsimp only [f]
    rw [inner_zero_right, max_self]
    exact le_max_left 0 ⟪u, y⟫_ℝ
  set h₁ : ℝ := optSubgradStep 1 1 2 1
  set h₂ : ℝ := optSubgradStep 1 1 2 2
  have hh₁_pos : 0 < h₁ := optSubgradStep_pos zero_lt_one zero_lt_one (by omega)
  have hh₂_pos : 0 < h₂ := optSubgradStep_pos zero_lt_one zero_lt_one (by omega)
  have hsum_lt_one : h₁ + h₂ < 1 := by
    dsimp only [h₁, h₂]
    rw [optSubgradStep_def, optSubgradStep_def]
    push_cast
    have hsqrt_gt : (3 : ℝ) < Real.sqrt (((2 : ℝ) + 1) ^ 3) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (((2 : ℝ) + 1) ^ 3) := by linarith
    have hrew : 1 * (2 + 1 - 1) / (1 * Real.sqrt ((2 + 1) ^ 3)) +
        1 * (2 + 1 - 2) / (1 * Real.sqrt ((2 + 1) ^ 3)) =
        3 / Real.sqrt (((2 : ℝ) + 1) ^ 3) := by
      field_simp [hsqrt_pos.ne']
      ring
    rw [hrew, div_lt_one hsqrt_pos]
    exact hsqrt_gt
  let x : ℕ → H := fun k ↦
    if k ≤ 1 then u else if k = 2 then (1 - h₁) • u else (1 - h₁ - h₂) • u
  let g : ℕ → H := fun _ ↦ u
  have hx1_mem : x 1 ∈ X := by simpa [x] using hsmul_mem 1 zero_le_one le_rfl
  have hx2_mem : (1 - h₁) • u ∈ X := hsmul_mem (1 - h₁) (by linarith) (by linarith)
  have hx3_mem : (1 - h₁ - h₂) • u ∈ X := hsmul_mem (1 - h₁ - h₂) (by linarith) (by linarith)
  have hu_mem_of_nonneg : ∀ c : ℝ, 0 ≤ c → u ∈ hilbertSubdiff f (c • u) := fun c hc ↦ by
    rw [mem_hilbertSubdiff_iff]
    intro y
    dsimp only [f]
    have hcu : 0 ≤ ⟪u, c • u⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; nlinarith
    rw [max_eq_right hcu, inner_sub_right]
    linarith [le_max_right 0 ⟪u, y⟫_ℝ]
  have hg_mem : ∀ k ∈ Finset.Icc 1 2, g k ∈ hilbertSubdiff f (x k) := fun k hk ↦ by
    have hk_cases : k = 1 ∨ k = 2 := by have := Finset.mem_Icc.mp hk; omega
    rcases hk_cases with rfl | rfl
    · simpa [x, g] using hu_mem_of_nonneg 1 zero_le_one
    · simpa [x, g] using hu_mem_of_nonneg (1 - h₁) (by linarith)
  have hstep_traj : IsProjSubgradTraj X f 2 (optSubgradStep 1 1 2) x g := by
    rw [isProjSubgradTraj_iff]
    refine ⟨hx1_mem, hg_mem, fun k hk ↦ ?_⟩
    have hk_cases : k = 1 ∨ k = 2 := by have := Finset.mem_Icc.mp hk; omega
    rcases hk_cases with rfl | rfl
    · simp only [x, show ¬(2 ≤ 1) by omega, ↓reduceIte, le_rfl, g, projSubgradStep_def, h₁,
        show u - h₁ • u = (1 - h₁) • u by module, metricProj_eq_self hx2_mem]
    · simp only [x, show ¬(3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega,
        show ¬(2 ≤ 1) by omega, ↓reduceIte, g, projSubgradStep_def, h₁, h₂,
        show (1 - h₁) • u - h₂ • u = (1 - h₁ - h₂) • u by module, metricProj_eq_self hx3_mem]
  have hlen_traj : IsProjNormSubgradTraj X f 2 (optSubgradLength 1 2) x g := by
    rw [isProjNormSubgradTraj_iff]
    refine ⟨hx1_mem, hg_mem, fun k hk ↦ ?_⟩
    have hlen_eq : optSubgradLength 1 2 k / ‖g k‖ = optSubgradStep 1 1 2 k := by
      rw [optSubgradStep_eq_div_B, show ‖g k‖ = 1 by exact hu_norm]
    have hk_cases : k = 1 ∨ k = 2 := by have := Finset.mem_Icc.mp hk; omega
    rcases hk_cases with rfl | rfl
    · simp only [x, show ¬(2 ≤ 1) by omega, ↓reduceIte, le_rfl, projNormSubgradStep_def, hlen_eq,
        g, h₁, show u - h₁ • u = (1 - h₁) • u by module, metricProj_eq_self hx2_mem]
    · simp only [x, show ¬(3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega,
        show ¬(2 ≤ 1) by omega, ↓reduceIte, projNormSubgradStep_def, hlen_eq, g, h₁, h₂,
        show (1 - h₁) • u - h₂ • u = (1 - h₁ - h₂) • u by module, metricProj_eq_self hx3_mem]
  have hx2_ne : x 2 ≠ x 1 := fun heq ↦ by
    have hdiff : ‖x 2 - x 1‖ = h₁ := by
      rw [show x 2 - x 1 = (-h₁) • u by
        simp only [x, show ¬(2 ≤ 1) by omega, ↓reduceIte, le_rfl]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh₁_pos, hu_norm, mul_one]
    rw [heq, sub_self, norm_zero] at hdiff
    linarith
  have hx3_ne : x 3 ≠ x 2 := fun heq ↦ by
    have hdiff : ‖x 3 - x 2‖ = h₂ := by
      rw [show x 3 - x 2 = (-h₂) • u by
        simp only [x, show ¬(3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega,
          show ¬(2 ≤ 1) by omega, ↓reduceIte]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh₂_pos, hu_norm, mul_one]
    rw [heq, sub_self, norm_zero] at hdiff
    linarith
  refine ⟨X, f, x, g, hX_ne, Metric.isClosed_closedBall, convex_closedBall 0 1, hsub, hb, h0_mem,
    hmin, ?_, hstep_traj, hlen_traj, hx2_ne, hx3_ne⟩
  simp [x, hu_norm]

/-- `[Nontrivial H]` non-vacuity witness for `last_iterate_sub_le_optSubgradStep`: active 2-step
trajectory (`x 2 ≠ x 1` and `x 3 ≠ x 2`) on a proper closed convex set `X ≠ Set.univ` satisfying all
hypotheses with minimizer `xStar ∈ X`. -/
theorem exists_optSubgradStep_traj_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (X : Set H) (f : H → ℝ) (xStar : H) (x g : ℕ → H),
      X ≠ Set.univ ∧ IsClosed X ∧ Convex ℝ X ∧ IsSubdifferentiableOn X f ∧
        HasBoundedSubgradOn X f 1 ∧ xStar ∈ X ∧ IsMinOn f X xStar ∧ ‖x 1 - xStar‖ ≤ 1 ∧
        IsProjSubgradTraj X f 2 (optSubgradStep 1 1 2) x g ∧
        x 2 ≠ x 1 ∧ x 3 ≠ x 2 := by
  obtain ⟨X, f, x, g, hne, hcl, hcv, hsub, hb, h0, hmin, hR, hstep, _, hx2, hx3⟩ :=
    exists_active_relu_traj_data (H := H)
  exact ⟨X, f, 0, x, g, hne, hcl, hcv, hsub, hb, h0, hmin, hR, hstep, hx2, hx3⟩

/-- `[Nontrivial H]` non-vacuity witness for `last_iterate_sub_le_optSubgradLength`: active 2-step
normalized trajectory (`x 2 ≠ x 1` and `x 3 ≠ x 2`) on a proper closed convex set `X ≠ Set.univ`
satisfying all hypotheses with minimizer `xStar ∈ X`. -/
theorem exists_optSubgradLength_traj_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (X : Set H) (f : H → ℝ) (xStar : H) (x g : ℕ → H),
      X ≠ Set.univ ∧ IsClosed X ∧ Convex ℝ X ∧ IsSubdifferentiableOn X f ∧
        HasBoundedSubgradOn X f 1 ∧ xStar ∈ X ∧ IsMinOn f X xStar ∧ ‖x 1 - xStar‖ ≤ 1 ∧
        IsProjNormSubgradTraj X f 2 (optSubgradLength 1 2) x g ∧
        x 2 ≠ x 1 ∧ x 3 ≠ x 2 := by
  obtain ⟨X, f, x, g, hne, hcl, hcv, hsub, hb, h0, hmin, hR, _, hlen, hx2, hx3⟩ :=
    exists_active_relu_traj_data (H := H)
  exact ⟨X, f, 0, x, g, hne, hcl, hcv, hsub, hb, h0, hmin, hR, hlen, hx2, hx3⟩

end Witnesses

end Papers.arxiv_2307_11134
