module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import Papers.arxiv_2304_00488.CriticalPoints
public import Papers.arxiv_2304_00488.ConstrainedMin
public import Papers.arxiv_2304_00488.SaddleAlgorithm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Limiting Saddle-to-Saddle Process, Key Equation Uniqueness, and 2D Example

This module formalizes the limiting piecewise-constant process `s2sProcess`, its satisfaction of
the key subdifferential inclusion `eq:key_equation` and properties `(K1)`–`(K4)`, uniqueness of
piecewise-constant solutions (`Sections/intuition.tex`), and the Section 2.1 2-dimensional example
from Scott Pesme and Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks*
(`arXiv:2304.00488v1`):

- Limiting process `s2sStepAt`, `s2sProcess`, `s2sProcess_apply_Ico`, `s2sProcess_apply_ge`.
- Satisfaction of `eq:key_equation` (`s2sProcess_satisfies_key_equation`) and `(K1)`–`(K4)`
  (`s2sProcess_satisfies_K1_K4`).
- Uniqueness among right-locally constant (`unique_rightLocallyConst_key_equation`) and
  piecewise-constant solutions (`unique_piecewiseConst_key_equation`,
  `unique_piecewiseConst_Ioo_key_equation`).
- Repaired Section 2.1 2-dimensional example (`example2dMatrix`, `s2sState_example2d`) together with
  the non-PSD counterexample `erratum_2d_example_not_psd`.

## Formalization Notes

In `Sections/intuition.tex` (Section 2.1, `arXiv:2304.00488v1`), the illustrative matrix is
printed with `Xᵀ X = ((1, 0.2), (0.2, -0.2))`, whose `(2, 2)` entry `-0.2` is negative so no real
matrix `X` satisfies this identity (`erratum_2d_example_not_psd`). Replacing the `(2, 2)` entry
by `0.1` yields the stated saddle trajectory `β₀ = (0, 0)`, `β₁ = (0.2, 0)`, `β₂ = (0, 1.6)`,
`β₃ = (-0.2, 2)` (`s2sState_example2d`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00488

open Filter Finset Matrix Metric Set Topology Real MeasureTheory
open scoped BigOperators InnerProductSpace

/-! ### 1. Limiting Process `s2sProcess` and Key Subdifferential Equation (`eq:key_equation`) -/

/-- Step index `k` active at time `t` for `s2sProcess`. -/
noncomputable def s2sStepAt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ k < s2sNumSteps X y, t < (s2sState X y (k + 1)).t
    then Nat.find h else s2sNumSteps X y

/-- Definitional equality for `s2sStepAt`. -/
theorem s2sStepAt_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    s2sStepAt X y t =
      by classical exact if h : ∃ k < s2sNumSteps X y, t < (s2sState X y (k + 1)).t
        then Nat.find h else s2sNumSteps X y :=
  rfl

/-- Piecewise-constant right-continuous limiting process `β̃°_t` constructed by Algorithm 1. -/
noncomputable def s2sProcess {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (s2sState X y (s2sStepAt X y t)).β

/-- Definitional equality for `s2sProcess`. -/
theorem s2sProcess_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    s2sProcess X y t = (s2sState X y (s2sStepAt X y t)).β :=
  rfl

private lemma s2sState_t_mono {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    Monotone (fun k ↦ (s2sState X y k).t) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hgrad : quadGrad X y (s2sState X y k).β = 0
  · rw [s2sState_succ]; simp [hgrad]
  · exact (s2sState_step_strictMono hgp y hgrad).2.1.le

/-- On `[t_k, t_{k+1})` for `k < p`, `s2sProcess X y t = β_k`. -/
theorem s2sProcess_apply_Ico {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hk : k < s2sNumSteps X y) {t : ℝ}
    (ht : t ∈ Ico (s2sState X y k).t (s2sState X y (k + 1)).t) :
    s2sProcess X y t = (s2sState X y k).β := by
  classical
  have hex : ∃ j < s2sNumSteps X y, t < (s2sState X y (j + 1)).t := ⟨k, hk, ht.2⟩
  have hstep : s2sStepAt X y t = k := by
    rw [s2sStepAt, dite_eq_left hex]
    refine le_antisymm (Nat.find_le ⟨hk, ht.2⟩) ((Nat.le_find_iff hex k).2 fun j hj ↦ ?_)
    rintro ⟨_, hj_lt⟩
    have hle : (s2sState X y (j + 1)).t ≤ (s2sState X y k).t :=
      s2sState_t_mono hgp y (Nat.succ_le_of_lt hj)
    linarith [ht.1]
  rw [s2sProcess_def, hstep]

/-- For `t ≥ t_p`, `s2sProcess X y t = β_p`. -/
theorem s2sProcess_apply_ge {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : (s2sState X y (s2sNumSteps X y)).t ≤ t) :
    s2sProcess X y t = (s2sState X y (s2sNumSteps X y)).β := by
  classical
  have hno : ¬ ∃ k < s2sNumSteps X y, t < (s2sState X y (k + 1)).t := by
    rintro ⟨k, hk, hlt⟩
    have hle : (s2sState X y (k + 1)).t ≤ (s2sState X y (s2sNumSteps X y)).t :=
      s2sState_t_mono hgp y (Nat.succ_le_of_lt hk)
    linarith
  have hstep : s2sStepAt X y t = s2sNumSteps X y := by
    rw [s2sStepAt, dite_eq_right hno]
  rw [s2sProcess_def, hstep]

private lemma s2sStepAt_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    s2sStepAt X y t ≤ s2sNumSteps X y := by
  classical
  dsimp [s2sStepAt]
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

private lemma s2sStepAt_t_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    (s2sState X y (s2sStepAt X y t)).t ≤ t := by
  classical
  set p := s2sNumSteps X y
  set m := s2sStepAt X y t
  by_cases hm0 : m = 0
  · simpa [hm0] using ht
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hex : ∃ k < p, t < (s2sState X y (k + 1)).t
    · have hm_eq : m = Nat.find hex := by dsimp [m, s2sStepAt]; rw [dite_eq_left hex]
      have hm_lt_p : m < p := hm_eq ▸ (Nat.find_spec hex).1
      have hnot : ¬ (m - 1 < p ∧ t < (s2sState X y (m - 1 + 1)).t) :=
        Nat.find_min hex (hm_eq ▸ Nat.sub_lt hm_pos zero_lt_one)
      push Not at hnot
      have h2 := hnot (by omega)
      rwa [Nat.sub_add_cancel hm_pos] at h2
    · have hm_eq : m = p := by dsimp [m, s2sStepAt]; rw [dite_eq_right hex]
      have hp_pos : 0 < p := hm_eq ▸ hm_pos
      have hnot : ¬ (p - 1 < p ∧ t < (s2sState X y (p - 1 + 1)).t) :=
        fun ⟨h1, h2⟩ ↦ hex ⟨p - 1, h1, h2⟩
      push Not at hnot
      have h2 := hnot (Nat.sub_lt hp_pos zero_lt_one)
      rw [Nat.sub_add_cancel hp_pos] at h2
      rwa [hm_eq]

private lemma s2sStepAt_lt_next {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (hlt : s2sStepAt X y t < s2sNumSteps X y) :
    t < (s2sState X y (s2sStepAt X y t + 1)).t := by
  classical
  have hex : ∃ k < s2sNumSteps X y, t < (s2sState X y (k + 1)).t := by
    by_contra hno
    have hmeq : s2sStepAt X y t = s2sNumSteps X y := by
      dsimp [s2sStepAt]; rw [dite_eq_right hno]
    omega
  have hm_eq : s2sStepAt X y t = Nat.find hex := by
    dsimp [s2sStepAt]; rw [dite_eq_left hex]
  exact hm_eq ▸ (Nat.find_spec hex).2

private lemma s2sState_s_succ {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hk : k < s2sNumSteps X y) :
    (s2sState X y (k + 1)).s =
      (s2sState X y k).s -
        ((s2sState X y (k + 1)).t - (s2sState X y k).t) • quadGrad X y (s2sState X y k).β := by
  have hgrad_k : quadGrad X y (s2sState X y k).β ≠ 0 :=
    ((s2s_terminates_and_props hgp y).2.2.1 k hk).1
  have hsucc := s2sState_succ X y k
  dsimp only at hsucc
  rw [ite_eq_right hgrad_k] at hsucc
  rw [hsucc]
  simp [add_sub_cancel_left]

private lemma s2sState_s_eq_neg_sum {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hk : k ≤ s2sNumSteps X y) :
    (s2sState X y k).s =
      -∑ j ∈ Finset.range k,
        ((s2sState X y (j + 1)).t - (s2sState X y j).t) • quadGrad X y (s2sState X y j).β := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [s2sState_s_succ hgp y hk, ih (Nat.le_of_succ_le hk), Finset.sum_range_succ, neg_add,
      sub_eq_add_neg]

private lemma intervalIntegrable_of_const_on_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) {a b : ℝ} (hab : a ≤ b) (c : E)
    (h : ∀ u ∈ Ioo a b, f u = c) :
    IntervalIntegrable f volume a b ∧ ∫ u in a..b, f u = (b - a) • c := by
  have hcongr : EqOn (fun _ : ℝ ↦ c) f (uIoo a b) := fun u hu ↦ by
    rw [uIoo_of_le hab] at hu; exact (h u hu).symm
  have hint : IntervalIntegrable f volume a b :=
    (intervalIntegrable_const (c := c)).congr_uIoo hcongr
  have heq : ∫ u in a..b, f u = (b - a) • c := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab (fun u hu ↦ h u hu),
      intervalIntegral.integral_const]
  exact ⟨hint, heq⟩

private lemma mem_subdifferential_l1Norm_of_signs {d : ℕ} {s β : EuclideanSpace ℝ (Fin d)}
    (hIcc : ∀ j : Fin d, s j ∈ Icc (-1 : ℝ) 1) (hpos : ∀ j : Fin d, 0 < β j → s j = 1)
    (hneg : ∀ j : Fin d, β j < 0 → s j = -1) :
    s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) β := by
  rw [subdifferential_l1Norm_iff]
  intro j
  refine ⟨hIcc j, hpos j, hneg j, ?_, ?_, ?_⟩
  · intro h1; by_contra hlt; push Not at hlt; linarith [hneg j hlt, h1]
  · intro hm1; by_contra hgt; push Not at hgt; linarith [hpos j hgt, hm1]
  · intro hoo
    rcases lt_trichotomy (β j) 0 with hlt | heq | hgt
    · linarith [hneg j hlt, hoo.1]
    · exact heq
    · linarith [hpos j hgt, hoo.2]

/-- **Key equation (`eq:key_equation`)**: for all `t ≥ 0`, the process `s2sProcess X y`
satisfies `-∫ u in (0 : ℝ)..t, quadGrad X y (s2sProcess X y u) ∈ ∂‖s2sProcess X y t‖₁`. -/
theorem s2sProcess_satisfies_key_equation {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    (-∫ u in (0 : ℝ)..t, quadGrad X y (s2sProcess X y u)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (s2sProcess X y t) := by
  classical
  set p := s2sNumSteps X y
  set m := s2sStepAt X y t
  have hm_le : m ≤ p := s2sStepAt_le X y t
  have htm_le : (s2sState X y m).t ≤ t := s2sStepAt_t_le X y ht
  have h_sub_int : ∀ j < m,
      IntervalIntegrable (fun u ↦ quadGrad X y (s2sProcess X y u)) volume
        (s2sState X y j).t (s2sState X y (j + 1)).t ∧
      ∫ u in (s2sState X y j).t..(s2sState X y (j + 1)).t, quadGrad X y (s2sProcess X y u) =
        ((s2sState X y (j + 1)).t - (s2sState X y j).t) •
          quadGrad X y (s2sState X y j).β := fun j hj ↦ by
    refine intervalIntegrable_of_const_on_Ioo (fun u ↦ quadGrad X y (s2sProcess X y u))
      (s2sState_t_mono hgp y (Nat.le_succ j)) (quadGrad X y (s2sState X y j).β) ?_
    intro u hu
    rw [s2sProcess_apply_Ico hgp y (hj.trans_le hm_le) ⟨hu.1.le, hu.2⟩]
  have h_tail_int :
      IntervalIntegrable (fun u ↦ quadGrad X y (s2sProcess X y u)) volume
        (s2sState X y m).t t ∧
      ∫ u in (s2sState X y m).t..t, quadGrad X y (s2sProcess X y u) =
        (t - (s2sState X y m).t) • quadGrad X y (s2sState X y m).β := by
    refine intervalIntegrable_of_const_on_Ioo (fun u ↦ quadGrad X y (s2sProcess X y u))
      htm_le (quadGrad X y (s2sState X y m).β) ?_
    intro u hu
    by_cases hmp : m = p
    · have hle_u : (s2sState X y (s2sNumSteps X y)).t ≤ u := by
        change (s2sState X y p).t ≤ u; rw [← hmp]; exact hu.1.le
      rw [hmp, s2sProcess_apply_ge hgp y hle_u]
    · have hmlt : m < p := lt_of_le_of_ne hm_le hmp
      rw [s2sProcess_apply_Ico hgp y hmlt ⟨hu.1.le, hu.2.trans (s2sStepAt_lt_next X y hmlt)⟩]
  have hint_0_m : IntervalIntegrable (fun u ↦ quadGrad X y (s2sProcess X y u)) volume
      (s2sState X y 0).t (s2sState X y m).t :=
    IntervalIntegrable.trans_iterate fun j hj ↦ (h_sub_int j hj).1
  have hsum_0_m :
      ∫ u in (0 : ℝ)..(s2sState X y m).t, quadGrad X y (s2sProcess X y u) =
        ∑ j ∈ Finset.range m,
          ((s2sState X y (j + 1)).t - (s2sState X y j).t) • quadGrad X y (s2sState X y j).β := by
    have hs0 : (s2sState X y 0).t = 0 := rfl
    rw [← hs0, ← intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ (h_sub_int j hj).1]
    exact Finset.sum_congr rfl fun j hj ↦ (h_sub_int j (Finset.mem_range.1 hj)).2
  have htot :
      ∫ u in (0 : ℝ)..t, quadGrad X y (s2sProcess X y u) =
        (∑ j ∈ Finset.range m,
          ((s2sState X y (j + 1)).t - (s2sState X y j).t) • quadGrad X y (s2sState X y j).β) +
          (t - (s2sState X y m).t) • quadGrad X y (s2sState X y m).β := by
    have hs0 : (s2sState X y 0).t = 0 := rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (hs0 ▸ hint_0_m) h_tail_int.1,
      hsum_0_m, h_tail_int.2]
  have hs_formula :
      -∫ u in (0 : ℝ)..t, quadGrad X y (s2sProcess X y u) =
        (s2sState X y m).s - (t - (s2sState X y m).t) • quadGrad X y (s2sState X y m).β := by
    rw [htot, neg_add, ← s2sState_s_eq_neg_sum hgp y hm_le, ← sub_eq_add_neg]
  rw [s2sProcess_def, hs_formula]
  have inv_m := s2sState_invariants hgp y m
  have hkkt := ((isMinOn_algConstraintSet_iff_kkt X y (s2sState X y m).s
    (s2sState X y m).β).1 ⟨inv_m.2.2.2.2.2.1, inv_m.2.2.2.2.2.2.1⟩).2
  by_cases hgrad_m : quadGrad X y (s2sState X y m).β = 0
  · rw [hgrad_m, smul_zero, sub_zero]; exact inv_m.2.2.2.2.2.2.2.1
  · have hmlt : m < p := lt_of_le_of_ne hm_le fun hmeq ↦
      hgrad_m (hmeq ▸ (s2s_terminates_and_props hgp y).2.1)
    have hsucc := s2sState_succ X y m
    dsimp only at hsucc
    rw [ite_eq_right hgrad_m] at hsucc
    have hΔ_eq : (s2sState X y (m + 1)).t - (s2sState X y m).t =
        stepGap X y (s2sState X y m).β (s2sState X y m).s := by
      rw [hsucc]; simp [add_sub_cancel_left]
    have hδ_le : t - (s2sState X y m).t ≤ stepGap X y (s2sState X y m).β (s2sState X y m).s := by
      linarith [s2sStepAt_lt_next X y hmlt]
    have hIcc := sub_step_mem_Icc_of_le_stepGap inv_m.2.2.1 (sub_nonneg.2 htm_le) hδ_le
    refine mem_subdifferential_l1Norm_of_signs hIcc (fun j hb ↦ ?_) (fun j hb ↦ ?_)
    · have hg0 := (hkkt j).2.2 hb.ne'
      have hs1 : (s2sState X y m).s j = 1 :=
        ((subdifferential_l1Norm_iff _ _).1 inv_m.2.2.2.2.2.2.2.1 j).2.1 hb
      change (s2sState X y m).s j - (t - (s2sState X y m).t) * quadGrad X y (s2sState X y m).β j = 1
      rw [hg0, mul_zero, sub_zero, hs1]
    · have hg0 := (hkkt j).2.2 hb.ne
      have hsm1 : (s2sState X y m).s j = -1 :=
        ((subdifferential_l1Norm_iff _ _).1 inv_m.2.2.2.2.2.2.2.1 j).2.2.1 hb
      change (s2sState X y m).s j -
        (t - (s2sState X y m).t) * quadGrad X y (s2sState X y m).β j = -1
      rw [hg0, mul_zero, sub_zero, hsm1]

/-- Properties `(K1)`–`(K4)` of `Sections/intuition.tex` for `s2sProcess X y`. -/
theorem s2sProcess_satisfies_K1_K4 {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    let s_t := -∫ u in (0 : ℝ)..t, quadGrad X y (s2sProcess X y u)
    ∀ i : Fin d,
      s_t i ∈ Icc (-1 : ℝ) 1 ∧
        (s_t i = 1 → 0 ≤ s2sProcess X y t i) ∧
        (s_t i = -1 → s2sProcess X y t i ≤ 0) ∧
        (s_t i ∈ Ioo (-1 : ℝ) 1 → s2sProcess X y t i = 0) ∧
        (0 < s2sProcess X y t i → s_t i = 1) ∧
        (s2sProcess X y t i < 0 → s_t i = -1) := by
  intro s_t i
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    (subdifferential_l1Norm_iff s_t (s2sProcess X y t)).1
      (s2sProcess_satisfies_key_equation hgp y ht) i
  exact ⟨h1, h4, h5, h6, h2, h3⟩

/-! ### 2. Uniqueness of Piecewise-Constant Solutions of `eq:key_equation` -/

private lemma kkt_of_right_const_key_equation {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ → EuclideanSpace ℝ (Fin d)}
    {t T : ℝ} (ht_nn : 0 ≤ t) (ht_lt : t < T)
    (hint : IntervalIntegrable (fun u ↦ quadGrad X y (β u)) volume 0 T)
    (hconst : ∃ δ > 0, ∀ t' ∈ Ico t (t + δ), β t' = β t)
    (hkey : ∀ t' ∈ Ico 0 T,
      (-∫ u in (0 : ℝ)..t', quadGrad X y (β u)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (β t')) :
    let s₀ := -∫ u in (0 : ℝ)..t, quadGrad X y (β u)
    β t ∈ algConstraintSet s₀ ∧ IsMinOn (quadLoss X y) (algConstraintSet s₀) (β t) := by
  intro s₀
  obtain ⟨δ, hδ_pos, hβ_const⟩ := hconst
  set δ' := min δ (T - t)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (sub_pos.2 ht_lt)
  have hsub0_coords := (subdifferential_l1Norm_iff s₀ (β t)).1 (hkey t ⟨ht_nn, ht_lt⟩)
  have hβ_mem : β t ∈ algConstraintSet s₀ := by
    rw [mem_algConstraintSet_iff]
    intro i
    have hi := hsub0_coords i
    exact ⟨hi.2.2.2.1, hi.2.2.2.2.1, fun h1 hm1 ↦
      hi.2.2.2.2.2 ⟨lt_of_le_of_ne hi.1.1 hm1.symm, lt_of_le_of_ne hi.1.2 h1⟩⟩
  set ε : ℝ := δ' / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < δ' := half_lt_self hδ'_pos
  have htε_lt : t + ε < T := by linarith [hε_lt, min_le_right δ (T - t)]
  have hint_0t : IntervalIntegrable (fun u ↦ quadGrad X y (β u)) volume 0 t :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨ht_nn, ht_lt.le⟩)))
  have hpair := intervalIntegrable_of_const_on_Ioo (fun u ↦ quadGrad X y (β u))
    (by linarith : t ≤ t + ε) (quadGrad X y (β t)) fun u hu ↦ by
      rw [hβ_const u ⟨hu.1.le, hu.2.trans_le (by linarith [hε_lt, min_le_left δ (T - t)])⟩]
  have hs_shift : (-∫ u in (0 : ℝ)..(t + ε), quadGrad X y (β u)) =
      s₀ - ε • quadGrad X y (β t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0t hpair.1, hpair.2,
      add_sub_cancel_left, neg_add, ← sub_eq_add_neg]
  have hβ_shift : β (t + ε) = β t :=
    hβ_const (t + ε) ⟨by linarith, by linarith [hε_lt, min_le_left δ (T - t)]⟩
  have hsub_shift := hkey (t + ε) ⟨by linarith, htε_lt⟩
  rw [hs_shift, hβ_shift] at hsub_shift
  have hsub_shift_coords := (subdifferential_l1Norm_iff _ (β t)).1 hsub_shift
  rw [isMinOn_algConstraintSet_iff_kkt]
  refine ⟨hβ_mem, fun i ↦ ?_⟩
  have hi0 := hsub0_coords i
  have hiε := hsub_shift_coords i
  have hcoord : (s₀ - ε • quadGrad X y (β t)) i = s₀ i - ε * quadGrad X y (β t) i := rfl
  refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_, fun hne ↦ ?_⟩
  · have hle1 : s₀ i - ε * quadGrad X y (β t) i ≤ 1 := hcoord ▸ hiε.1.2
    rw [h1] at hle1
    by_contra hlt
    push Not at hlt
    nlinarith [hε_pos]
  · have hge_m1 : -1 ≤ s₀ i - ε * quadGrad X y (β t) i := hcoord ▸ hiε.1.1
    rw [hm1] at hge_m1
    by_contra hgt
    push Not at hgt
    nlinarith [hε_pos]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : s₀ i = -1 := hi0.2.2.1 hlt
      have hε' : s₀ i - ε * quadGrad X y (β t) i = -1 := hcoord ▸ hiε.2.2.1 hlt
      rw [h0] at hε'
      exact (mul_eq_zero.1 (by linarith : ε * quadGrad X y (β t) i = 0)).resolve_left hε_pos.ne'
    · have h0 : s₀ i = 1 := hi0.2.1 hgt
      have hε' : s₀ i - ε * quadGrad X y (β t) i = 1 := hcoord ▸ hiε.2.1 hgt
      rw [h0] at hε'
      exact (mul_eq_zero.1 (by linarith : ε * quadGrad X y (β t) i = 0)).resolve_left hε_pos.ne'

private lemma isMinOn_algConstraintSet_sub_of_lt_stepGap {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {s β : EuclideanSpace ℝ (Fin d)} (hβ : β ∈ algConstraintSet s)
    (hmin : IsMinOn (quadLoss X y) (algConstraintSet s) β)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_lt : quadGrad X y β ≠ 0 → δ < stepGap X y β s) :
    let s' := s - δ • quadGrad X y β
    β ∈ algConstraintSet s' ∧ IsMinOn (quadLoss X y) (algConstraintSet s') β := by
  intro s'
  have hkkt := ((isMinOn_algConstraintSet_iff_kkt X y s β).1 ⟨hβ, hmin⟩).2
  have hmem' : β ∈ algConstraintSet s' := by
    rw [mem_algConstraintSet_iff]
    intro j
    by_cases hbj : β j = 0
    · simp [hbj]
    · have hg0 : quadGrad X y β j = 0 := (hkkt j).2.2 hbj
      have hsj : s' j = s j := by
        change s j - δ * quadGrad X y β j = s j; rw [hg0, mul_zero, sub_zero]
      rw [hsj]; exact (mem_algConstraintSet_iff s β).1 hβ j
  rw [isMinOn_algConstraintSet_iff_kkt]
  refine ⟨hmem', fun j ↦ ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_, (hkkt j).2.2⟩⟩
  · by_cases hj : quadGrad X y β j = 0
    · rw [hj]
    · have hgrad : quadGrad X y β ≠ 0 := fun h0 ↦ hj (by simp [h0])
      rcases eq_or_lt_of_le hδ_nn with rfl | _
      · exact (hkkt j).1 (by simpa [s'] using h1)
      · have hδ_coord := (hδ_lt hgrad).trans_le (stepGap_le_coordHitTime X y β s hj)
        have hhit := sub_coordHitTime_mul_eq (s := s j) hj
        rcases lt_or_gt_of_ne hj with hgn | hgp'
        · rw [Real.sign_of_neg hgn] at hhit
          have hlt1 : s' j < 1 := by change s j - δ * quadGrad X y β j < 1; nlinarith
          exact absurd h1 hlt1.ne
        · exact hgp'.le
  · by_cases hj : quadGrad X y β j = 0
    · rw [hj]
    · have hgrad : quadGrad X y β ≠ 0 := fun h0 ↦ hj (by simp [h0])
      rcases eq_or_lt_of_le hδ_nn with rfl | _
      · exact (hkkt j).2.1 (by simpa [s'] using hm1)
      · have hδ_coord := (hδ_lt hgrad).trans_le (stepGap_le_coordHitTime X y β s hj)
        have hhit := sub_coordHitTime_mul_eq (s := s j) hj
        rcases lt_or_gt_of_ne hj with hgn | hgp'
        · exact hgn.le
        · rw [Real.sign_of_pos hgp'] at hhit
          have hgt_m1 : -1 < s' j := by change -1 < s j - δ * quadGrad X y β j; nlinarith
          exact absurd hm1 hgt_m1.ne'

private lemma s2s_const_on_step_interval {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {T : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hint : IntervalIntegrable (fun u ↦ quadGrad X y (β u)) volume 0 T)
    (hconst : ∀ t ∈ Ico 0 T, ∃ δ > 0, ∀ t' ∈ Ico t (t + δ), β t' = β t)
    (hkey : ∀ t ∈ Ico 0 T,
      (-∫ u in (0 : ℝ)..t, quadGrad X y (β u)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (β t))
    {k : ℕ} (hk : k ≤ s2sNumSteps X y) (htk_le : (s2sState X y k).t ≤ T)
    (hs_eq : -∫ u in (0 : ℝ)..(s2sState X y k).t, quadGrad X y (β u) = (s2sState X y k).s) :
    ∀ u ∈ Ico (s2sState X y k).t
        (if k < s2sNumSteps X y then min T (s2sState X y (k + 1)).t else T),
      β u = (s2sState X y k).β := by
  set p := s2sNumSteps X y
  let T_k : ℝ := if k < p then min T (s2sState X y (k + 1)).t else T
  have hT_k_le : T_k ≤ T := by
    dsimp [T_k]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  by_cases hle_Tk : T_k ≤ (s2sState X y k).t
  · intro u hu; exfalso; linarith [hu.1, hu.2]
  have hlt_Tk : (s2sState X y k).t < T_k := lt_of_not_ge hle_Tk
  let A : Set ℝ := {t' ∈ Icc (s2sState X y k).t T_k |
    ∀ w ∈ Ico (s2sState X y k).t t', β w = (s2sState X y k).β}
  have h_init : (s2sState X y k).t ∈ A :=
    ⟨⟨le_rfl, hlt_Tk.le⟩, fun _ hw ↦ by linarith [hw.1, hw.2]⟩
  have hbdd : BddAbove A := ⟨T_k, fun _ hx ↦ hx.1.2⟩
  set tstar := sSup A
  have htstar_ge : (s2sState X y k).t ≤ tstar := le_csSup hbdd h_init
  have htstar_le : tstar ≤ T_k := csSup_le ⟨_, h_init⟩ fun _ hx ↦ hx.1.2
  have htstar_mem : ∀ w ∈ Ico (s2sState X y k).t tstar, β w = (s2sState X y k).β := by
    intro w hw
    obtain ⟨t', ht'A, hwt'⟩ := exists_lt_of_lt_csSup ⟨_, h_init⟩ hw.2
    exact ht'A.2 w ⟨hw.1, hwt'⟩
  by_cases hlt_star : tstar < T_k
  · exfalso
    have inv_k := s2sState_invariants hgp y k
    have htstar_nn : 0 ≤ tstar := inv_k.1.trans htstar_ge
    have htstar_lt_T : tstar < T := hlt_star.trans_le hT_k_le
    have hint_0_tk : IntervalIntegrable (fun u ↦ quadGrad X y (β u)) volume 0 (s2sState X y k).t :=
      hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨inv_k.1, htk_le⟩)))
    have hpair_star := intervalIntegrable_of_const_on_Ioo (fun u ↦ quadGrad X y (β u))
      htstar_ge (quadGrad X y (s2sState X y k).β) fun w hw ↦ by rw [htstar_mem w ⟨hw.1.le, hw.2⟩]
    set sstar := -∫ u' in (0 : ℝ)..tstar, quadGrad X y (β u')
    have hs_star : sstar = (s2sState X y k).s -
        (tstar - (s2sState X y k).t) • quadGrad X y (s2sState X y k).β := by
      dsimp [sstar]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_tk hpair_star.1,
        hpair_star.2, neg_add, hs_eq, ← sub_eq_add_neg]
    have hrow_star : inRowSpan X sstar := by
      rw [hs_star, sub_eq_add_neg]
      exact inRowSpan_add X inv_k.2.1
        (neg_smul_quadGrad_inRowSpan X y (s2sState X y k).β (tstar - (s2sState X y k).t))
    obtain ⟨hli_star, _⟩ := linearIndependent_equicorrSet_of_generalPosition hgp hrow_star
    obtain ⟨hkkt_mem, hkkt_min⟩ := kkt_of_right_const_key_equation X y htstar_nn htstar_lt_T
      hint (hconst tstar ⟨htstar_nn, htstar_lt_T⟩) hkey
    have hδ_lt : quadGrad X y (s2sState X y k).β ≠ 0 →
        tstar - (s2sState X y k).t < stepGap X y (s2sState X y k).β (s2sState X y k).s := by
      intro hgrad_k
      have hk_lt_p : k < p := lt_of_le_of_ne hk fun heq ↦
        hgrad_k (heq ▸ (s2s_terminates_and_props hgp y).2.1)
      have hT_eq : T_k = min T (s2sState X y (k + 1)).t := ite_eq_left hk_lt_p
      have hsucc := s2sState_succ X y k
      dsimp only at hsucc
      rw [ite_eq_right hgrad_k] at hsucc
      have hΔ_eq : (s2sState X y (k + 1)).t - (s2sState X y k).t =
          stepGap X y (s2sState X y k).β (s2sState X y k).s := by
        rw [hsucc]; simp [add_sub_cancel_left]
      have hlt_min : tstar < (s2sState X y (k + 1)).t :=
        hlt_star.trans_le (hT_eq ▸ min_le_right _ _)
      linarith
    have hk_sub := isMinOn_algConstraintSet_sub_of_lt_stepGap X y inv_k.2.2.2.2.2.1
      inv_k.2.2.2.2.2.2.1 (sub_nonneg.2 htstar_ge) hδ_lt
    rw [← hs_star] at hk_sub
    have hβ_eq : β tstar = (s2sState X y k).β :=
      (eq_constrainedQuadMin_of_isMinOn X y hli_star hkkt_mem hkkt_min).trans
        (eq_constrainedQuadMin_of_isMinOn X y hli_star hk_sub.1 hk_sub.2).symm
    obtain ⟨δ, hδ_pos, hβ_const⟩ := hconst tstar ⟨htstar_nn, htstar_lt_T⟩
    set t' := min T_k (tstar + δ / 2)
    have ht'_gt : tstar < t' := lt_min hlt_star (by linarith)
    have ht'A : t' ∈ A := by
      refine ⟨⟨htstar_ge.trans ht'_gt.le, min_le_left _ _⟩, fun w hw ↦ ?_⟩
      rcases lt_or_ge w tstar with hlt | hge
      · exact htstar_mem w ⟨hw.1, hlt⟩
      · have hw_lt : w < tstar + δ := by linarith [hw.2, min_le_right T_k (tstar + δ / 2), hδ_pos]
        rw [hβ_const w ⟨hge, hw_lt⟩, hβ_eq]
    exact not_le.2 ht'_gt (le_csSup hbdd ht'A)
  · have htstar_eq : tstar = T_k := le_antisymm htstar_le (not_lt.1 hlt_star)
    intro u hu
    exact htstar_mem u (htstar_eq.symm ▸ hu)

private lemma unique_rightLocallyConst_key_equation_Ico {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {T : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hint : IntervalIntegrable (fun u ↦ quadGrad X y (β u)) volume 0 T)
    (hconst : ∀ t ∈ Ico 0 T, ∃ δ > 0, ∀ t' ∈ Ico t (t + δ), β t' = β t)
    (hkey : ∀ t ∈ Ico 0 T,
      (-∫ u in (0 : ℝ)..t, quadGrad X y (β u)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (β t)) :
    ∀ t ∈ Ico 0 T, β t = s2sProcess X y t := by
  set p := s2sNumSteps X y
  have hstep_ind : ∀ k ≤ p, (s2sState X y k).t ≤ T →
      (-∫ u in (0 : ℝ)..(s2sState X y k).t, quadGrad X y (β u) = (s2sState X y k).s) ∧
      (∀ u ∈ Ico (s2sState X y k).t
          (if k < p then min T (s2sState X y (k + 1)).t else T),
        β u = (s2sState X y k).β) := by
    intro k
    induction k with
    | zero =>
      intro hk h0T
      exact ⟨by simp, s2s_const_on_step_interval hgp y hint hconst hkey hk h0T (by simp)⟩
    | succ k ih =>
      intro hkp htk1_le
      have htk_le : (s2sState X y k).t ≤ T :=
        (s2sState_t_mono hgp y (Nat.le_succ k)).trans htk1_le
      obtain ⟨ih_s, ih_β⟩ := ih (Nat.le_of_succ_le hkp) htk_le
      have hk_lt : k < p := Nat.lt_of_succ_le hkp
      rw [ite_eq_left hk_lt, min_eq_right htk1_le] at ih_β
      have hint_0_tk : IntervalIntegrable (fun u ↦ quadGrad X y (β u)) volume
          0 (s2sState X y k).t :=
        hint.mono_set (Set.uIcc_subset_uIcc_left
          (Set.mem_uIcc.2 (Or.inl ⟨(s2sState_invariants hgp y k).1, htk_le⟩)))
      have hpair_k := intervalIntegrable_of_const_on_Ioo (fun u ↦ quadGrad X y (β u))
        (s2sState_t_mono hgp y (Nat.le_succ k)) (quadGrad X y (s2sState X y k).β)
        fun w hw ↦ by rw [ih_β w ⟨hw.1.le, hw.2⟩]
      dsimp only at hpair_k
      have hs_tk1 : -∫ u in (0 : ℝ)..(s2sState X y (k + 1)).t, quadGrad X y (β u) =
          (s2sState X y (k + 1)).s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_tk hpair_k.1,
          hpair_k.2, neg_add, ih_s, s2sState_s_succ hgp y hk_lt]
        abel
      exact ⟨hs_tk1, s2s_const_on_step_interval hgp y hint hconst hkey hkp htk1_le hs_tk1⟩
  intro t ht
  set m := s2sStepAt X y t
  have hm_le : m ≤ p := s2sStepAt_le X y t
  have htm_le : (s2sState X y m).t ≤ t := s2sStepAt_t_le X y ht.1
  have hmem_Ico : t ∈ Ico (s2sState X y m).t
      (if m < p then min T (s2sState X y (m + 1)).t else T) := by
    refine ⟨htm_le, ?_⟩
    split_ifs with hmp
    · exact lt_min ht.2 (s2sStepAt_lt_next X y hmp)
    · exact ht.2
  rw [s2sProcess_def]
  exact (hstep_ind m hm_le (htm_le.trans ht.2.le)).2 t hmem_Ico

/-- Uniqueness among right-locally constant solutions of the key subdifferential inclusion
`eq:key_equation` on `[0, T]` under `GeneralPosition X`. -/
theorem unique_rightLocallyConst_key_equation {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {T : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hint : IntervalIntegrable (fun u ↦ quadGrad X y (β u)) volume 0 T)
    (hconst : ∀ t ∈ Ico 0 T, ∃ δ > 0, ∀ t' ∈ Ico t (t + δ), β t' = β t)
    (hkey : ∀ t ∈ Icc 0 T,
      (-∫ u in (0 : ℝ)..t, quadGrad X y (β u)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (β t)) :
    ∀ t ∈ Ico 0 T, β t = s2sProcess X y t :=
  unique_rightLocallyConst_key_equation_Ico hgp y hint hconst
    fun t ht ↦ hkey t ⟨ht.1, ht.2.le⟩

private lemma exists_partition_Ico {q : ℕ} {τ : Fin (q + 1) → ℝ} (hτ0 : τ 0 = 0)
    (hτ_mono : StrictMono τ) {t T : ℝ} (hτT : T ≤ τ (Fin.last q)) (ht : t ∈ Ico 0 T) :
    ∃ j : Fin q, t ∈ Ico (τ j.castSucc) (τ j.succ) := by
  have hlt_last : t < τ (Fin.last q) := ht.2.trans_le hτT
  have hset : (Finset.univ.filter fun j : Fin q ↦ t < τ j.succ).Nonempty := by
    by_cases hq0 : q = 0
    · subst hq0; have hz : τ (Fin.last 0) = 0 := hτ0; linarith [ht.1, hlt_last]
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
      refine ⟨⟨q - 1, Nat.sub_lt hq_pos zero_lt_one⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      have hsucc : (⟨q - 1, Nat.sub_lt hq_pos zero_lt_one⟩ : Fin q).succ = Fin.last q := by
        ext; simp only [Fin.val_succ, Fin.val_last]; omega
      rwa [hsucc]
  let j₀ := (Finset.univ.filter fun j : Fin q ↦ t < τ j.succ).min' hset
  have hj₀_lt : t < τ j₀.succ := (Finset.mem_filter.1 (Finset.min'_mem _ hset)).2
  have hj₀_ge : τ j₀.castSucc ≤ t := by
    rcases eq_or_ne j₀.1 0 with h0 | hne0
    · have hcast : j₀.castSucc = 0 := by ext; exact h0
      rw [hcast, hτ0]; exact ht.1
    · have hpos : 0 < j₀.1 := Nat.pos_of_ne_zero hne0
      let j_prev : Fin q := ⟨j₀.1 - 1, by omega⟩
      have hj_lt : j_prev < j₀ := by simp only [j_prev, Fin.lt_def]; omega
      have hnot : ¬ (t < τ j_prev.succ) := fun hlt ↦
        absurd (Finset.min'_le (Finset.univ.filter fun j : Fin q ↦ t < τ j.succ) j_prev
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)) (not_le.2 hj_lt)
      have hprev_succ : j_prev.succ = j₀.castSucc := by
        ext; simp only [j_prev, Fin.val_succ, Fin.val_castSucc]; omega
      rw [← hprev_succ]
      exact le_of_not_gt hnot
  exact ⟨j₀, hj₀_ge, hj₀_lt⟩

private lemma intervalIntegrable_piecewise_Ioo {n d q : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (τ : Fin (q + 1) → ℝ)
    (v : Fin q → EuclideanSpace ℝ (Fin d)) (hτ0 : τ 0 = 0) (hτ_mono : StrictMono τ)
    {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ_Ioo : ∀ j : Fin q, ∀ t ∈ Ioo (τ j.castSucc) (τ j.succ), β t = v j) :
    ∀ k (hk : k ≤ q),
      IntervalIntegrable (fun u ↦ quadGrad X y (β u)) volume 0 (τ ⟨k, Nat.lt_succ_of_le hk⟩) := by
  intro k hk
  induction k with
  | zero =>
    have hz : τ ⟨0, Nat.lt_succ_of_le hk⟩ = 0 := hτ0
    rw [hz]
  | succ k ih =>
    have hk_le : k ≤ q := Nat.le_of_succ_le hk
    have h1 := ih hk_le
    have hle : τ ⟨k, Nat.lt_succ_of_le hk_le⟩ ≤ τ ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
      hτ_mono.monotone (by simp [Fin.le_def])
    have hpair := intervalIntegrable_of_const_on_Ioo (fun u ↦ quadGrad X y (β u)) hle
      (quadGrad X y (v ⟨k, hk⟩)) fun w hw ↦ by rw [hβ_Ioo ⟨k, hk⟩ w ⟨hw.1, hw.2⟩]
    exact h1.trans hpair.1

/-- **Uniqueness of the key equation (`eq:key_equation`)**: under `GeneralPosition X`, any
piecewise-constant right-continuous solution of `(K1)`–`(K4)` on `[0, T]` coincides with
`s2sProcess X y` on `[0, T)`. -/
theorem unique_piecewiseConst_key_equation {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {T : ℝ}
    {q : ℕ} (τ : Fin (q + 1) → ℝ) (v : Fin q → EuclideanSpace ℝ (Fin d))
    (hτ0 : τ 0 = 0) (hτ_mono : StrictMono τ) (hτT : T ≤ τ (Fin.last q))
    {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ_pc : ∀ j : Fin q, ∀ t ∈ Ico (τ j.castSucc) (τ j.succ), β t = v j)
    (hkey : ∀ t ∈ Icc 0 T,
      (-∫ u in (0 : ℝ)..t, quadGrad X y (β u)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (β t)) :
    ∀ t ∈ Ico 0 T, β t = s2sProcess X y t := by
  by_cases hT0 : 0 ≤ T
  · have hfull := intervalIntegrable_piecewise_Ioo X y τ v hτ0 hτ_mono
      (fun j t ht ↦ hβ_pc j t ⟨ht.1.le, ht.2⟩) q le_rfl
    have hlast : (⟨q, Nat.lt_succ_of_le le_rfl⟩ : Fin (q + 1)) = Fin.last q := rfl
    rw [hlast] at hfull
    have hint : IntervalIntegrable (fun u ↦ quadGrad X y (β u)) volume 0 T :=
      hfull.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨hT0, hτT⟩)))
    have hconst : ∀ t ∈ Ico 0 T, ∃ δ > 0, ∀ t' ∈ Ico t (t + δ), β t' = β t := fun t ht ↦ by
      obtain ⟨j, hj⟩ := exists_partition_Ico hτ0 hτ_mono hτT ht
      refine ⟨τ j.succ - t, sub_pos.2 hj.2, fun t' ht' ↦ ?_⟩
      have ht'_mem : t' ∈ Ico (τ j.castSucc) (τ j.succ) := ⟨hj.1.trans ht'.1, by linarith [ht'.2]⟩
      rw [hβ_pc j t' ht'_mem, hβ_pc j t hj]
    exact unique_rightLocallyConst_key_equation hgp y hint hconst hkey
  · intro t ht; exfalso; linarith [ht.1, ht.2]

private lemma le_zero_of_sub_div_le_zero {c b ε : ℝ} (hε : 0 < ε)
    (h : ∀ m : ℕ, c - (ε / ((m : ℝ) + 2)) * b ≤ 0) : c ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨m, hm⟩ := exists_nat_gt (ε * |b| / c)
  have h1 : ε * |b| < ((m : ℝ) + 2) * c := (div_lt_iff₀ hpos).1 (hm.trans (by linarith))
  have h2 : ε / ((m : ℝ) + 2) * |b| < c := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_comm c]; exact h1
  have h3 : (ε / ((m : ℝ) + 2)) * b ≤ ε / ((m : ℝ) + 2) * |b| :=
    mul_le_mul_of_nonneg_left (le_abs_self b) (by positivity)
  have h4 : (ε / ((m : ℝ) + 2)) * b < c := h3.trans_lt h2
  linarith [h4, h m]

/-- Open-interval uniqueness of `eq:key_equation`: any solution equal to constants `v j` on each
open subinterval `(τ j, τ (j+1))` coincides with `s2sProcess X y` on every `(τ j, τ (j+1)) ∩ [0, T)`
(and hence on each open inter-jump interval `(t_k, t_{k+1})`). -/
theorem unique_piecewiseConst_Ioo_key_equation {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {T : ℝ}
    {q : ℕ} (τ : Fin (q + 1) → ℝ) (v : Fin q → EuclideanSpace ℝ (Fin d))
    (hτ0 : τ 0 = 0) (hτ_mono : StrictMono τ) (hτT : T ≤ τ (Fin.last q))
    {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ_Ioo : ∀ j : Fin q, ∀ t ∈ Ioo (τ j.castSucc) (τ j.succ), β t = v j)
    (hkey : ∀ t ∈ Icc 0 T,
      (-∫ u in (0 : ℝ)..t, quadGrad X y (β u)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (β t)) :
    ∀ j : Fin q, ∀ t ∈ Ioo (τ j.castSucc) (τ j.succ) ∩ Ico 0 T,
      β t = s2sProcess X y t := by
  classical
  intro j₀ t₀ ⟨ht₀_Ioo, ht₀_Ico⟩
  have hT0 : 0 ≤ T := ht₀_Ico.1.trans ht₀_Ico.2.le
  let β' : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    if h : ∃ j : Fin q, t ∈ Ico (τ j.castSucc) (τ j.succ) then v h.choose else β t
  have hβ'_pc : ∀ j : Fin q, ∀ t ∈ Ico (τ j.castSucc) (τ j.succ), β' t = v j := by
    intro j t ht
    have hex : ∃ k : Fin q, t ∈ Ico (τ k.castSucc) (τ k.succ) := ⟨j, ht⟩
    dsimp [β']
    rw [dite_eq_left hex]
    have hspec := hex.choose_spec
    have heq : hex.choose = j := by
      rcases lt_trichotomy hex.choose j with hlt | heq | hgt
      · have hle : τ hex.choose.succ ≤ τ j.castSucc :=
          hτ_mono.monotone (by simp only [Fin.le_def]; exact hlt)
        linarith [hspec.2, ht.1]
      · exact heq
      · have hle : τ j.succ ≤ τ hex.choose.castSucc :=
          hτ_mono.monotone (by simp only [Fin.le_def]; exact hgt)
        linarith [ht.2, hspec.1]
    rw [heq]
  have hfull' := intervalIntegrable_piecewise_Ioo X y τ v hτ0 hτ_mono
    (fun j t ht ↦ hβ'_pc j t ⟨ht.1.le, ht.2⟩) q le_rfl
  have hlast : (⟨q, Nat.lt_succ_of_le le_rfl⟩ : Fin (q + 1)) = Fin.last q := rfl
  rw [hlast] at hfull'
  have hint' : IntervalIntegrable (fun u ↦ quadGrad X y (β' u)) volume 0 T :=
    hfull'.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨hT0, hτT⟩)))
  have hconst' : ∀ t ∈ Ico 0 T, ∃ δ > 0, ∀ t' ∈ Ico t (t + δ), β' t' = β' t := fun t ht ↦ by
    obtain ⟨j, hj⟩ := exists_partition_Ico hτ0 hτ_mono hτT ht
    refine ⟨τ j.succ - t, sub_pos.2 hj.2, fun t' ht' ↦ ?_⟩
    rw [hβ'_pc j t' ⟨hj.1.trans ht'.1, by linarith [ht'.2]⟩, hβ'_pc j t hj]
  have hae : ∀ᵐ u ∂volume, quadGrad X y (β' u) = quadGrad X y (β u) := by
    have hzero : volume (Set.range τ) = 0 := (Set.finite_range τ).measure_zero volume
    have hae_range : ∀ᵐ u ∂volume, u ∉ Set.range τ := by
      rw [ae_iff]; convert hzero using 2; ext a; simp
    filter_upwards [hae_range] with u hu
    by_cases hex : ∃ j : Fin q, u ∈ Ico (τ j.castSucc) (τ j.succ)
    · obtain ⟨j, hj⟩ := hex
      have hne : u ≠ τ j.castSucc := fun heq ↦ hu ⟨j.castSucc, heq.symm⟩
      rw [hβ'_pc j u hj, hβ_Ioo j u ⟨lt_of_le_of_ne hj.1 hne.symm, hj.2⟩]
    · have hnot : β' u = β u := by dsimp [β']; rw [dite_eq_right hex]
      rw [hnot]
  have hint_eq : ∀ t : ℝ,
      ∫ u in (0 : ℝ)..t, quadGrad X y (β' u) = ∫ u in (0 : ℝ)..t, quadGrad X y (β u) :=
    fun t ↦ intervalIntegral.integral_congr_ae (hae.mono fun u hu _ ↦ hu)
  have hkey' : ∀ t ∈ Ico 0 T,
      (-∫ u in (0 : ℝ)..t, quadGrad X y (β' u)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (β' t) := by
    intro t ht
    obtain ⟨j, hj⟩ := exists_partition_Ico hτ0 hτ_mono hτT ht
    rw [hint_eq t, hβ'_pc j t hj]
    set s₀ := -∫ u in (0 : ℝ)..t, quadGrad X y (β u)
    set ε := min (T - t) (τ j.succ - t)
    have hε_pos : 0 < ε := lt_min (sub_pos.2 ht.2) (sub_pos.2 hj.2)
    have hint_0t : IntervalIntegrable (fun u ↦ quadGrad X y (β' u)) volume 0 t :=
      hint'.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨ht.1, ht.2.le⟩)))
    have hs_eval : ∀ m : ℕ,
        (s₀ - (ε / ((m : ℝ) + 2)) • quadGrad X y (v j)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (v j) := fun m ↦ by
      have hm_pos : (0 : ℝ) < ε / ((m : ℝ) + 2) := by positivity
      have hm_lt : ε / ((m : ℝ) + 2) < ε := div_lt_self hε_pos (by linarith)
      have hu_Ioo : t + ε / ((m : ℝ) + 2) ∈ Ioo (τ j.castSucc) (τ j.succ) :=
        ⟨by linarith [hj.1, hm_pos], by linarith [hm_lt, min_le_right (T - t) (τ j.succ - t)]⟩
      have hu_Icc : t + ε / ((m : ℝ) + 2) ∈ Icc 0 T :=
        ⟨by linarith [ht.1, hm_pos], by linarith [hm_lt, min_le_left (T - t) (τ j.succ - t)]⟩
      have hpair := intervalIntegrable_of_const_on_Ioo (fun u ↦ quadGrad X y (β' u))
        (by linarith : t ≤ t + ε / ((m : ℝ) + 2)) (quadGrad X y (v j)) fun w hw ↦ by
          rw [hβ'_pc j w ⟨by linarith [hj.1, hw.1], by linarith [hw.2, hu_Ioo.2]⟩]
      have hform : -∫ u in (0 : ℝ)..(t + ε / ((m : ℝ) + 2)), quadGrad X y (β u) =
          s₀ - (ε / ((m : ℝ) + 2)) • quadGrad X y (v j) := by
        dsimp only [s₀]
        rw [← hint_eq, ← hint_eq t,
          ← intervalIntegral.integral_add_adjacent_intervals hint_0t hpair.1,
          hpair.2, add_sub_cancel_left, neg_add, ← sub_eq_add_neg]
      rw [← hform, ← hβ_Ioo j (t + ε / ((m : ℝ) + 2)) hu_Ioo]
      exact hkey (t + ε / ((m : ℝ) + 2)) hu_Icc
    have hcoord := fun (m : ℕ) (i : Fin d) ↦ (subdifferential_l1Norm_iff _ _).1 (hs_eval m) i
    refine mem_subdifferential_l1Norm_of_signs (fun i ↦ ⟨?_, ?_⟩) (fun i hv ↦ ?_) (fun i hv ↦ ?_)
    · have hle0 : -1 - s₀ i ≤ 0 :=
        le_zero_of_sub_div_le_zero (b := -(quadGrad X y (v j) i)) hε_pos fun m ↦ by
          have hm1 := (hcoord m i).1.1
          change -1 ≤ s₀ i - (ε / ((m : ℝ) + 2)) * quadGrad X y (v j) i at hm1
          linarith
      linarith
    · have hle1 : s₀ i - 1 ≤ 0 :=
        le_zero_of_sub_div_le_zero (b := quadGrad X y (v j) i) hε_pos fun m ↦ by
          have h1 := (hcoord m i).1.2
          change s₀ i - (ε / ((m : ℝ) + 2)) * quadGrad X y (v j) i ≤ 1 at h1
          linarith
      linarith
    · have h0 : s₀ i - (ε / 2) * quadGrad X y (v j) i = 1 := by
        simpa using (hcoord 0 i).2.1 hv
      have h1 : s₀ i - (ε / 3) * quadGrad X y (v j) i = 1 := by
        have hspec := (hcoord 1 i).2.1 hv
        norm_num at hspec
        exact hspec
      have hmul : (ε / 2 - ε / 3) * quadGrad X y (v j) i = 0 := by linarith
      have hg0 : quadGrad X y (v j) i = 0 := (mul_eq_zero.1 hmul).resolve_left (by linarith)
      linarith
    · have h0 : s₀ i - (ε / 2) * quadGrad X y (v j) i = -1 := by
        simpa using (hcoord 0 i).2.2.1 hv
      have h1 : s₀ i - (ε / 3) * quadGrad X y (v j) i = -1 := by
        have hspec := (hcoord 1 i).2.2.1 hv
        norm_num at hspec
        exact hspec
      have hmul : (ε / 2 - ε / 3) * quadGrad X y (v j) i = 0 := by linarith
      have hg0 : quadGrad X y (v j) i = 0 := (mul_eq_zero.1 hmul).resolve_left (by linarith)
      linarith
  have huniq := unique_rightLocallyConst_key_equation_Ico hgp y hint' hconst' hkey' t₀ ht₀_Ico
  rw [hβ'_pc j₀ t₀ ⟨ht₀_Ioo.1.le, ht₀_Ioo.2⟩, ← hβ_Ioo j₀ t₀ ht₀_Ioo] at huniq
  exact huniq

/-! ### 3. Illustrative 2D Example (`Sections/intuition.tex` Section 2.1) & Erratum -/

/-- Repaired `2 × 2` feature matrix `X` for Section 2.1 with
`Xᵀ X = ((1, 0.2), (0.2, 0.1))`. -/
def example2dMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1 / 5
    | 1, 0 => 0
    | 1, 1 => √(3 / 50)

/-- Target solution `β★ = (-0.2, 2)` in the Section 2.1 2D example. -/
def example2dBetaStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-1 / 5 : ℝ), 2]

/-- Noiseless labels `y = X β★` in the Section 2.1 2D example. -/
def example2dY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ ⟪example2dBetaStar, matrixRow example2dMatrix i⟫_ℝ

private lemma sqrt_three_div_fifty_sq : √3 / √50 * (√3 / √50) = 3 / 50 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]

/-- Exact Gram matrix `Xᵀ X = ((1, 0.2), (0.2, 0.1))` for `example2dMatrix`. -/
theorem example2dMatrix_gram :
    example2dMatrixᵀ * example2dMatrix =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (1 : ℝ)
        | 0, 1 => 1 / 5
        | 1, 0 => 1 / 5
        | 1, 1 => 1 / 10 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example2dMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue]
  · norm_num
  · norm_num
  · norm_num
  · simp only [Matrix.transpose_apply, Fin.mk_one, Matrix.of_apply, Fin.isValue]
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num

/-- `example2dMatrix` satisfies Assumption 1 (`GeneralPosition`). -/
theorem generalPosition_example2dMatrix : GeneralPosition example2dMatrix := by
  intro k hk idx σ hσ j₀ hj₀ σ₀ hσ₀ hz
  rw [mem_affineSpan_range_iff] at hz
  obtain ⟨c, hc1, hcz⟩ := hz
  rcases k with _ | _ | k'
  · simp at hc1
  · have hc0 : c 0 = 1 := by simpa using hc1
    have hvec : c 0 • (σ 0 • matrixCol example2dMatrix (idx 0)) =
        σ₀ • matrixCol example2dMatrix j₀ := by
      simpa using hcz
    rw [hc0, one_smul] at hvec
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec
    simp only [PiLp.smul_apply, smul_eq_mul, matrixCol_apply] at h1
    have hne : j₀ ≠ idx 0 := fun h ↦ hj₀ ⟨0, h.symm⟩
    have hpos_div : (0 : ℝ) < √(3 / 50) := by positivity
    fin_cases j₀ <;> rcases (by omega : idx 0 = 0 ∨ idx 0 = 1) with hidx | hidx <;>
      rw [hidx] at h1 hne
    · exact hne rfl
    · simp only [example2dMatrix, Matrix.of_apply, mul_zero] at h1
      rcases hσ 0 with h | h <;> simp only [h, one_mul, neg_mul] at h1 <;> linarith
    · simp only [example2dMatrix, Matrix.of_apply, mul_zero] at h1
      rcases hσ₀ with h | h <;> simp only [h, one_mul, neg_mul] at h1 <;> linarith
    · exact hne rfl
  · have hcard : k' + 2 ≤ 2 := hk.trans (by simp)
    have hk' : k' = 0 := by omega
    subst hk'
    have hbij : Function.Bijective idx :=
      (Fintype.bijective_iff_injective_and_card idx).2 ⟨idx.injective, by simp⟩
    obtain ⟨a, ha⟩ := hbij.2 j₀
    exact hj₀ ⟨a, ha⟩

private lemma quadGrad_example2d (β : EuclideanSpace ℝ (Fin 2)) :
    quadGrad example2dMatrix example2dY β =
      WithLp.toLp 2 ![((β 0 + 1 / 5) + (1 / 5) * (β 1 - 2)) / 2,
        ((1 / 5) * (β 0 + 1 / 5) + (1 / 10) * (β 1 - 2)) / 2] := by
  ext j
  fin_cases j
  · change quadGrad example2dMatrix example2dY β 0 = ((β 0 + 1 / 5) + (1 / 5) * (β 1 - 2)) / 2
    simp only [quadGrad_apply, example2dY, example2dBetaStar, example2dMatrix,
      inner_matrixRow_eq, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Nat.cast_ofNat]
    ring
  · change quadGrad example2dMatrix example2dY β 1 =
      ((1 / 5) * (β 0 + 1 / 5) + (1 / 10) * (β 1 - 2)) / 2
    simp only [quadGrad_apply, example2dY, example2dBetaStar, example2dMatrix,
      inner_matrixRow_eq, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Nat.cast_ofNat,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    have hmul : √3 / √50 * (√3 / √50 * β 1 - √3 / √50 * 2) = 3 / 50 * (β 1 - 2) := by
      rw [← mul_sub, ← mul_assoc, sqrt_three_div_fifty_sq]
    linarith

private lemma constrainedQuadMin_eq_of_kkt {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n))
    {s β : EuclideanSpace ℝ (Fin d)} (hrow : inRowSpan X s)
    (hβ : β ∈ algConstraintSet s)
    (hkkt : ∀ i : Fin d, (s i = 1 → 0 ≤ quadGrad X y β i) ∧
      (s i = -1 → quadGrad X y β i ≤ 0) ∧ (β i ≠ 0 → quadGrad X y β i = 0)) :
    constrainedQuadMin X y s = β := by
  obtain ⟨hli, _⟩ := linearIndependent_equicorrSet_of_generalPosition hgp hrow
  have hmin : IsMinOn (quadLoss X y) (algConstraintSet s) β :=
    ((isMinOn_algConstraintSet_iff_kkt X y s β).2 ⟨hβ, hkkt⟩).2
  exact (eq_constrainedQuadMin_of_isMinOn X y hli hβ hmin).symm

private lemma stepGap_eq_of_activeSet {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {β s : EuclideanSpace ℝ (Fin d)}
    {S : Finset (Fin d)} (hS : activeSet X y β = S) (hne : S.Nonempty) :
    stepGap X y β s = S.inf' hne (fun j ↦ coordHitTime (quadGrad X y β j) (s j)) := by
  rw [stepGap_def, dite_eq_left (hS ▸ hne)]
  subst hS
  rfl

private lemma s2sState_step_eq {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    {st : S2SState d} (hst : s2sState X y k = st) (hg_ne : quadGrad X y st.β ≠ 0)
    {S : Finset (Fin d)} (hact : activeSet X y st.β = S) (hne : S.Nonempty) {Δ : ℝ}
    (hΔ : S.inf' hne (fun j ↦ coordHitTime (quadGrad X y st.β j) (st.s j)) = Δ)
    {s' : EuclideanSpace ℝ (Fin d)} (hs' : st.s - Δ • quadGrad X y st.β = s')
    (hrow' : inRowSpan X s') {β' : EuclideanSpace ℝ (Fin d)} (hβ' : β' ∈ algConstraintSet s')
    (hkkt' : ∀ i : Fin d, (s' i = 1 → 0 ≤ quadGrad X y β' i) ∧
      (s' i = -1 → quadGrad X y β' i ≤ 0) ∧ (β' i ≠ 0 → quadGrad X y β' i = 0)) :
    s2sState X y (k + 1) = ⟨st.t + Δ, β', s'⟩ := by
  rw [s2sState_succ]; dsimp only
  rw [hst, ite_eq_right hg_ne, stepGap_eq_of_activeSet hact hne, hΔ, hs',
    constrainedQuadMin_eq_of_kkt hgp y hrow' hβ' hkkt']

/-- Exact trajectory of Algorithm 1 on the repaired Section 2.1 2D example:
`β₀ = (0, 0)`, `β₁ = (0.2, 0)` at `t₁ = 10`, `β₂ = (0, 1.6)` at `t₂ = 40/3`, and
`β₃ = (-0.2, 2)` at `t₃ = 140/3`, terminating in `3` steps. -/
theorem s2sState_example2d :
    (s2sState example2dMatrix example2dY 0).β = 0 ∧
      (s2sState example2dMatrix example2dY 1).t = 10 ∧
      (s2sState example2dMatrix example2dY 1).β = WithLp.toLp 2 ![(1 / 5 : ℝ), 0] ∧
      (s2sState example2dMatrix example2dY 1).s = WithLp.toLp 2 ![(1 : ℝ), 4 / 5] ∧
      (s2sState example2dMatrix example2dY 2).t = 40 / 3 ∧
      (s2sState example2dMatrix example2dY 2).β = WithLp.toLp 2 ![(0 : ℝ), 8 / 5] ∧
      (s2sState example2dMatrix example2dY 2).s = WithLp.toLp 2 ![(1 : ℝ), 1] ∧
      (s2sState example2dMatrix example2dY 3).t = 140 / 3 ∧
      (s2sState example2dMatrix example2dY 3).β = example2dBetaStar ∧
      (s2sState example2dMatrix example2dY 3).s = WithLp.toLp 2 ![(-1 : ℝ), 1] ∧
      s2sNumSteps example2dMatrix example2dY = 3 := by
  have hgp := generalPosition_example2dMatrix
  have hg0 : quadGrad example2dMatrix example2dY 0 = WithLp.toLp 2 ![(-1 / 10 : ℝ), -2 / 25] := by
    rw [quadGrad_example2d]; ext i; fin_cases i <;> norm_num
  have hg0_ne : quadGrad example2dMatrix example2dY 0 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; rw [hg0] at this; norm_num at this
  have hst1 : s2sState example2dMatrix example2dY 1 =
      ⟨10, WithLp.toLp 2 ![(1 / 5 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 4 / 5]⟩ := by
    have hact : activeSet example2dMatrix example2dY 0 = {0, 1} := by
      ext i; rw [mem_activeSet_iff, hg0]
      fin_cases i <;> exact iff_of_true (by norm_num) (by simp)
    have hs1 : (0 : EuclideanSpace ℝ (Fin 2)) - (10 : ℝ) • quadGrad example2dMatrix example2dY 0 =
        WithLp.toLp 2 ![(1 : ℝ), 4 / 5] := by
      rw [hg0]; ext i; fin_cases i <;> norm_num
    have hrow1 : inRowSpan example2dMatrix (WithLp.toLp 2 ![(1 : ℝ), 4 / 5]) := by
      rw [← hs1, zero_sub]; exact neg_smul_quadGrad_inRowSpan example2dMatrix example2dY 0 10
    refine (s2sState_step_eq hgp example2dY (s2sState_zero example2dMatrix example2dY)
      hg0_ne hact ⟨0, by simp⟩ ?_ hs1 hrow1 (β' := WithLp.toLp 2 ![(1 / 5 : ℝ), 0])
      ?_ ?_).trans ?_
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ ↦ ?_)
      · refine (Finset.inf'_le _ (Finset.mem_insert_self 0 {1})).trans_eq ?_
        simp only [coordHitTime_def, PiLp.zero_apply, mul_zero, add_zero, hg0]
        norm_num
      · fin_cases j <;>
          simp only [coordHitTime_def, PiLp.zero_apply, mul_zero, add_zero, hg0] <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> rw [quadGrad_example2d] <;> norm_num
    · congr 1; norm_num
  have hg1 : quadGrad example2dMatrix example2dY (WithLp.toLp 2 ![(1 / 5 : ℝ), 0]) =
      WithLp.toLp 2 ![(0 : ℝ), -3 / 50] := by
    rw [quadGrad_example2d]; ext i; fin_cases i <;> norm_num
  have hg1_ne : quadGrad example2dMatrix example2dY (WithLp.toLp 2 ![(1 / 5 : ℝ), 0]) ≠ 0 :=
    fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      rw [hg1] at this; norm_num at this
  have hst2 : s2sState example2dMatrix example2dY 2 =
      ⟨40 / 3, WithLp.toLp 2 ![(0 : ℝ), 8 / 5], WithLp.toLp 2 ![(1 : ℝ), 1]⟩ := by
    have hact : activeSet example2dMatrix example2dY (WithLp.toLp 2 ![(1 / 5 : ℝ), 0]) = {1} := by
      ext i; rw [mem_activeSet_iff, hg1]
      fin_cases i
      · exact iff_of_false (by norm_num) (by simp)
      · exact iff_of_true (by norm_num) (by simp)
    have hs2 : WithLp.toLp 2 ![(1 : ℝ), 4 / 5] -
        (10 / 3 : ℝ) • quadGrad example2dMatrix example2dY (WithLp.toLp 2 ![(1 / 5 : ℝ), 0]) =
        WithLp.toLp 2 ![(1 : ℝ), 1] := by
      rw [hg1]; ext i; fin_cases i <;> norm_num
    have hrow1 := (s2sState_invariants hgp example2dY 1).2.1
    rw [hst1] at hrow1
    have hrow2 : inRowSpan example2dMatrix (WithLp.toLp 2 ![(1 : ℝ), 1]) := by
      rw [← hs2, sub_eq_add_neg]
      exact inRowSpan_add example2dMatrix hrow1 (neg_smul_quadGrad_inRowSpan _ _ _ _)
    refine (s2sState_step_eq hgp example2dY hst1 hg1_ne hact ⟨1, by simp⟩ ?_ hs2 hrow2
      (β' := WithLp.toLp 2 ![(0 : ℝ), 8 / 5]) ?_ ?_).trans ?_
    · simp only [Finset.inf'_singleton, coordHitTime_def, hg1, Matrix.cons_val_one]
      rw [Real.sign_of_neg (by norm_num)]
      norm_num
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> rw [quadGrad_example2d] <;> norm_num
    · congr 1; norm_num
  have hg2 : quadGrad example2dMatrix example2dY (WithLp.toLp 2 ![(0 : ℝ), 8 / 5]) =
      WithLp.toLp 2 ![(3 / 50 : ℝ), 0] := by
    rw [quadGrad_example2d]; ext i; fin_cases i <;> norm_num
  have hg2_ne : quadGrad example2dMatrix example2dY (WithLp.toLp 2 ![(0 : ℝ), 8 / 5]) ≠ 0 :=
    fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      rw [hg2] at this; norm_num at this
  have hst3 : s2sState example2dMatrix example2dY 3 =
      ⟨140 / 3, example2dBetaStar, WithLp.toLp 2 ![(-1 : ℝ), 1]⟩ := by
    have hact : activeSet example2dMatrix example2dY (WithLp.toLp 2 ![(0 : ℝ), 8 / 5]) = {0} := by
      ext i; rw [mem_activeSet_iff, hg2]
      fin_cases i
      · exact iff_of_true (by norm_num) (by simp)
      · exact iff_of_false (by norm_num) (by simp)
    have hs3 : WithLp.toLp 2 ![(1 : ℝ), 1] -
        (100 / 3 : ℝ) • quadGrad example2dMatrix example2dY (WithLp.toLp 2 ![(0 : ℝ), 8 / 5]) =
        WithLp.toLp 2 ![(-1 : ℝ), 1] := by
      rw [hg2]; ext i; fin_cases i <;> norm_num
    have hrow2 := (s2sState_invariants hgp example2dY 2).2.1
    rw [hst2] at hrow2
    have hrow3 : inRowSpan example2dMatrix (WithLp.toLp 2 ![(-1 : ℝ), 1]) := by
      rw [← hs3, sub_eq_add_neg]
      exact inRowSpan_add example2dMatrix hrow2 (neg_smul_quadGrad_inRowSpan _ _ _ _)
    refine (s2sState_step_eq hgp example2dY hst2 hg2_ne hact ⟨0, by simp⟩ ?_ hs3 hrow3
      (β' := example2dBetaStar) ?_ ?_).trans ?_
    · simp only [Finset.inf'_singleton, coordHitTime_def, hg2, Matrix.cons_val_zero]
      rw [Real.sign_of_pos (by norm_num)]
      norm_num
    · intro i; fin_cases i <;> rw [example2dBetaStar] <;> norm_num
    · intro i; fin_cases i <;> rw [quadGrad_example2d, example2dBetaStar] <;> norm_num
    · congr 1; norm_num
  have hg3 : quadGrad example2dMatrix example2dY (s2sState example2dMatrix example2dY 3).β = 0 := by
    rw [hst3, quadGrad_example2d, example2dBetaStar]; ext i; fin_cases i <;> norm_num
  have hnum : s2sNumSteps example2dMatrix example2dY = 3 := by
    refine s2sNumSteps_eq_of_first_zero hg3 fun k hk ↦ ?_
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact hg0_ne
    · simpa [hst1] using hg1_ne
    · simpa [hst2] using hg2_ne
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnum⟩ <;> simp [hst1, hst2, hst3]

/-- Counterexample for Section 2.1 (`Sections/intuition.tex`): no `2 × 2` real matrix `X` can
satisfy `Xᵀ X = ((1, 0.2), (0.2, -0.2))` because the `(2, 2)` diagonal entry `-0.2` is strictly
negative while `(Xᵀ X)₁₁ = ∑ i, (X i 1)^2 ≥ 0`. -/
theorem erratum_2d_example_not_psd :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      Xᵀ * X = Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (1 : ℝ)
        | 0, 1 => (0.2 : ℝ)
        | 1, 0 => (0.2 : ℝ)
        | 1, 1 => (-0.2 : ℝ) := by
  rintro ⟨X, hX⟩
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hX
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h11
  nlinarith [sq_nonneg (X 0 1), sq_nonneg (X 1 1)]

end Papers.arxiv_2304_00488
