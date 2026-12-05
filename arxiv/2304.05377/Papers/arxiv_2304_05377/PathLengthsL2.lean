module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Andreas Bärmann,
   Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian
   Tschuppik, "Data-driven Distributionally Robust Optimization over Time", arXiv:2304.05377v1,
   https://arxiv.org/abs/2304.05377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05377.AmbiguitySets

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# $\ell_2$-Norm Path-Length Bounds and Erratum 3 Analysis

This module formalizes the $\ell_2$-norm ambiguity set path-length bounds of Aigner et al.
(*Data-driven Distributionally Robust Optimization over Time*, `arXiv:2304.05377v1`, Section 3.2
and Appendix A.2) together with an explicit counterexample to Erratum 3:

1. **Analytic path-length bounds**: `l2PathBound`, `l2LinearPathBound`, nonnegativity
   (`l2PathBound_nonneg`, `l2LinearPathBound_nonneg`), and sublinear `o(T)` growth rate
   (`l2PathBound_div_tendsto_zero`).
2. **Repaired consecutive-step bounds (`\label{lemma:l2_shrinking_difference}`)**:
   `lemma_l2_shrinking_difference` (exact compiled constant `4` at `t = 1`, repaired factor `8` for
   `t ≥ 2` on general center sequences) and `lemma_l2_shrinking_difference_seq` (sharp `+ √2 / t`
   step bound for `l2AmbiguitySetSeq`).
3. **Verbatim cumulative path-length theorems (`\label{lemma:all_path_lengths}` (3),
   `\label{thm:path_length_bounds}` (3))**: `lemma_all_path_lengths_l2`,
   `thm_path_length_bounds_l2`, `thm_path_length_bounds_l2_infinite`, and
   `thm_path_length_bounds_l2_iid` (simultaneous uniform inclusion + path-length bounds).
4. **Erratum 3 counterexample**: `erratum_l2_shrinking_difference_counterexample` constructs a
   genuine i.i.d. uniform binary stream on `ℕ → Fin 2` with `pStar = ![1/2, 1/2]` and `δ = 1/2`
   certifying all `1 - deltaSeq δ t` and `1 - δ` containment bounds while refuting the
   preprint's factor-`4` bound at `t = 1000` via Chebyshev's inequality.

## Main declarations

- `Papers.«arxiv-2304.05377».l2PathBound`, `Papers.«arxiv-2304.05377».l2PathBound_def`,
  `Papers.«arxiv-2304.05377».l2PathBound_nonneg`,
  `Papers.«arxiv-2304.05377».l2PathBound_div_tendsto_zero`
- `Papers.«arxiv-2304.05377».l2LinearPathBound`, `Papers.«arxiv-2304.05377».l2LinearPathBound_def`,
  `Papers.«arxiv-2304.05377».l2LinearPathBound_nonneg`
- `Papers.«arxiv-2304.05377».l2Radius_deltaSeq_eq`,
  `Papers.«arxiv-2304.05377».lemma_l2_shrinking_difference`,
  `Papers.«arxiv-2304.05377».lemma_l2_shrinking_difference_seq`
- `Papers.«arxiv-2304.05377».lemma_all_path_lengths_l2`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_l2`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_l2_infinite`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_l2_iid`
- `Papers.«arxiv-2304.05377».erratum_l2_shrinking_difference_counterexample`

## Source correspondence

Anchored to `dro_via_online_learning.tex` Section 3.2 and
`extension.tex` Appendix A.2 (all theorems formalized under standard Lean axioms):

- `lemma:l2_shrinking_difference`: `lemma_l2_shrinking_difference`,
  `lemma_l2_shrinking_difference_seq`, `erratum_l2_shrinking_difference_counterexample`
- `lemma:all_path_lengths` (3), `thm:path_length_bounds` (3): `lemma_all_path_lengths_l2`,
  `thm_path_length_bounds_l2`, `thm_path_length_bounds_l2_infinite`,
  `thm_path_length_bounds_l2_iid`

## Formalization notes

**Erratum 3 ($\ell_2$ consecutive-step triangle inequality at $t \ge 3$)**: In `extension.tex`
`\label{lemma:l2_shrinking_difference}`, bounding $\|x - p^*\|_2 \le \varepsilon_{t-1}$ omits the
factor `2` (ball diameter vs. radius). For the empirical sequence `l2AmbiguitySetSeq`, $\|x - y\|_2$
exceeds $4\sqrt{|S|\log(\pi(t-1)/\sqrt{3\delta})/(t-1)}$ at $t = 1000$ (`δ = 1/2`) with probability
exceeding $1 - 100/3996 > 1/2$ (`erratum_l2_shrinking_difference_counterexample`), while adding
$\sqrt{2}/t$ (or constant $8$ for general centers) holds and `l2PathBound`/`l2LinearPathBound`
remain valid verbatim.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2304_05377

/-! ### 1. Analytic, Empirical-Step, and Probability Helpers -/

section L2Helpers

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  have hharm := harmonic_le_one_add_log n
  have hcast : (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    simp
  rwa [← hcast]

private lemma sum_Icc_sub_two_inv_le_log {T : ℕ} (hT : 3 ≤ T) :
    ∑ t ∈ Finset.Icc 3 T, ((t - 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (T : ℝ) := by
  have hbij :
      ∑ t ∈ Finset.Icc 3 T, ((t - 1 : ℕ) : ℝ)⁻¹ = ∑ k ∈ Finset.Icc 2 (T - 1), (k : ℝ)⁻¹ :=
    Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ by rw [Finset.mem_Icc] at ht ⊢; omega)
      (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  have hsplit : Finset.Icc 1 (T - 1) = insert 1 (Finset.Icc 2 (T - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum1 := sum_Icc_inv_le_one_add_log (T - 1)
  rw [hsplit, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 (T - 1))] at hsum1
  have hlog : Real.log ((T - 1 : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ T - 1))
      (by exact_mod_cast Nat.sub_le T 1)
  rw [hbij]; norm_num at hsum1; linarith

private lemma sum_range_inv_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
      if n = 0 then 0 else 2 * Real.sqrt (n : ℝ) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
    have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hs_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1
    have hs_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [zero_add, Nat.cast_one, Real.sqrt_one, inv_one]; norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_pos.ne')] at ih
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt hk1.le]; push_cast; ring
      have hdiff_prod : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        linear_combination hsq1 - Real.sq_sqrt hkn
      have h1 : 1 ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.sqrt ((k + 1 : ℕ) : ℝ) +
          Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) (sub_nonneg.mpr hs_le)
        linarith
      have hstep : (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        rw [← one_div, div_le_iff₀ hs_pos]; linarith
      linarith

private lemma sum_Icc_sub_two_inv_sqrt_le_two_sub {T : ℕ} (hT : 3 ≤ T) :
    ∑ t ∈ Finset.Icc 3 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * Real.sqrt (T : ℝ) - 2 := by
  have hsplit : Finset.Icc 2 T = insert 2 (Finset.Icc 3 T) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hbij : ∑ t ∈ Finset.Icc 2 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ =
      ∑ k ∈ Finset.range (T - 1), (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ :=
    Finset.sum_bij (fun t _ ↦ t - 2)
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega)
      (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
      (fun k hk ↦ ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega,
        by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht; rw [show t - 2 + 1 = t - 1 by omega])
  have hbase := sum_range_inv_sqrt_le (T - 1)
  rw [ite_eq_right_iff.mpr (by omega), ← hbij, hsplit,
    Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 T)] at hbase
  have hle : Real.sqrt ((T - 1 : ℕ) : ℝ) ≤ Real.sqrt (T : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le T 1)
  norm_num at hbase; linarith

private lemma sum_Icc_inv_sqrt_ge_two_sub {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (a : ℝ)) ≤
      ∑ k ∈ Finset.Icc a b, (Real.sqrt (k : ℝ))⁻¹ := by
  have hstep_base : ∀ m : ℕ, 1 ≤ m →
      2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) ≤ (Real.sqrt (m : ℝ))⁻¹ := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
      rw [Real.sq_sqrt hm1.le]; push_cast; ring
    have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      linear_combination hsq1 - Real.sq_sqrt hm_pos.le
    have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have h1 : 2 * Real.sqrt (m : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith : 2 * Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))
        (sub_nonneg.mpr hle)
      linarith
    rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hm_pos)]; linarith
  induction b, hab using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton]; exact hstep_base a ha
  | succ k hk ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc a k)]
    have hs := hstep_base (k + 1) (by omega)
    rw [show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) by push_cast; ring] at hs ⊢
    linarith

private lemma sum_Icc_inv_mul_sqrt_sub_one_le_two (T : ℕ) :
    ∑ t ∈ Finset.Icc 3 T, ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤ 2 := by
  rcases lt_or_ge T 3 with hT3 | hT3
  · simp [Finset.Icc_eq_empty (by omega : ¬ 3 ≤ T)]
  · have hterm : ∀ t ∈ Finset.Icc 3 T, ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤
        2 * ((Real.sqrt ((t - 2 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) := fun t ht ↦ by
      have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
      have ht2_pos : (0 : ℝ) < ((t - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 2)
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      have hs2 : 0 < Real.sqrt ((t - 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr ht2_pos
      have hs1 : 0 < Real.sqrt ((t - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr ht1_pos
      have hs_le : Real.sqrt ((t - 2 : ℕ) : ℝ) ≤ Real.sqrt ((t - 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : t - 2 ≤ t - 1))
      have hsq1 : Real.sqrt ((t - 1 : ℕ) : ℝ) ^ 2 = ((t - 2 : ℕ) : ℝ) + 1 := by
        rw [Real.sq_sqrt ht1_pos.le, show (t - 1 : ℕ) = (t - 2) + 1 by omega]; push_cast; ring
      have hdiff : (Real.sqrt ((t - 1 : ℕ) : ℝ) - Real.sqrt ((t - 2 : ℕ) : ℝ)) *
          (Real.sqrt ((t - 1 : ℕ) : ℝ) + Real.sqrt ((t - 2 : ℕ) : ℝ)) = 1 := by
        linear_combination hsq1 - Real.sq_sqrt ht2_pos.le
      have hprod_le : Real.sqrt ((t - 2 : ℕ) : ℝ) *
          (Real.sqrt ((t - 1 : ℕ) : ℝ) + Real.sqrt ((t - 2 : ℕ) : ℝ)) ≤ 2 * (t : ℝ) := by
        have ht1_le_t : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
        have hmul := mul_le_mul hs_le (by linarith : Real.sqrt ((t - 1 : ℕ) : ℝ) +
          Real.sqrt ((t - 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((t - 1 : ℕ) : ℝ)) (by positivity) hs1.le
        have hsq : Real.sqrt ((t - 1 : ℕ) : ℝ) * (2 * Real.sqrt ((t - 1 : ℕ) : ℝ)) =
            2 * ((t - 1 : ℕ) : ℝ) := by
          rw [show Real.sqrt ((t - 1 : ℕ) : ℝ) * (2 * Real.sqrt ((t - 1 : ℕ) : ℝ)) =
            2 * Real.sqrt ((t - 1 : ℕ) : ℝ) ^ 2 by ring, Real.sq_sqrt ht1_pos.le]
        linarith
      have hnum_le : Real.sqrt ((t - 2 : ℕ) : ℝ) ≤
          2 * (t : ℝ) * (Real.sqrt ((t - 1 : ℕ) : ℝ) - Real.sqrt ((t - 2 : ℕ) : ℝ)) := by
        rw [← mul_le_mul_iff_left₀ (by positivity : 0 < Real.sqrt ((t - 1 : ℕ) : ℝ) +
          Real.sqrt ((t - 2 : ℕ) : ℝ))]
        have hr : 2 * (t : ℝ) * (Real.sqrt ((t - 1 : ℕ) : ℝ) - Real.sqrt ((t - 2 : ℕ) : ℝ)) *
            (Real.sqrt ((t - 1 : ℕ) : ℝ) + Real.sqrt ((t - 2 : ℕ) : ℝ)) = 2 * (t : ℝ) := by
          linear_combination (2 * (t : ℝ)) * hdiff
        linarith
      rw [show 2 * ((Real.sqrt ((t - 2 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) =
          2 * (Real.sqrt ((t - 1 : ℕ) : ℝ) - Real.sqrt ((t - 2 : ℕ) : ℝ)) /
            (Real.sqrt ((t - 2 : ℕ) : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ)) by
          field_simp [hs2.ne', hs1.ne'], ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hs1.le]
    have htel : ∑ t ∈ Finset.Icc 3 T,
        ((Real.sqrt ((t - 2 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) =
          1 - (Real.sqrt ((T - 1 : ℕ) : ℝ))⁻¹ := by
      clear hterm
      induction T, hT3 using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc 3 k), ih,
          show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega]; ring
    calc ∑ t ∈ Finset.Icc 3 T, ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹
        ≤ 2 * ∑ t ∈ Finset.Icc 3 T,
            ((Real.sqrt ((t - 2 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ = 2 * (1 - (Real.sqrt ((T - 1 : ℕ) : ℝ))⁻¹) := by rw [htel]
      _ ≤ 2 := by nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg ((T - 1 : ℕ) : ℝ))]

private lemma sum_Icc_inv_sq_le_half (T : ℕ) :
    ∑ t ∈ Finset.Icc 3 T, ((t : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
  rcases lt_or_ge T 3 with hT3 | hT3
  · simp [Finset.Icc_eq_empty (by omega : ¬ 3 ≤ T)]
  · have hterm : ∀ t ∈ Finset.Icc 3 T, ((t : ℝ) ^ 2)⁻¹ ≤ ((t - 1 : ℕ) : ℝ)⁻¹ - (t : ℝ)⁻¹ := by
      intro t ht
      have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        have h : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast (by omega : (t - 1) + 1 = t)
        linarith
      rw [show ((t - 1 : ℕ) : ℝ)⁻¹ - (t : ℝ)⁻¹ = 1 / (((t - 1 : ℕ) : ℝ) * (t : ℝ)) by
        rw [hcast]; field_simp [ht_pos.ne', (show (t : ℝ) - 1 ≠ 0 by linarith)]; ring,
        ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hle : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
      nlinarith [ht1_pos, ht_pos]
    have htel : ∑ t ∈ Finset.Icc 3 T, (((t - 1 : ℕ) : ℝ)⁻¹ - (t : ℝ)⁻¹) = 1 / 2 - (T : ℝ)⁻¹ := by
      clear hterm
      induction T, hT3 using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc 3 k), ih, Nat.add_sub_cancel]
        ring
    calc ∑ t ∈ Finset.Icc 3 T, ((t : ℝ) ^ 2)⁻¹
        ≤ ∑ t ∈ Finset.Icc 3 T, (((t - 1 : ℕ) : ℝ)⁻¹ - (t : ℝ)⁻¹) := Finset.sum_le_sum hterm
      _ = 1 / 2 - (T : ℝ)⁻¹ := htel
      _ ≤ 1 / 2 := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) T)]

private lemma log_mul_div_antitoneOn {a : ℝ} (ha : Real.exp 1 ≤ 3 * a) :
    AntitoneOn (fun u : ℝ ↦ Real.log (a * u) / u) (Set.Ici 3) := by
  have ha_pos : 0 < a := by have he := Real.exp_pos 1; linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.log (a * u) / u) (Set.Ici 3) := fun u hu ↦ by
    have hu0 : u ≠ 0 := by rw [Set.mem_Ici] at hu; linarith
    exact (((continuousAt_const.mul continuousAt_id).log (mul_ne_zero ha_pos.ne' hu0)).div
      continuousAt_id hu0).continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 3) hcont
    (f' := fun u ↦ (1 - Real.log (a * u)) / u ^ 2) ?_ ?_
  · intro u hu; rw [interior_Ici, Set.mem_Ioi] at hu; have hu0 : u ≠ 0 := by linarith
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (a * t)) (1 / u) u :=
      ((Real.hasDerivAt_log (mul_ne_zero ha_pos.ne' hu0)).comp u
        (by simpa using (hasDerivAt_id u).const_mul a)).congr_deriv
        (by field_simp [ha_pos.ne', hu0])
    exact ((hd_log.div (hasDerivAt_id' u) hu0).congr_deriv (by field_simp [hu0])).hasDerivWithinAt
  · intro u hu; rw [interior_Ici, Set.mem_Ioi] at hu
    have hlog : 1 ≤ Real.log (a * u) :=
      Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) (ha.trans (by nlinarith))
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog) (sq_nonneg u)

private lemma log_mul_div_le_of_le {a : ℝ} (ha : 9 / 8 ≤ a) {m n : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    Real.log (a * (n : ℝ)) / (n : ℝ) ≤ Real.log (a * (m : ℝ)) / (m : ℝ) := by
  have hexp3 : Real.exp 1 ≤ 3 * a := by have := Real.exp_one_lt_d9; linarith
  have hanti := log_mul_div_antitoneOn hexp3
  have h3_le : ∀ {k : ℕ}, 3 ≤ k →
      Real.log (a * (k : ℝ)) / (k : ℝ) ≤ Real.log (a * 3) / 3 := fun {k} hk ↦
    hanti (by simp : (3 : ℝ) ∈ Set.Ici 3) (by rw [Set.mem_Ici]; exact_mod_cast hk)
      (by exact_mod_cast hk)
  have h3_to_2 : Real.log (a * 3) / 3 ≤ Real.log (a * 2) / 2 := by
    have hlog := Real.log_le_log (by positivity)
      (by nlinarith [sq_nonneg a] : (a * 3) ^ 2 ≤ (a * 2) ^ 3)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  rcases Nat.lt_or_ge m 3 with hm2 | hm3
  · obtain rfl : m = 2 := by omega
    rcases Nat.lt_or_ge n 3 with hn2 | hn3
    · obtain rfl : n = 2 := by omega
      exact le_rfl
    · exact (h3_le hn3).trans (by norm_num at h3_to_2 ⊢; exact h3_to_2)
  · exact hanti (by rw [Set.mem_Ici]; exact_mod_cast hm3)
      (by rw [Set.mem_Ici]; exact_mod_cast hm3.trans hmn) (by exact_mod_cast hmn)

private lemma log_two_div_deltaSeq_eq {δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) :
    Real.log (2 / deltaSeq δ t) = 2 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (3 * δ)) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have harg : 2 / deltaSeq δ t = (Real.pi * (t : ℝ) / Real.sqrt (3 * δ)) ^ 2 := by
    rw [deltaSeq_def, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hδ.ne', ht_pos.ne', Real.pi_ne_zero]; norm_num
  rw [harg, Real.log_pow]; norm_num

private lemma nine_div_eight_le_pi_div_sqrt_three_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    9 / 8 ≤ Real.pi / Real.sqrt (3 * δ) := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hs_le : Real.sqrt (3 * δ) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by linarith)
  have hsq : (9 / 8 * Real.sqrt 3) ^ 2 < Real.pi ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [Real.pi_gt_three]
  nlinarith [Real.pi_pos, Real.sqrt_nonneg 3]

private lemma half_lt_log_pi_div_sqrt_three_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 / 2 < Real.log (Real.pi / Real.sqrt (3 * δ)) := by
  have hpow : Real.exp 1 < (Real.pi / Real.sqrt (3 * δ)) ^ 2 := by
    have hge : Real.pi / Real.sqrt 3 ≤ Real.pi / Real.sqrt (3 * δ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith))
    have hsq_ge : 3 < (Real.pi / Real.sqrt 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), lt_div_iff₀ (by norm_num)]
      nlinarith [Real.pi_gt_three]
    linarith [Real.exp_one_lt_d9, pow_le_pow_left₀ (by positivity) hge 2]
  have hlog := Real.log_lt_log (Real.exp_pos 1) hpow
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma tendsto_log_mul_add_div_atTop (A B : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℕ ↦ A * Real.log (c * (T : ℝ)) * (B + Real.log (T : ℝ)) / (T : ℝ))
      atTop (𝓝 0) := by
  have ht_div : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun T ↦ by simp)
  have ht_sq : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) ^ 2 / (T : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
        |>.comp tendsto_natCast_atTop_atTop).pow 2
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]
    norm_num
  have h1 : Tendsto (fun T : ℕ ↦ A * Real.log c * B * ((1 : ℝ) / (T : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := A * Real.log c * B)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hsum := (h1.add (by simpa using ht_div.const_mul (A * (Real.log c + B)))).add
    (by simpa using ht_sq.const_mul A)
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [Real.log_mul hc.ne' hT_pos.ne']; ring

private lemma empiricalDist_sub_succ_eq {Ω S : Type*} [DecidableEq S]
    (X : ℕ → Ω → S) {m : ℕ} (hm : 1 ≤ m) (ω : Ω) :
    empiricalDist X m ω - empiricalDist X (m + 1) ω =
      ((m + 1 : ℕ) : ℝ)⁻¹ •
        (empiricalDist X m ω - fun s ↦ if X m ω = s then (1 : ℝ) else 0) := by
  ext s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, empiricalDist_def,
    ProbabilityTheory.empiricalFreq_def]
  have hsplit : (∑ k : Fin (m + 1), if X (k : ℕ) ω = s then (1 : ℝ) else 0) =
      (∑ k : Fin m, if X (k : ℕ) ω = s then (1 : ℝ) else 0) +
        (if X m ω = s then (1 : ℝ) else 0) := by
    rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsplit]; push_cast at hm1_ne ⊢; field_simp [hm_ne, hm1_ne]; ring

private lemma empiricalDist_step_l2Norm_le {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) {t : ℕ} (ht : 2 ≤ t) (ω : Ω) :
    l2Norm (empiricalDist X (t - 1) ω - empiricalDist X t ω) ≤ Real.sqrt 2 / (t : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hm : 1 ≤ m := by omega
  rw [Nat.succ_sub_one, empiricalDist_sub_succ_eq X hm ω]
  have hnorm_smul : ∀ (a : ℝ) (q : S → ℝ), l2Norm (a • q) = |a| * l2Norm q := fun a q ↦ by
    rw [l2Norm_def, l2Norm_def]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq_eq_abs]
  rw [hnorm_smul, abs_of_nonneg (by positivity)]
  have h1 := empiricalDist_mem_probSimplex X hm ω
  have h2 : (fun s : S ↦ if X m ω = s then (1 : ℝ) else 0) ∈ probSimplex S := by
    simpa only [eq_comm] using single_mem_probSimplex (X m ω)
  calc ((m + 1 : ℕ) : ℝ)⁻¹ * l2Norm (empiricalDist X m ω - fun s ↦ if X m ω = s then 1 else 0)
      ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left (l2Norm_sub_le_sqrt_two h1 h2) (by positivity)
    _ = Real.sqrt 2 / ((m + 1 : ℕ) : ℝ) := by ring

private lemma l2Norm_sub_eq_zero_of_card_le_one {S : Type*} [Fintype S] (hS : Fintype.card S ≤ 1)
    {x y : S → ℝ} (hx : x ∈ probSimplex S) (hy : y ∈ probSimplex S) :
    l2Norm (x - y) = 0 := by
  have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS
  have heq : x = y := funext fun s ↦ by
    have hs : ∀ f : S → ℝ, f s = ∑ t : S, f t := fun f ↦
      (Finset.sum_eq_single s (fun t _ hts ↦ absurd (Subsingleton.elim t s) hts)
        (fun h ↦ absurd (Finset.mem_univ s) h)).symm
    rw [hs x, hs y, hx.2, hy.2]
  simp [heq]

private lemma fin2_uniform_iid_space :
    ∃ (μ : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure μ),
      (∀ k : ℕ, Measurable (fun ω : ℕ → Fin 2 ↦ ω k)) ∧
      iIndepFun (fun k (ω : ℕ → Fin 2) ↦ ω k) μ ∧
      (![(1 / 2 : ℝ), 1 / 2] ∈ probSimplex (Fin 2)) ∧
      (∀ k (s : Fin 2), μ.real {ω | ω k = s} = (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) s) := by
  let ν : Measure (Fin 2) := MeasureTheory.uniformProbMeasure (id : Fin 2 → Fin 2)
  have hν_prob : IsProbabilityMeasure ν :=
    MeasureTheory.isProbabilityMeasure_uniformProbMeasure id
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hν_sing : ∀ s : Fin 2, ν.real {s} = 1 / 2 := fun s ↦ by
    dsimp only [ν]
    rw [measureReal_def, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    fin_cases s <;> simp
  have hlaw : ∀ k (s : Fin 2),
      μ.real {ω | ω k = s} = (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) s := fun k s ↦ by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k
    have hpre : ({ω : ℕ → Fin 2 | ω k = s} : Set (ℕ → Fin 2)) =
        (fun ω : ℕ → Fin 2 ↦ ω k) ⁻¹' ({s} : Set (Fin 2)) := by rfl
    rw [hpre, measureReal_def,
      hmp.measure_preimage (measurableSet_singleton s).nullMeasurableSet,
      ← measureReal_def, hν_sing s]
    fin_cases s <;> norm_num
  exact ⟨μ, inferInstance, fun k ↦ measurable_pi_apply k,
    iIndepFun_infinitePi (X := fun _ (s : Fin 2) ↦ s) (fun _ ↦ measurable_id),
    ⟨fun s ↦ by fin_cases s <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, hlaw⟩

end L2Helpers

/-! ### 2. $\ell_2$-Norm Path-Length Bounds and Erratum 3 -/

section L2PathLengths

private lemma half_lt_log_pi_mul_k_div_sqrt_three {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    1 / 2 < Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ)) :=
  (half_lt_log_pi_div_sqrt_three_mul hδ0 hδ1).trans_le (Real.log_le_log
    (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hk))
      (Real.sqrt_nonneg _)))

/-- Quadratic path-length bound `h(T)` for $\ell_2$-norm ambiguity sets:
`8 |S| log (π T / √(3 δ)) * (2 + log T)`. -/
def l2PathBound (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) : ℝ :=
  8 * (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (3 * δ)) *
    (2 + Real.log (T : ℝ))

/-- Definitional equation for `l2PathBound`. -/
theorem l2PathBound_def (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) :
    l2PathBound S δ T =
      8 * (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (3 * δ)) *
        (2 + Real.log (T : ℝ)) := by rfl

/-- Nonnegativity of `l2PathBound S δ T` for `0 < δ < 1` and `1 ≤ T`. -/
theorem l2PathBound_nonneg (S : Type*) [Fintype S] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {T : ℕ} (hT : 1 ≤ T) : 0 ≤ l2PathBound S δ T := by
  have hlog_c := (half_lt_log_pi_mul_k_div_sqrt_three hδ0 hδ1 hT).le
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  rw [l2PathBound_def]; positivity

/-- Sublinear growth `l2PathBound S δ T / T → 0` as `T → ∞`. -/
theorem l2PathBound_div_tendsto_zero (S : Type*) [Fintype S] {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun T : ℕ ↦ l2PathBound S δ T / (T : ℝ)) atTop (𝓝 0) := by
  have heq : (fun T : ℕ ↦ l2PathBound S δ T / (T : ℝ)) = fun T : ℕ ↦
      (8 * (Fintype.card S : ℝ)) * Real.log ((Real.pi / Real.sqrt (3 * δ)) * (T : ℝ)) *
        (2 + Real.log (T : ℝ)) / (T : ℝ) := by ext T; rw [l2PathBound_def, div_mul_eq_mul_div]
  rw [heq]; exact tendsto_log_mul_add_div_atTop (8 * (Fintype.card S : ℝ)) 2
    (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))

/-- Linear path-length bound `h'(T)` for $\ell_2$-norm ambiguity sets:
`8 √(|S| T log (π T / √(3 δ)))`. -/
def l2LinearPathBound (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) : ℝ :=
  8 * Real.sqrt ((Fintype.card S : ℝ) * (T : ℝ) *
    Real.log (Real.pi * (T : ℝ) / Real.sqrt (3 * δ)))

/-- Definitional equation for `l2LinearPathBound`. -/
theorem l2LinearPathBound_def (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) :
    l2LinearPathBound S δ T =
      8 * Real.sqrt ((Fintype.card S : ℝ) * (T : ℝ) *
        Real.log (Real.pi * (T : ℝ) / Real.sqrt (3 * δ))) := by rfl

/-- Nonnegativity of `l2LinearPathBound S δ T`. -/
theorem l2LinearPathBound_nonneg (S : Type*) [Fintype S] (δ : ℝ) (T : ℕ) :
    0 ≤ l2LinearPathBound S δ T := by rw [l2LinearPathBound_def]; positivity

/-- Exact simplification of `l2Radius S t (deltaSeq δ t)` for `0 < δ` and `1 ≤ t`. -/
theorem l2Radius_deltaSeq_eq (S : Type*) [Fintype S] {δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) :
    l2Radius S t (deltaSeq δ t) =
      2 * Real.sqrt ((Fintype.card S : ℝ) *
        Real.log (Real.pi * (t : ℝ) / Real.sqrt (3 * δ)) / (t : ℝ)) := by
  rw [l2Radius_def, log_two_div_deltaSeq_eq hδ ht]
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have harg : 2 * (Fintype.card S : ℝ) * (2 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (3 * δ))) /
      (t : ℝ) = 4 * ((Fintype.card S : ℝ) *
        Real.log (Real.pi * (t : ℝ) / Real.sqrt (3 * δ)) / (t : ℝ)) := by ring
  rw [harg, Real.sqrt_mul (by norm_num), ← hsqrt4]

private lemma l2_step_diff_base {S : Type*} [Fintype S] (hS : ¬ Fintype.card S ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x y : S → ℝ} (hx : x ∈ probSimplex S)
    (hy : y ∈ probSimplex S) :
    l2Norm (x - y) ≤
      4 * Real.sqrt ((Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (3 * δ))) := by
  have hS2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast (by omega : 2 ≤ Fintype.card S)
  have hgt1 : 1 < (Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (3 * δ)) := by
    nlinarith [half_lt_log_pi_div_sqrt_three_mul hδ0 hδ1]
  have hs : 1 < Real.sqrt ((Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (3 * δ))) :=
    (Real.sqrt_one.symm).trans_lt (Real.sqrt_lt_sqrt (by norm_num) hgt1)
  have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact (l2Norm_sub_le_sqrt_two hx hy).trans (by linarith)

private lemma l2_step_diff_of_mem_pStar {S : Type*} [Fintype S] (pHat : ℕ → S → ℝ)
    {pStar : S → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ} (ht : 2 ≤ t)
    (hp1 : pStar ∈ l2AmbiguitySet (pHat (t - 1)) (l2Radius S (t - 1) (deltaSeq δ (t - 1))))
    (hp2 : pStar ∈ l2AmbiguitySet (pHat t) (l2Radius S t (deltaSeq δ t)))
    {x y : S → ℝ}
    (hx : x ∈ l2AmbiguitySet (pHat (t - 1)) (l2Radius S (t - 1) (deltaSeq δ (t - 1))))
    (hy : y ∈ l2AmbiguitySet (pHat t) (l2Radius S t (deltaSeq δ t))) :
    l2Norm (x - y) ≤
      8 * Real.sqrt ((Fintype.card S : ℝ) *
        Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) / ((t - 1 : ℕ) : ℝ)) := by
  have hx_simp := l2AmbiguitySet_subset_probSimplex _ _ hx
  have hy_simp := l2AmbiguitySet_subset_probSimplex _ _ hy
  by_cases hS : Fintype.card S ≤ 1
  · rw [l2Norm_sub_eq_zero_of_card_le_one hS hx_simp hy_simp]; positivity
  · rcases eq_or_lt_of_le ht with rfl | ht3
    · simp only [Nat.reduceSub, Nat.cast_one, mul_one, div_one]
      have hbd := l2_step_diff_base hS hδ0 hδ1 hx_simp hy_simp
      linarith [Real.sqrt_nonneg ((Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (3 * δ)))]
    · have ht1_ge2 : 2 ≤ t - 1 := by omega
      have ht1_pos : 1 ≤ t - 1 := by omega
      have ht_pos : 1 ≤ t := by omega
      have hx_p : l2Norm (x - pStar) ≤ 2 * l2Radius S (t - 1) (deltaSeq δ (t - 1)) := by
        calc l2Norm (x - pStar)
            ≤ l2Norm (x - pHat (t - 1)) + l2Norm (pHat (t - 1) - pStar) := l2Norm_sub_le _ _ _
          _ = l2Norm (x - pHat (t - 1)) + l2Norm (pStar - pHat (t - 1)) := by
              rw [l2Norm_sub_comm (pHat (t - 1)) pStar]
          _ ≤ 2 * l2Radius S (t - 1) (deltaSeq δ (t - 1)) := by linarith [hx.2, hp1.2]
      have hp_y : l2Norm (pStar - y) ≤ 2 * l2Radius S t (deltaSeq δ t) := by
        calc l2Norm (pStar - y)
            ≤ l2Norm (pStar - pHat t) + l2Norm (pHat t - y) := l2Norm_sub_le _ _ _
          _ = l2Norm (pStar - pHat t) + l2Norm (y - pHat t) := by
              rw [l2Norm_sub_comm (pHat t) y]
          _ ≤ 2 * l2Radius S t (deltaSeq δ t) := by linarith [hp2.2, hy.2]
      have hmono := log_mul_div_le_of_le (nine_div_eight_le_pi_div_sqrt_three_mul hδ0 hδ1)
        ht1_ge2 (by omega : t - 1 ≤ t)
      have hmono' :
          Real.log (Real.pi * (t : ℝ) / Real.sqrt (3 * δ)) / (t : ℝ) ≤
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) / ((t - 1 : ℕ) : ℝ) := by
        simpa [mul_div_right_comm] using hmono
      have hrad_le : l2Radius S t (deltaSeq δ t) ≤ l2Radius S (t - 1) (deltaSeq δ (t - 1)) := by
        rw [l2Radius_deltaSeq_eq S hδ0 ht_pos, l2Radius_deltaSeq_eq S hδ0 ht1_pos]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
        simpa [mul_div_assoc'] using
          mul_le_mul_of_nonneg_left hmono' (Nat.cast_nonneg (Fintype.card S))
      calc l2Norm (x - y)
          ≤ l2Norm (x - pStar) + l2Norm (pStar - y) := l2Norm_sub_le _ _ _
        _ ≤ 4 * l2Radius S (t - 1) (deltaSeq δ (t - 1)) := by linarith
        _ = 8 * Real.sqrt ((Fintype.card S : ℝ) *
              Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) /
              ((t - 1 : ℕ) : ℝ)) := by rw [l2Radius_deltaSeq_eq S hδ0 ht1_pos]; ring

/-- **Repaired consecutive $\ell_2$-norm distance bound for general center sequences**
(`\label{lemma:l2_shrinking_difference}`): with probability at least `1 - δ`, `‖x - y‖₂` satisfies
the exact compiled `t = 1` bound `4 √(|S| log(π / √(3 δ)))` for `x ∈ P_0, y ∈ P_1` and the repaired
`t ≥ 2` bound `8 √(|S| log(π (t - 1) / √(3 δ)) / (t - 1))` for `x ∈ P_{t-1}, y ∈ P_t` (where factor
`8` corrects the omitted diameter factor of `2` in the source proof for `t ≥ 2`). -/
theorem lemma_l2_shrinking_difference {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ)
    (P : ℕ → Ω → Set (S → ℝ)) (hP0 : ∀ ω, P 0 ω = probSimplex S)
    (hPt_def : ∀ t : ℕ, 1 ≤ t → ∀ ω,
      P t ω = l2AmbiguitySet (pHat t ω) (l2Radius S t (deltaSeq δ t)))
    (hmeas : ∀ t ∈ Finset.Icc 1 T, NullMeasurableSet {ω | pStar ∈ P t ω} μ)
    (hPt : ∀ t ∈ Finset.Icc 1 T, 1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ P t ω}) :
    1 - δ ≤ μ.real {ω |
      (∀ x ∈ P 0 ω, ∀ y ∈ P 1 ω,
        l2Norm (x - y) ≤
          4 * Real.sqrt ((Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (3 * δ)))) ∧
      (∀ t ∈ Finset.Icc 2 T,
        ∀ x ∈ P (t - 1) ω, ∀ y ∈ P t ω,
          l2Norm (x - y) ≤
            8 * Real.sqrt ((Fintype.card S : ℝ) *
              Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) /
              ((t - 1 : ℕ) : ℝ)))} := by
  refine (lemma_union_bound_finite hδ0.le T hP0 hpStar hmeas hPt).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine ⟨fun x hx y hy ↦ ?_, fun t ht x hx y hy ↦ ?_⟩
  · have hx_simp : x ∈ probSimplex S := hP0 ω ▸ hx
    have hy_simp : y ∈ probSimplex S := by
      rw [hPt_def 1 le_rfl ω] at hy; exact l2AmbiguitySet_subset_probSimplex _ _ hy
    by_cases hS : Fintype.card S ≤ 1
    · rw [l2Norm_sub_eq_zero_of_card_le_one hS hx_simp hy_simp]; positivity
    · exact l2_step_diff_base hS hδ0 hδ1 hx_simp hy_simp
  · have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hp1 := hω (t - 1) (by omega)
    have hp2 := hω t htT
    rw [hPt_def (t - 1) (by omega) ω] at hx hp1
    rw [hPt_def t (by omega) ω] at hy hp2
    exact l2_step_diff_of_mem_pStar (fun k ↦ pHat k ω) hδ0 hδ1 ht2 hp1 hp2 hx hy

/-- **Sharp consecutive $\ell_2$-norm step bound for the empirical ambiguity sequence**
`l2AmbiguitySetSeq X δ`: holds deterministically for all `ω`, with `+ √2 / t` repairing
`\label{lemma:l2_shrinking_difference}` for `t ≥ 3`. -/
theorem lemma_l2_shrinking_difference_seq {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ω : Ω) :
    (∀ x ∈ l2AmbiguitySetSeq X δ 0 ω, ∀ y ∈ l2AmbiguitySetSeq X δ 1 ω,
      l2Norm (x - y) ≤
        4 * Real.sqrt ((Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (3 * δ)))) ∧
    (∀ {t : ℕ}, 2 ≤ t → ∀ x ∈ l2AmbiguitySetSeq X δ (t - 1) ω, ∀ y ∈ l2AmbiguitySetSeq X δ t ω,
      l2Norm (x - y) ≤
        4 * Real.sqrt ((Fintype.card S : ℝ) *
          Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) /
          ((t - 1 : ℕ) : ℝ)) +
          Real.sqrt 2 / (t : ℝ)) := by
  refine ⟨fun x hx y hy ↦ ?_, fun {t} ht x hx y hy ↦ ?_⟩
  · have hx_simp := l2AmbiguitySetSeq_subset_probSimplex X δ 0 ω hx
    have hy_simp := l2AmbiguitySetSeq_subset_probSimplex X δ 1 ω hy
    by_cases hS : Fintype.card S ≤ 1
    · rw [l2Norm_sub_eq_zero_of_card_le_one hS hx_simp hy_simp]; positivity
    · exact l2_step_diff_base hS hδ0 hδ1 hx_simp hy_simp
  · have hx_simp := l2AmbiguitySetSeq_subset_probSimplex X δ (t - 1) ω hx
    have hy_simp := l2AmbiguitySetSeq_subset_probSimplex X δ t ω hy
    by_cases hS : Fintype.card S ≤ 1
    · rw [l2Norm_sub_eq_zero_of_card_le_one hS hx_simp hy_simp]; positivity
    · rcases eq_or_lt_of_le ht with rfl | ht3
      · simp only [Nat.reduceSub, Nat.cast_one, mul_one, div_one]
        linarith [l2_step_diff_base hS hδ0 hδ1 hx_simp hy_simp, Real.sqrt_nonneg 2]
      · have ht1_ge2 : 2 ≤ t - 1 := by omega
        have ht1_pos : 1 ≤ t - 1 := by omega
        have ht_pos : 1 ≤ t := by omega
        rw [l2AmbiguitySetSeq_def, ite_eq_right_iff.mpr (by omega), mem_l2AmbiguitySet_iff] at hx
        rw [l2AmbiguitySetSeq_def, ite_eq_right_iff.mpr (by omega), mem_l2AmbiguitySet_iff] at hy
        have hmono' : Real.log (Real.pi * (t : ℝ) / Real.sqrt (3 * δ)) / (t : ℝ) ≤
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) / ((t - 1 : ℕ) : ℝ) := by
          simpa [mul_div_right_comm] using log_mul_div_le_of_le
            (nine_div_eight_le_pi_div_sqrt_three_mul hδ0 hδ1) ht1_ge2 (by omega : t - 1 ≤ t)
        have hrad_le : l2Radius S t (deltaSeq δ t) ≤ l2Radius S (t - 1) (deltaSeq δ (t - 1)) := by
          rw [l2Radius_deltaSeq_eq S hδ0 ht_pos, l2Radius_deltaSeq_eq S hδ0 ht1_pos]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
          simpa [mul_div_assoc'] using
            mul_le_mul_of_nonneg_left hmono' (Nat.cast_nonneg (Fintype.card S))
        have htri : l2Norm (x - y) ≤ l2Norm (x - empiricalDist X (t - 1) ω) +
            l2Norm (empiricalDist X (t - 1) ω - empiricalDist X t ω) +
            l2Norm (y - empiricalDist X t ω) := by
          rw [l2Norm_sub_comm y (empiricalDist X t ω)]
          have h1 := l2Norm_sub_le x (empiricalDist X (t - 1) ω) y
          have h2 := l2Norm_sub_le (empiricalDist X (t - 1) ω) (empiricalDist X t ω) y; linarith
        have hstep := empiricalDist_step_l2Norm_le X ht ω
        have hsum_r : 2 * l2Radius S (t - 1) (deltaSeq δ (t - 1)) =
            4 * Real.sqrt ((Fintype.card S : ℝ) *
              Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) /
              ((t - 1 : ℕ) : ℝ)) := by rw [l2Radius_deltaSeq_eq S hδ0 ht1_pos]; ring
        linarith [hx.2, hy.2]

private lemma l2_quad_path_le_of_mem {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) (ω : Ω)
    {pt qt : ℕ → EuclideanSpace ℝ S}
    (hmem : ∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
      WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) :
    ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ l2PathBound S δ T := by
  by_cases hS : Fintype.card S ≤ 1
  · have hzero : ∀ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 = 0 := fun t ht ↦ by
      have hmt := hmem t ht
      rw [norm_eq_l2Norm, WithLp.ofLp_sub, l2Norm_sub_eq_zero_of_card_le_one hS
        (l2AmbiguitySetSeq_subset_probSimplex _ _ _ _ hmt.1)
        (l2AmbiguitySetSeq_subset_probSimplex _ _ _ _ hmt.2)]; norm_num
    rw [Finset.sum_eq_zero hzero]; exact l2PathBound_nonneg S hδ0 hδ1 hT
  · have hS2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast (by omega : 2 ≤ Fintype.card S)
    let A : ℝ := (Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (3 * δ))
    have hA_ge1 : 1 ≤ A := by
      dsimp only [A]; nlinarith [half_lt_log_pi_mul_k_div_sqrt_three hδ0 hδ1 hT]
    have hnorm_le_one : ∀ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ 1 := fun t ht ↦ by
      have hmt := hmem t ht; rw [norm_eq_l2Norm, WithLp.ofLp_sub]
      have hbd := l2Norm_sub_le_sqrt_two (l2AmbiguitySetSeq_subset_probSimplex _ _ _ _ hmt.1)
        (l2AmbiguitySetSeq_subset_probSimplex _ _ _ _ hmt.2)
      linarith [(pow_le_pow_left₀ (l2Norm_nonneg _) hbd 2).trans_eq (Real.sq_sqrt (by norm_num))]
    rcases lt_or_ge T 3 with hT3 | hT3
    · have hsum_le2 : ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ 2 :=
        (Finset.sum_le_sum hnorm_le_one).trans (by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : T ≤ 2))
      rw [l2PathBound_def]; dsimp only [A] at hA_ge1 ⊢
      nlinarith [Real.log_nonneg (by exact_mod_cast hT : (1 : ℝ) ≤ T)]
    · have hsplit1 : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc 2 T = insert 2 (Finset.Icc 3 T) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1_bd := hnorm_le_one 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
      have h2_bd := hnorm_le_one 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have htail : ∀ t ∈ Finset.Icc 3 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
          8 * A * ((t - 1 : ℕ) : ℝ)⁻¹ +
            4 * Real.sqrt (2 * A) * ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ +
            ((t : ℝ) ^ 2)⁻¹ := fun t ht ↦ by
        have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
        have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
        have hmt := hmem t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)
        have hdiff := (lemma_l2_shrinking_difference_seq X hδ0 hδ1 ω).2 (by omega : 2 ≤ t)
          (WithLp.ofLp (pt t)) hmt.1 (WithLp.ofLp (qt t)) hmt.2
        rw [norm_eq_l2Norm, WithLp.ofLp_sub]
        have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
        have hlog_le : Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) ≤
            Real.log (Real.pi * (T : ℝ) / Real.sqrt (3 * δ)) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : t - 1 ≤ T)) Real.pi_pos.le)
            (Real.sqrt_nonneg _))
        have hrad_bd : 4 * Real.sqrt ((Fintype.card S : ℝ) *
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) /
            ((t - 1 : ℕ) : ℝ)) ≤ 4 * Real.sqrt (A / ((t - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)) ht1_pos.le)) (by norm_num)
        have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) (hdiff.trans (add_le_add hrad_bd le_rfl)) 2
        have hterm1 : Real.sqrt (A / ((t - 1 : ℕ) : ℝ)) ^ 2 = A * ((t - 1 : ℕ) : ℝ)⁻¹ := by
          rw [Real.sq_sqrt (by positivity), div_eq_mul_inv]
        have hterm2 : Real.sqrt (A / ((t - 1 : ℕ) : ℝ)) * (Real.sqrt 2 / (t : ℝ)) =
            Real.sqrt (2 * A) * ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ := by
          have hA_nn : 0 ≤ A := le_trans (by norm_num) hA_ge1
          rw [Real.sqrt_div hA_nn, show 2 * A = A * 2 by ring, Real.sqrt_mul hA_nn]; ring
        have hterm3 : (Real.sqrt 2 / (t : ℝ)) ^ 2 / 2 = ((t : ℝ) ^ 2)⁻¹ := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
        have hexp :
            (1 / 2 : ℝ) * (4 * Real.sqrt (A / ((t - 1 : ℕ) : ℝ)) + Real.sqrt 2 / (t : ℝ)) ^ 2 =
              8 * Real.sqrt (A / ((t - 1 : ℕ) : ℝ)) ^ 2 +
                4 * (Real.sqrt (A / ((t - 1 : ℕ) : ℝ)) * (Real.sqrt 2 / (t : ℝ))) +
                (Real.sqrt 2 / (t : ℝ)) ^ 2 / 2 := by ring
        rw [hterm1, hterm2, hterm3] at hexp; linarith
      have hsum_tail : ∑ t ∈ Finset.Icc 3 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
          8 * A * Real.log (T : ℝ) + 8 * Real.sqrt (2 * A) + 1 / 2 := by
        calc ∑ t ∈ Finset.Icc 3 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2
            ≤ 8 * A * (∑ t ∈ Finset.Icc 3 T, ((t - 1 : ℕ) : ℝ)⁻¹) +
                4 * Real.sqrt (2 * A) *
                  (∑ t ∈ Finset.Icc 3 T, ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) +
                (∑ t ∈ Finset.Icc 3 T, ((t : ℝ) ^ 2)⁻¹) := by
              refine (Finset.sum_le_sum htail).trans_eq ?_
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ 8 * A * Real.log (T : ℝ) + 4 * Real.sqrt (2 * A) * 2 + 1 / 2 :=
              add_le_add (add_le_add
                (mul_le_mul_of_nonneg_left (sum_Icc_sub_two_inv_le_log hT3) (by positivity))
                (mul_le_mul_of_nonneg_left (sum_Icc_inv_mul_sqrt_sub_one_le_two T) (by positivity)))
                (sum_Icc_inv_sq_le_half T)
          _ = 8 * A * Real.log (T : ℝ) + 8 * Real.sqrt (2 * A) + 1 / 2 := by ring
      have hsqrt_2A : 8 * Real.sqrt (2 * A) ≤ 12 * A := by
        have hsq : (8 * Real.sqrt (2 * A)) ^ 2 ≤ (12 * A) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]; nlinarith
        nlinarith [Real.sqrt_nonneg (2 * A)]
      rw [hsplit1, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 T),
        hsplit2, Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 T), l2PathBound_def]
      dsimp only [A] at h1_bd h2_bd hsum_tail hsqrt_2A hA_ge1; linarith

private lemma sum_Icc_three_inv_le_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 3 T, (t : ℝ)⁻¹ ≤ Real.log (T : ℝ) := by
  have hsub : Finset.Icc 3 T ⊆ Finset.Icc 2 T := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢; omega
  have hsplit1 : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 := sum_Icc_inv_le_one_add_log T
  rw [hsplit1, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 T)] at h1; norm_num at h1
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans (by linarith)

private lemma l2_linear_tail_big_le {S : Type*} [Fintype S] (hS2 : (2 : ℝ) ≤ Fintype.card S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT3 : 3 ≤ T)
    (hbig : 32 * ((Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (3 * δ))) <
      (1 + Real.log (T : ℝ)) ^ 2)
    {f : ℕ → ℝ}
    (hf_bd : ∀ t ∈ Finset.Icc 3 T,
      f t ≤ 4 * Real.sqrt ((Fintype.card S : ℝ) *
        Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ))) *
        (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ + Real.sqrt 2 / (t : ℝ)) :
    Real.sqrt 2 + ∑ t ∈ Finset.Icc 3 T, f t ≤
      8 * Real.sqrt ((Fintype.card S : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (3 * δ))) *
        Real.sqrt (T : ℝ) := by
  let L : ℕ → ℝ := fun k ↦ Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ))
  let A : ℝ := (Fintype.card S : ℝ) * L T
  have hA_pos : 0 < A := by
    dsimp only [A]; nlinarith [half_lt_log_pi_mul_k_div_sqrt_three hδ0 hδ1 (by omega : 1 ≤ T)]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 1 ≤ T)
  have hLT_ge : 1 / 2 + Real.log (T : ℝ) < L T := by
    have hL1 : L 1 = Real.log (Real.pi / Real.sqrt (3 * δ)) := by simp [L]
    have hsplit : L T = L 1 + Real.log (T : ℝ) := by
      rw [hL1]; dsimp only [L]
      rw [show Real.pi * (T : ℝ) / Real.sqrt (3 * δ) =
          (Real.pi / Real.sqrt (3 * δ)) * (T : ℝ) by ring,
        Real.log_mul (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne' hT_pos.ne']
    linarith [half_lt_log_pi_div_sqrt_three_mul hδ0 hδ1, hL1]
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hA_lb : 1 + 2 * Real.log (T : ℝ) < A := by dsimp only [A]; nlinarith
  have hlogT_gt62 : 62 < Real.log (T : ℝ) := by
    by_contra hle; have hu := not_lt.mp hle; nlinarith [sq_nonneg (Real.log (T : ℝ) - 31)]
  have hT_ge16 : 16 ≤ T := by
    by_contra hlt
    have he3 : (T : ℝ) < Real.exp 3 := by
      have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (27 / 10 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      have hT15 : (T : ℝ) ≤ 15 := by exact_mod_cast (by omega : T ≤ 15)
      norm_num at hpow; linarith
    exact absurd ((Real.log_lt_log hT_pos he3).trans_eq (Real.log_exp 3)) (by linarith)
  let M : ℕ := T / 4 + 1
  have hM_le_T : M ≤ T := by omega
  have hlog4_gt : 1 < Real.log 4 :=
    Real.log_exp 1 ▸ Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)
  let Δ : ℝ := (Fintype.card S : ℝ) * Real.log 4 / (2 * Real.sqrt A)
  have hdiff_sqrt : ∀ t ∈ Finset.Icc 3 M,
      Real.sqrt ((Fintype.card S : ℝ) * L (t - 1)) ≤ Real.sqrt A - Δ := fun t ht ↦ by
    have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
    have htM : t ≤ M := (Finset.mem_Icc.mp ht).2
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
    have hL_gap : L (t - 1) ≤ L T - Real.log 4 := by
      dsimp only [L]
      have h4 : ((t - 1 : ℕ) : ℝ) * 4 ≤ (T : ℝ) := by exact_mod_cast (by omega : (t - 1) * 4 ≤ T)
      have hmul_le : Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ) ≤
          (Real.pi * (T : ℝ) / Real.sqrt (3 * δ)) / 4 := by
        calc Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)
            = (Real.pi * (((t - 1 : ℕ) : ℝ) * 4) / Real.sqrt (3 * δ)) / 4 := by ring
          _ ≤ (Real.pi * (T : ℝ) / Real.sqrt (3 * δ)) / 4 :=
              div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h4 Real.pi_pos.le) (Real.sqrt_nonneg _)) (by norm_num)
      exact (Real.log_le_log (by positivity) hmul_le).trans_eq
        (Real.log_div (by positivity) (by norm_num))
    have hB_nn : 0 ≤ (Fintype.card S : ℝ) * L (t - 1) := mul_nonneg (Nat.cast_nonneg _)
      (by linarith [half_lt_log_pi_mul_k_div_sqrt_three hδ0 hδ1 (by omega : 1 ≤ t - 1)])
    have hgap_mul : (Fintype.card S : ℝ) * Real.log 4 ≤ A - (Fintype.card S : ℝ) * L (t - 1) := by
      dsimp only [A]
      nlinarith [mul_le_mul_of_nonneg_left hL_gap (Nat.cast_nonneg (Fintype.card S))]
    have hlog4_nn : 0 ≤ (Fintype.card S : ℝ) * Real.log 4 :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hs_le : Real.sqrt ((Fintype.card S : ℝ) * L (t - 1)) ≤ Real.sqrt A :=
      Real.sqrt_le_sqrt (by linarith)
    have hsq_diff : (Real.sqrt A - Real.sqrt ((Fintype.card S : ℝ) * L (t - 1))) *
        (Real.sqrt A + Real.sqrt ((Fintype.card S : ℝ) * L (t - 1))) =
          A - (Fintype.card S : ℝ) * L (t - 1) := by
      linear_combination Real.sq_sqrt hA_pos.le - Real.sq_sqrt hB_nn
    have h1 : (Fintype.card S : ℝ) * Real.log 4 ≤
        (Real.sqrt A - Real.sqrt ((Fintype.card S : ℝ) * L (t - 1))) * (2 * Real.sqrt A) :=
      hgap_mul.trans (hsq_diff ▸ mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hs_le))
    have hdiv := (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt A)).mpr h1
    dsimp only [Δ]; linarith
  have hinv_sum_low : Real.sqrt (T : ℝ) - 2 * Real.sqrt 2 ≤
      ∑ t ∈ Finset.Icc 3 M, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ := by
    have hbij : ∑ t ∈ Finset.Icc 3 M, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ =
        ∑ k ∈ Finset.Icc 2 (M - 1), (Real.sqrt (k : ℝ))⁻¹ :=
      Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ by rw [Finset.mem_Icc] at ht ⊢; omega)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
          by have := (Finset.mem_Icc.mp hk).2; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    have hge := sum_Icc_inv_sqrt_ge_two_sub (by norm_num : 1 ≤ 2) (by omega : 2 ≤ M - 1)
    have hM_ge_T : (T : ℝ) / 4 ≤ ((M - 1 + 1 : ℕ) : ℝ) := by
      have h2 : (T : ℝ) ≤ 4 * ((M - 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : T ≤ 4 * ((M - 1) + 1))
      linarith
    have hs_M : Real.sqrt (T : ℝ) / 2 ≤ Real.sqrt ((M - 1 + 1 : ℕ) : ℝ) := by
      rw [show Real.sqrt (T : ℝ) / 2 = Real.sqrt ((T : ℝ) / 4) by
        rw [Real.sqrt_div hT_pos.le, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt hM_ge_T
    rw [hbij]; linarith
  have hsum_inv_t : ∑ t ∈ Finset.Icc 3 T, Real.sqrt 2 / (t : ℝ) ≤
      Real.sqrt 2 * Real.log (T : ℝ) := by
    calc ∑ t ∈ Finset.Icc 3 T, Real.sqrt 2 / (t : ℝ)
        = Real.sqrt 2 * ∑ t ∈ Finset.Icc 3 T, (t : ℝ)⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      _ ≤ Real.sqrt 2 * Real.log (T : ℝ) := mul_le_mul_of_nonneg_left
          (sum_Icc_three_inv_le_log (by omega : 1 ≤ T)) (Real.sqrt_nonneg _)
  have htail_bd : ∀ t ∈ Finset.Icc 3 T,
      f t ≤ 4 * Real.sqrt A * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ -
          (if t ∈ Finset.Icc 3 M then 4 * Δ * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ else 0) +
          Real.sqrt 2 / (t : ℝ) := fun t ht ↦ by
    have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hlog_le : L (t - 1) ≤ L T := Real.log_le_log (by
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
      positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (by omega : t - 1 ≤ T)) Real.pi_pos.le) (Real.sqrt_nonneg _))
    have hbase := hf_bd t ht
    split_ifs with hm
    · have h1 : 4 * Real.sqrt ((Fintype.card S : ℝ) * L (t - 1)) *
          (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤
          (4 * Real.sqrt A - 4 * Δ) * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith [hdiff_sqrt t hm])
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      linarith
    · have h1 : 4 * Real.sqrt ((Fintype.card S : ℝ) * L (t - 1)) *
          (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤
          4 * Real.sqrt A * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _))) (by norm_num))
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      linarith
  have hsum_ite :
      ∑ t ∈ Finset.Icc 3 T,
          (if t ∈ Finset.Icc 3 M then 4 * Δ * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ else 0) =
        4 * Δ * ∑ t ∈ Finset.Icc 3 M, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ := by
    have hsub : Finset.Icc 3 M ⊆ Finset.Icc 3 T := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm ⊢; omega
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.mul_sum]
  have hsum_tail_big :
      ∑ t ∈ Finset.Icc 3 T, f t ≤
        4 * Real.sqrt A * (2 * Real.sqrt (T : ℝ) - 2) -
          4 * Δ * (Real.sqrt (T : ℝ) - 2 * Real.sqrt 2) +
          Real.sqrt 2 * Real.log (T : ℝ) := by
    calc ∑ t ∈ Finset.Icc 3 T, f t
        ≤ (4 * Real.sqrt A * ∑ t ∈ Finset.Icc 3 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) -
            (∑ t ∈ Finset.Icc 3 T,
              if t ∈ Finset.Icc 3 M then 4 * Δ * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ else 0) +
            (∑ t ∈ Finset.Icc 3 T, Real.sqrt 2 / (t : ℝ)) := by
          refine (Finset.sum_le_sum htail_bd).trans_eq ?_
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ 4 * Real.sqrt A * (2 * Real.sqrt (T : ℝ) - 2) -
            4 * Δ * (Real.sqrt (T : ℝ) - 2 * Real.sqrt 2) +
            Real.sqrt 2 * Real.log (T : ℝ) := by
          rw [hsum_ite]
          exact add_le_add (sub_le_sub
            (mul_le_mul_of_nonneg_left (sum_Icc_sub_two_inv_sqrt_le_two_sub hT3) (by positivity))
            (mul_le_mul_of_nonneg_left hinv_sum_low (by positivity))) hsum_inv_t
  have hexp_half : (Real.log (T : ℝ)) ^ 4 / 384 ≤ Real.sqrt (T : ℝ) := by
    have hT_eq : Real.sqrt (T : ℝ) = Real.exp (Real.log (T : ℝ) / 2) := by
      have hexp2 : Real.exp (Real.log (T : ℝ) / 2) ^ 2 = (T : ℝ) := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log (T : ℝ) / 2) = Real.log (T : ℝ) by ring,
          Real.exp_log hT_pos]
      have hsr : Real.sqrt (Real.exp (Real.log (T : ℝ) / 2) ^ 2) =
          Real.exp (Real.log (T : ℝ) / 2) := Real.sqrt_sq (Real.exp_pos _).le
      simpa only [hexp2] using hsr
    rw [hT_eq]
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ Real.log (T : ℝ) / 2 by positivity) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ,
      Nat.reduceMul] at hsum
    have h4 : (Real.log (T : ℝ) / 2) ^ 4 / (24 : ℕ) = (Real.log (T : ℝ)) ^ 4 / 384 := by
      norm_num; ring
    have hrest : 0 ≤ 1 + Real.log (T : ℝ) / 2 + (Real.log (T : ℝ) / 2) ^ 2 / (2 : ℕ) +
        (Real.log (T : ℝ) / 2) ^ 3 / (6 : ℕ) := by positivity
    linarith
  have hsqrt_T_ge : 8 * (1 + Real.log (T : ℝ)) ^ 2 ≤ Real.sqrt (T : ℝ) - 2 * Real.sqrt 2 := by
    have h2le : 2 * Real.sqrt 2 ≤ 3 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hu : (1 + Real.log (T : ℝ)) ^ 2 ≤ (63 / 62 : ℝ) ^ 2 * Real.log (T : ℝ) ^ 2 := by
      have hlin : 1 + Real.log (T : ℝ) ≤ (63 / 62 : ℝ) * Real.log (T : ℝ) := by linarith
      nlinarith
    have hu2 : (62 : ℝ) ^ 2 * Real.log (T : ℝ) ^ 2 ≤ Real.log (T : ℝ) ^ 4 := by
      have : (62 : ℝ) ^ 2 ≤ Real.log (T : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log (T : ℝ))]
    linarith
  have hsqrtA_lt : 8 * Real.sqrt A < Real.sqrt 2 * (1 + Real.log (T : ℝ)) := by
    have hsq : (8 * Real.sqrt A) ^ 2 < (Real.sqrt 2 * (1 + Real.log (T : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_pos.le, mul_pow, Real.sq_sqrt (by norm_num)]
      dsimp only [A] at hbig ⊢; linarith
    by_contra hle
    have h1 : Real.sqrt 2 * (1 + Real.log (T : ℝ)) ≤ 8 * Real.sqrt A := not_lt.mp hle
    have hmul : (Real.sqrt 2 * (1 + Real.log (T : ℝ))) ^ 2 ≤ (8 * Real.sqrt A) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hkill : Real.sqrt 2 * (1 + Real.log (T : ℝ)) ≤
      4 * Δ * (Real.sqrt (T : ℝ) - 2 * Real.sqrt 2) := by
    have hΔ_lb : Real.log 4 / Real.sqrt A ≤ Δ := by
      dsimp only [Δ]
      rw [show Real.log 4 / Real.sqrt A = (2 * Real.log 4) / (2 * Real.sqrt A) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hS2 (by linarith)) (by positivity)
    have hmul_pos : 0 ≤ 4 * Δ := by dsimp only [Δ]; positivity
    have hstep1 : 4 * (Real.log 4 / Real.sqrt A) * (8 * (1 + Real.log (T : ℝ)) ^ 2) ≤
        4 * Δ * (Real.sqrt (T : ℝ) - 2 * Real.sqrt 2) := by
      calc 4 * (Real.log 4 / Real.sqrt A) * (8 * (1 + Real.log (T : ℝ)) ^ 2)
          ≤ 4 * (Real.log 4 / Real.sqrt A) * (Real.sqrt (T : ℝ) - 2 * Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left hsqrt_T_ge (by positivity)
        _ ≤ 4 * Δ * (Real.sqrt (T : ℝ) - 2 * Real.sqrt 2) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (by linarith [sq_nonneg (1 + Real.log (T : ℝ))])
    have hcmp : Real.sqrt 2 * (1 + Real.log (T : ℝ)) ≤
        4 * (Real.log 4 / Real.sqrt A) * (8 * (1 + Real.log (T : ℝ)) ^ 2) := by
      have hsA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
      rw [show 4 * (Real.log 4 / Real.sqrt A) * (8 * (1 + Real.log (T : ℝ)) ^ 2) =
          32 * Real.log 4 * (1 + Real.log (T : ℝ)) ^ 2 / Real.sqrt A by ring, le_div_iff₀ hsA_pos]
      have hmul_sq : Real.sqrt 2 * (1 + Real.log (T : ℝ)) * Real.sqrt A ≤
          2 * (1 + Real.log (T : ℝ)) ^ 2 / 8 := by
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith [sq_nonneg (1 + Real.log (T : ℝ))]
      nlinarith [sq_nonneg (1 + Real.log (T : ℝ)), hlog4_gt]
    linarith
  linarith [Real.sqrt_nonneg A]

private lemma l2_linear_path_le_of_mem {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) (ω : Ω)
    {pt qt : ℕ → EuclideanSpace ℝ S}
    (hmem : ∀ t ∈ Finset.Icc 2 T,
      WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
        WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) :
    ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ l2LinearPathBound S δ T := by
  by_cases hS : Fintype.card S ≤ 1
  · have hzero : ∀ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ = 0 := fun t ht ↦ by
      have hmt := hmem t ht
      rw [norm_eq_l2Norm, WithLp.ofLp_sub, l2Norm_sub_eq_zero_of_card_le_one hS
        (l2AmbiguitySetSeq_subset_probSimplex _ _ _ _ hmt.1)
        (l2AmbiguitySetSeq_subset_probSimplex _ _ _ _ hmt.2)]
    rw [Finset.sum_eq_zero hzero]; exact l2LinearPathBound_nonneg S δ T
  · have hS2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast (by omega : 2 ≤ Fintype.card S)
    let L : ℕ → ℝ := fun k ↦ Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ))
    let A : ℝ := (Fintype.card S : ℝ) * L T
    have h2_bd : ∀ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ Real.sqrt 2 := fun t ht ↦ by
      have hmt := hmem t ht; rw [norm_eq_l2Norm, WithLp.ofLp_sub]
      exact l2Norm_sub_le_sqrt_two (l2AmbiguitySetSeq_subset_probSimplex _ _ _ _ hmt.1)
        (l2AmbiguitySetSeq_subset_probSimplex _ _ _ _ hmt.2)
    rcases lt_or_ge T 3 with hT3 | hT3
    · rcases eq_or_lt_of_le hT with rfl | hT2
      · simp [l2LinearPathBound_nonneg]
      · obtain rfl : T = 2 := by omega
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hbd := h2_bd 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
        rw [l2LinearPathBound_def]
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
        have hAT : 2 ≤ (Fintype.card S : ℝ) * ((2 : ℕ) : ℝ) *
            Real.log (Real.pi * ((2 : ℕ) : ℝ) / Real.sqrt (3 * δ)) := by
          push_cast; nlinarith [half_lt_log_pi_mul_k_div_sqrt_three hδ0 hδ1 (by norm_num : 1 ≤ 2)]
        have hs : 1 ≤ Real.sqrt ((Fintype.card S : ℝ) * ((2 : ℕ) : ℝ) *
            Real.log (Real.pi * ((2 : ℕ) : ℝ) / Real.sqrt (3 * δ))) :=
          (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (by linarith))
        linarith
    · have hsplit2 : Finset.Icc 2 T = insert 2 (Finset.Icc 3 T) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2_le := h2_bd 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have htail_step : ∀ t ∈ Finset.Icc 3 T,
          ‖pt t - qt t‖ ≤ 4 * Real.sqrt ((Fintype.card S : ℝ) * L (t - 1)) *
            (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ + Real.sqrt 2 / (t : ℝ) := fun t ht ↦ by
        have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
        have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
        have hmt := hmem t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)
        have hdiff := (lemma_l2_shrinking_difference_seq X hδ0 hδ1 ω).2 (by omega : 2 ≤ t)
          (WithLp.ofLp (pt t)) hmt.1 (WithLp.ofLp (qt t)) hmt.2
        rw [norm_eq_l2Norm, WithLp.ofLp_sub]
        have hL_nn : 0 ≤ L (t - 1) := by
          linarith [half_lt_log_pi_mul_k_div_sqrt_three hδ0 hδ1 (by omega : 1 ≤ t - 1)]
        have hr_eq : Real.sqrt ((Fintype.card S : ℝ) * L (t - 1) / ((t - 1 : ℕ) : ℝ)) =
            Real.sqrt ((Fintype.card S : ℝ) * L (t - 1)) * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ := by
          rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hL_nn), div_eq_mul_inv]
        rw [hr_eq] at hdiff; linarith
      have hLT_nn : 0 ≤ L T := by linarith [half_lt_log_pi_mul_k_div_sqrt_three hδ0 hδ1 hT]
      have hrhs_eq : 8 * Real.sqrt A * Real.sqrt (T : ℝ) = l2LinearPathBound S δ T := by
        rw [l2LinearPathBound_def, mul_assoc,
          ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hLT_nn)]
        dsimp only [A, L]; congr 2; ring
      rw [← hrhs_eq, hsplit2, Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 T)]
      by_cases hregime : (1 + Real.log (T : ℝ)) ^ 2 ≤ 32 * A
      · have hsqrt_le : Real.sqrt 2 * (1 + Real.log (T : ℝ)) ≤ 8 * Real.sqrt A := by
          have hsq : (Real.sqrt 2 * (1 + Real.log (T : ℝ))) ^ 2 ≤ (8 * Real.sqrt A) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow,
              Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hLT_nn)]; linarith
          nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg A,
            Real.log_nonneg (by exact_mod_cast hT : (1 : ℝ) ≤ T)]
        have hsum_inv_t : ∑ t ∈ Finset.Icc 3 T, Real.sqrt 2 / (t : ℝ) ≤
            Real.sqrt 2 * Real.log (T : ℝ) := by
          calc ∑ t ∈ Finset.Icc 3 T, Real.sqrt 2 / (t : ℝ)
              = Real.sqrt 2 * ∑ t ∈ Finset.Icc 3 T, (t : ℝ)⁻¹ := by
                simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
            _ ≤ Real.sqrt 2 * Real.log (T : ℝ) :=
                mul_le_mul_of_nonneg_left (sum_Icc_three_inv_le_log hT) (Real.sqrt_nonneg _)
        have htail_le : ∑ t ∈ Finset.Icc 3 T, ‖pt t - qt t‖ ≤
            4 * Real.sqrt A * (2 * Real.sqrt (T : ℝ) - 2) + Real.sqrt 2 * Real.log (T : ℝ) := by
          have h1 : ∀ t ∈ Finset.Icc 3 T,
              4 * Real.sqrt ((Fintype.card S : ℝ) * L (t - 1)) * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤
                4 * Real.sqrt A * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ := fun t ht ↦ by
            have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
            have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
            have hlog_le : L (t - 1) ≤ L T := Real.log_le_log (by
              have ht1 : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
              positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (by exact_mod_cast (by omega : t - 1 ≤ T)) Real.pi_pos.le) (Real.sqrt_nonneg _))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)))
              (by norm_num)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
          calc ∑ t ∈ Finset.Icc 3 T, ‖pt t - qt t‖
              ≤ 4 * Real.sqrt A * (∑ t ∈ Finset.Icc 3 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) +
                  ∑ t ∈ Finset.Icc 3 T, Real.sqrt 2 / (t : ℝ) := by
                refine (Finset.sum_le_sum fun t ht ↦
                  (htail_step t ht).trans (add_le_add (h1 t ht) le_rfl)).trans_eq ?_
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ ≤ 4 * Real.sqrt A * (2 * Real.sqrt (T : ℝ) - 2) +
                  Real.sqrt 2 * Real.log (T : ℝ) :=
                add_le_add (mul_le_mul_of_nonneg_left
                  (sum_Icc_sub_two_inv_sqrt_le_two_sub hT3) (by positivity)) hsum_inv_t
        linarith
      · exact (add_le_add h2_le le_rfl).trans
          (l2_linear_tail_big_le hS2 hδ0 hδ1 hT3 (lt_of_not_ge hregime) htail_step)

/-- **Infinite-horizon $\ell_2$-norm path-length bounds**: holds simultaneously for all `T ≥ 1`. -/
theorem thm_path_length_bounds_l2_infinite {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ℕ → Ω → S) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | ∀ T : ℕ, 1 ≤ T →
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ l2PathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ l2LinearPathBound S δ T)} := by
  have heq : {ω | ∀ T : ℕ, 1 ≤ T →
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ l2PathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ l2LinearPathBound S δ T)} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun T hT ↦ ⟨fun pt qt hmem ↦ l2_quad_path_le_of_mem X hδ0 hδ1 hT ω hmem,
      fun pt qt hmem ↦ l2_linear_path_le_of_mem X hδ0 hδ1 hT ω hmem⟩
  rw [heq, probReal_univ]; linarith

/-- **Verified $\ell_2$-norm quadratic path-length bound** (`\label{lemma:all_path_lengths}` (3)):
holds deterministically for all `ω`, hence with probability at least `1 - δ` for every probability
measure `μ`. -/
theorem lemma_all_path_lengths_l2 {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
        WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) →
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ l2PathBound S δ T} :=
  (thm_path_length_bounds_l2_infinite X hδ0 hδ1).trans (measureReal_mono fun _ hω ↦ (hω T hT).1)

/-- **Verified joint $\ell_2$-norm path-length bounds** (`\label{thm:path_length_bounds}` (3)):
both `l2PathBound S δ T` and `l2LinearPathBound S δ T` hold with probability at least `1 - δ`. -/
theorem thm_path_length_bounds_l2 {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ μ.real {ω |
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ l2PathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ l2LinearPathBound S δ T)} :=
  (thm_path_length_bounds_l2_infinite X hδ0 hδ1).trans (measureReal_mono fun _ hω ↦ hω T hT)

/-- **I.i.d. uniform-inclusion + $\ell_2$-norm path-length bounds**: simultaneously certifies
`∀ t ≤ T, pStar ∈ l2AmbiguitySetSeq X δ t ω` and both path-length bounds with probability at least
`1 - δ`. -/
theorem thm_path_length_bounds_l2_iid {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (h_indep : iIndepFun X μ) {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ μ.real {ω |
      (∀ t ≤ T, pStar ∈ l2AmbiguitySetSeq X δ t ω) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ l2PathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T, WithLp.ofLp (pt t) ∈ l2AmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ l2AmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ l2LinearPathBound S δ T)} := by
  have hu := lemma_union_bound_finite hδ0.le T (fun ω ↦ l2AmbiguitySetSeq_zero X δ ω) hpStar
    (fun t _ ↦ (measurableSet_mem_l2AmbiguitySetSeq hX pStar δ t).nullMeasurableSet)
    (fun t ht ↦ l2AmbiguitySetSeq_containment hX h_indep hpStar hlaw hδ0 hδ1
      (Finset.mem_Icc.mp ht).1)
  refine hu.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact ⟨hω, fun pt qt hmem ↦ l2_quad_path_le_of_mem X hδ0 hδ1 hT ω hmem,
    fun pt qt hmem ↦ l2_linear_path_le_of_mem X hδ0 hδ1 hT ω hmem⟩

/-- **Erratum 3 disproof of factor-`4` $\ell_2$ consecutive-step bound**
(`\label{lemma:l2_shrinking_difference}`): on an i.i.d. uniform binary process `(Ω, μ, X)` with
`pStar = ![1/2, 1/2]` and `δ = 1/2`, `l2AmbiguitySetSeq X δ` satisfies all individual and uniform
containment guarantees, yet fails the preprint's factor-`4` bound at `t = 1000` with probability
strictly below `1 - δ` (certified via Chebyshev's inequality on `empiricalDist X 999 ω 0`). -/
theorem erratum_l2_shrinking_difference_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → Fin 2) (pStar : Fin 2 → ℝ) (δ : ℝ),
      (∀ k, Measurable (X k)) ∧ iIndepFun X μ ∧ pStar ∈ probSimplex (Fin 2) ∧
      (∀ k s, μ.real {ω | X k ω = s} = pStar s) ∧ 0 < δ ∧ δ < 1 ∧
      (∀ t : ℕ, 1 ≤ t →
        1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ l2AmbiguitySetSeq X δ t ω}) ∧
      1 - δ ≤ μ.real {ω | ∀ t ≤ 1000, pStar ∈ l2AmbiguitySetSeq X δ t ω} ∧
      (¬ 1 - δ ≤ μ.real {ω | ∀ t ∈ Finset.Icc 2 1000,
        ∀ x ∈ l2AmbiguitySetSeq X δ (t - 1) ω,
          ∀ y ∈ l2AmbiguitySetSeq X δ t ω,
            l2Norm (x - y) ≤
              4 * Real.sqrt ((Fintype.card (Fin 2) : ℝ) *
                Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) /
                ((t - 1 : ℕ) : ℝ))}) := by
  obtain ⟨μ, hμ, hX, hindep, hpStar, hlaw⟩ := fin2_uniform_iid_space
  let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let X : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
  let δ : ℝ := 1 / 2
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  let Z : Fin 999 → (ℕ → Fin 2) → ℝ := fun k ω ↦ if ω k = 0 then 1 else 0
  have hZ_meas : ∀ k : Fin 999, Measurable (Z k) := fun k ↦
    Measurable.ite ((hX k) (measurableSet_singleton (0 : Fin 2))) measurable_const measurable_const
  have hZ_lp : ∀ k : Fin 999, MemLp (Z k) 2 μ := fun k ↦
    MemLp.of_bound (hZ_meas k).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [Z]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hZ_int : ∀ k : Fin 999, μ[Z k] = 1 / 2 := fun k ↦ by
    have hind : Z k = ((fun ω : ℕ → Fin 2 ↦ ω k) ⁻¹' {(0 : Fin 2)}).indicator 1 := by
      ext ω; dsimp only [Z]; by_cases h : ω k = 0 <;> simp [h]
    rw [hind, integral_indicator_one ((hX k) (measurableSet_singleton (0 : Fin 2)))]; exact hlaw k 0
  have hZ_var : ∀ k : Fin 999, Var[Z k; μ] = 1 / 4 := fun k ↦ by
    rw [variance_eq_sub (hZ_lp k), show Z k ^ 2 = Z k by
      ext ω; dsimp only [Pi.pow_apply, Z]; split_ifs <;> norm_num, hZ_int k]; norm_num
  have hZ_pair : Set.Pairwise ↑(Finset.univ : Finset (Fin 999)) fun i j ↦ Z i ⟂ᵢ[μ] Z j := by
    intro i _ j _ hij
    have hm : ∀ g : Fin 2 → ℝ, Measurable g := fun g U _ ↦ (Set.toFinite (g ⁻¹' U)).measurableSet
    exact ((hindep.precomp Fin.val_injective).indepFun hij).comp
      (hm fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0)
      (hm fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0)
  have hemp_eq : (fun ω ↦ empiricalDist X 999 ω 0) =
      fun ω ↦ (999 : ℝ)⁻¹ * (∑ k : Fin 999, Z k ω) := by
    ext ω; simp only [empiricalDist_def, ProbabilityTheory.empiricalFreq_def, Z]; rfl
  have hemp_meas : Measurable (fun ω ↦ empiricalDist X 999 ω 0) := by
    rw [hemp_eq]; exact (Finset.measurable_sum _ fun k _ ↦ hZ_meas k).const_mul _
  have hemp_lp : MemLp (fun ω ↦ empiricalDist X 999 ω 0) 2 μ :=
    MemLp.of_bound hemp_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      have hm := empiricalDist_mem_probSimplex X (by norm_num : 1 ≤ 999) ω
      have h0 := hm.1 0; have h1 := hm.1 1; have hs := hm.2; rw [Fin.sum_univ_two] at hs
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; linarith)
  have hemp_mean : μ[fun ω ↦ empiricalDist X 999 ω 0] = 1 / 2 := by
    rw [hemp_eq, integral_const_mul, integral_finsetSum _ fun k _ ↦ (hZ_lp k).integrable one_le_two]
    simp_rw [hZ_int]; simp [Finset.sum_const, nsmul_eq_mul]
  have hemp_var : Var[fun ω ↦ empiricalDist X 999 ω 0; μ] = 1 / 3996 := by
    rw [hemp_eq, variance_const_mul,
      show (fun ω ↦ ∑ k : Fin 999, Z k ω) = ∑ k : Fin 999, Z k by ext ω; simp,
      IndepFun.variance_sum (fun k _ ↦ hZ_lp k) hZ_pair]
    simp_rw [hZ_var]; simp [Finset.sum_const, nsmul_eq_mul]; norm_num
  have hcheb : μ.real {ω | 1 / 10 ≤ |empiricalDist X 999 ω 0 - 1 / 2|} ≤ 100 / 3996 := by
    have hc := meas_ge_le_variance_div_sq hemp_lp (by norm_num : (0 : ℝ) < 1 / 10)
    rw [hemp_mean, hemp_var] at hc; rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (hc.trans_eq (by congr 1; norm_num))
  have hL1000_lt : Real.log (Real.pi * 1000 / Real.sqrt (3 * δ)) < 9 := by
    have hexp9 : Real.pi * 1000 / Real.sqrt (3 * δ) < Real.exp 9 := by
      have hexp9_eq : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (27 / 10 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      have hs32 : (1 : ℝ) < Real.sqrt (3 * δ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num [δ]
      have hdiv : Real.pi * 1000 / Real.sqrt (3 * δ) < 4000 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]; nlinarith [Real.pi_lt_four]
      norm_num at hpow; linarith
    exact (Real.log_lt_log (by positivity) hexp9).trans_eq (Real.log_exp 9)
  have hL999_lt : Real.log (Real.pi * 999 / Real.sqrt (3 * δ)) < 9 :=
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (by linarith [Real.pi_pos]) (Real.sqrt_nonneg _))).trans_lt hL1000_lt
  have hL999_nn : 0 ≤ Real.log (Real.pi * 999 / Real.sqrt (3 * δ)) := by
    have hle : Real.pi / Real.sqrt (3 * δ) ≤ Real.pi * 999 / Real.sqrt (3 * δ) :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (Real.sqrt_nonneg _)
    linarith [half_lt_log_pi_div_sqrt_three_mul hδ0 hδ1,
      Real.log_le_log (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))) hle]
  let ε999 : ℝ := l2Radius (Fin 2) 999 (deltaSeq δ 999)
  let ε1000 : ℝ := l2Radius (Fin 2) 1000 (deltaSeq δ 1000)
  have hε999_eq : ε999 = 2 * Real.sqrt (2 * Real.log (Real.pi * 999 / Real.sqrt (3 * δ)) / 999) :=
    by simpa [ε999] using l2Radius_deltaSeq_eq (Fin 2) hδ0 (by norm_num : 1 ≤ 999)
  have hε1000_eq :
      ε1000 = 2 * Real.sqrt (2 * Real.log (Real.pi * 1000 / Real.sqrt (3 * δ)) / 1000) := by
    simpa [ε1000] using l2Radius_deltaSeq_eq (Fin 2) hδ0 (by norm_num : 1 ≤ 1000)
  have hε_bd : ∀ {k : ℕ}, k = 999 ∨ k = 1000 →
      Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ)) < 9 →
      2 * Real.sqrt (2 * Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ)) / (k : ℝ)) /
        Real.sqrt 2 < 1 / 5 := fun {k} hk hLk ↦ by
    have hk_ge : (999 : ℝ) ≤ k := by rcases hk with rfl | rfl <;> norm_num
    have hsqrt_div : Real.sqrt (2 * Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ)) / (k : ℝ)) /
        Real.sqrt 2 = Real.sqrt (Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ)) / (k : ℝ)) := by
      rw [show 2 * Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ)) / (k : ℝ) =
          2 * (Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ)) / (k : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    have hs : Real.sqrt (Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ)) / (k : ℝ)) < 1 / 10 := by
      rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]; nlinarith
    have hmul_div := mul_div_assoc' 2
      (Real.sqrt (2 * Real.log (Real.pi * (k : ℝ) / Real.sqrt (3 * δ)) / (k : ℝ))) (Real.sqrt 2)
    linarith
  have hε999_bd : ε999 / Real.sqrt 2 < 1 / 5 := by rw [hε999_eq]; exact hε_bd (Or.inl rfl) hL999_lt
  have hε1000_bd : ε1000 / Real.sqrt 2 < 1 / 5 := by
    rw [hε1000_eq]; exact hε_bd (Or.inr rfl) hL1000_lt
  have hε_gap : ε999 - ε1000 < 4 * Real.sqrt 2 / 10000 := by
    let L9 := Real.log (Real.pi * 999 / Real.sqrt (3 * δ))
    have hε9 : ε999 = 2 * Real.sqrt 2 * (Real.sqrt L9 / Real.sqrt 999) := by
      rw [hε999_eq, show 2 * L9 / 999 = 2 * (L9 / 999) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_div hL999_nn]; ring
    have hL_le : L9 ≤ Real.log (Real.pi * 1000 / Real.sqrt (3 * δ)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (by linarith [Real.pi_pos]) (Real.sqrt_nonneg _))
    have hε10_ge : 2 * Real.sqrt 2 * (Real.sqrt L9 / Real.sqrt 1000) ≤ ε1000 := by
      rw [hε1000_eq, show 2 * Real.log (Real.pi * 1000 / Real.sqrt (3 * δ)) / 1000 =
          2 * (Real.log (Real.pi * 1000 / Real.sqrt (3 * δ)) / 1000) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_div (hL999_nn.trans hL_le)]
      have hdiv_le : Real.sqrt L9 / Real.sqrt 1000 ≤
          Real.sqrt (Real.log (Real.pi * 1000 / Real.sqrt (3 * δ))) / Real.sqrt 1000 :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hL_le) (Real.sqrt_nonneg _)
      nlinarith [Real.sqrt_nonneg 2]
    have hinv_gap : (Real.sqrt 999)⁻¹ - (Real.sqrt 1000)⁻¹ < 1 / 60000 := by
      have hdiff : (Real.sqrt 1000 - Real.sqrt 999) * (Real.sqrt 1000 + Real.sqrt 999) = 1 := by
        linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000) -
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 999)
      have hs999 : 31 < Real.sqrt 999 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hs1000 : 31 < Real.sqrt 1000 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hprod_gt :
          60000 < Real.sqrt 999 * Real.sqrt 1000 * (Real.sqrt 1000 + Real.sqrt 999) := by
        nlinarith [Real.sqrt_le_sqrt (by norm_num : (999 : ℝ) ≤ 1000),
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 999)]
      rw [show (Real.sqrt 999)⁻¹ - (Real.sqrt 1000)⁻¹ = (Real.sqrt 1000 - Real.sqrt 999) /
          (Real.sqrt 999 * Real.sqrt 1000) by field_simp]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (999 : ℝ) < 1000)]
    have hsL : Real.sqrt L9 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; dsimp only [L9]; linarith
    have hdiff_nn : 0 ≤ (Real.sqrt 999)⁻¹ - (Real.sqrt 1000)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt (by norm_num)))
    have ha_gap : Real.sqrt L9 / Real.sqrt 999 - Real.sqrt L9 / Real.sqrt 1000 < 3 / 60000 := by
      rw [show Real.sqrt L9 / Real.sqrt 999 - Real.sqrt L9 / Real.sqrt 1000 =
        Real.sqrt L9 * ((Real.sqrt 999)⁻¹ - (Real.sqrt 1000)⁻¹) by ring]
      exact (mul_le_mul_of_nonneg_right hsL.le hdiff_nn).trans_lt (by linarith)
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hbad_sub :
      {ω | ∀ t ∈ Finset.Icc 2 1000,
        ∀ x ∈ l2AmbiguitySetSeq X δ (t - 1) ω, ∀ y ∈ l2AmbiguitySetSeq X δ t ω,
          l2Norm (x - y) ≤
            4 * Real.sqrt ((Fintype.card (Fin 2) : ℝ) *
              Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) /
              ((t - 1 : ℕ) : ℝ))} ⊆
        {ω | 1 / 10 ≤ |empiricalDist X 999 ω 0 - 1 / 2|} := by
    intro ω hω
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt; simp only [Set.mem_ofPred_eq] at hω
    let sgn : ℝ := if X 999 ω = 1 then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    let x : Fin 2 → ℝ := fun s ↦
      empiricalDist X 999 ω s + (if s = 0 then sgn else -sgn) * (ε999 / Real.sqrt 2)
    let y : Fin 2 → ℝ := fun s ↦
      empiricalDist X 1000 ω s - (if s = 0 then sgn else -sgn) * (ε1000 / Real.sqrt 2)
    have hp999_0_lo : 2 / 5 < empiricalDist X 999 ω 0 := by linarith [(abs_lt.mp hlt).1]
    have hp999_0_hi : empiricalDist X 999 ω 0 < 3 / 5 := by linarith [(abs_lt.mp hlt).2]
    have hp1000_0_eq : empiricalDist X 999 ω 0 - empiricalDist X 1000 ω 0 =
        (1000 : ℝ)⁻¹ * (empiricalDist X 999 ω 0 - if X 999 ω = 0 then 1 else 0) := by
      simpa [Nat.reduceAdd] using congrFun (empiricalDist_sub_succ_eq X (by norm_num : 1 ≤ 999) ω) 0
    have hp1000_0_lo : 399 / 1000 < empiricalDist X 1000 ω 0 := by
      rw [show empiricalDist X 1000 ω 0 = empiricalDist X 999 ω 0 -
          (empiricalDist X 999 ω 0 - empiricalDist X 1000 ω 0) by ring, hp1000_0_eq]
      split_ifs <;> linarith
    have hp1000_0_hi : empiricalDist X 1000 ω 0 < 601 / 1000 := by
      rw [show empiricalDist X 1000 ω 0 = empiricalDist X 999 ω 0 -
          (empiricalDist X 999 ω 0 - empiricalDist X 1000 ω 0) by ring, hp1000_0_eq]
      split_ifs <;> linarith
    have hball : ∀ {k : ℕ} (hk : 1 ≤ k) {r sg : ℝ} (hr0 : 0 ≤ r)
        (hr_le : r ≤ l2Radius (Fin 2) k (deltaSeq δ k)) (hr : r / Real.sqrt 2 < 1 / 5)
        (hlo : 1 / 5 < empiricalDist X k ω 0) (hhi : empiricalDist X k ω 0 < 4 / 5)
        (hsg : sg ^ 2 = 1),
        (fun s : Fin 2 ↦ empiricalDist X k ω s + (if s = 0 then sg else -sg) * (r / Real.sqrt 2)) ∈
          l2AmbiguitySetSeq X δ k ω := by
      intro k hk r sg hr0 hr_le hr hlo hhi hsg
      have hemp := empiricalDist_mem_probSimplex X hk ω
      have hp1 : empiricalDist X k ω 1 = 1 - empiricalDist X k ω 0 := by
        have hsum := hemp.2; rw [Fin.sum_univ_two] at hsum; linarith
      have hsg_abs : |sg| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith
      have hle : |sg * (r / Real.sqrt 2)| < 1 / 5 := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hr0 (Real.sqrt_nonneg _))]
        nlinarith [div_nonneg hr0 (Real.sqrt_nonneg (2 : ℝ))]
      rw [l2AmbiguitySetSeq_def, ite_eq_right_iff.mpr (by omega), mem_l2AmbiguitySet_iff]
      have hite0 : (if (0 : Fin 2) = 0 then sg else -sg) = sg :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
      have hite1 : (if (1 : Fin 2) = 0 then sg else -sg) = -sg :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      refine ⟨⟨fun s ↦ ?_, ?_⟩, ?_⟩
      · fin_cases s
        · change 0 ≤ empiricalDist X k ω 0 +
              (if (0 : Fin 2) = 0 then sg else -sg) * (r / Real.sqrt 2)
          rw [hite0]; linarith [(abs_lt.mp hle).1]
        · change 0 ≤ empiricalDist X k ω 1 +
              (if (1 : Fin 2) = 0 then sg else -sg) * (r / Real.sqrt 2)
          rw [hite1]; linarith [(abs_lt.mp hle).2, hp1]
      · rw [Fin.sum_univ_two, hite0, hite1]; linarith [hp1]
      · rw [l2Norm_def, Fin.sum_univ_two, Pi.sub_apply, Pi.sub_apply]
        rw [hite0, hite1, add_sub_cancel_left, add_sub_cancel_left]
        rw [show (sg * (r / Real.sqrt 2)) ^ 2 + (-sg * (r / Real.sqrt 2)) ^ 2 = r ^ 2 by
          rw [mul_pow, hsg, one_mul, mul_pow, neg_sq, hsg, one_mul, div_pow,
            Real.sq_sqrt (by norm_num)]; ring, Real.sqrt_sq hr0]
        exact hr_le
    have hx_mem : x ∈ l2AmbiguitySetSeq X δ 999 ω :=
      hball (by norm_num) (l2Radius_nonneg _ _ _) le_rfl hε999_bd (by linarith) (by linarith)
        hsgn_sq
    have hy_mem : y ∈ l2AmbiguitySetSeq X δ 1000 ω := by
      have hy_eq : y = fun s : Fin 2 ↦
          empiricalDist X 1000 ω s + (if s = 0 then -sgn else -(-sgn)) * (ε1000 / Real.sqrt 2) := by
        ext s; dsimp only [y]; split_ifs <;> ring
      rw [hy_eq]
      exact hball (by norm_num) (l2Radius_nonneg _ _ _) le_rfl hε1000_bd (by linarith)
        (by linarith) (by rw [neg_sq]; exact hsgn_sq)
    have h_viol := hω 1000 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) x hx_mem y hy_mem
    have hx0_y0 : (ε999 + ε1000) / Real.sqrt 2 + 4 / 10000 < (x 0 - y 0) * sgn := by
      have hite0 : (if (0 : Fin 2) = 0 then sgn else -sgn) = sgn :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
      rw [show (x 0 - y 0) * sgn =
          (empiricalDist X 999 ω 0 - empiricalDist X 1000 ω 0) * sgn +
            sgn ^ 2 * ((ε999 + ε1000) / Real.sqrt 2) by
          dsimp only [x, y]; rw [hite0]; ring, hsgn_sq, one_mul, hp1000_0_eq]
      dsimp only [sgn]
      rcases eq_or_ne (X 999 ω) 0 with h0 | hne0
      · have hne1 : X 999 ω ≠ 1 := by rw [h0]; decide
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h0),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h)]
        linarith
      · have h1 : X 999 ω = 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne0 h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)]
        linarith
    have hsum_xy : x 0 - y 0 = -(x 1 - y 1) := by
      have hx_sum : x 0 + x 1 = 1 := by
        simpa [Fin.sum_univ_two] using (l2AmbiguitySetSeq_subset_probSimplex X δ 999 ω hx_mem).2
      have hy_sum : y 0 + y 1 = 1 := by
        simpa [Fin.sum_univ_two] using (l2AmbiguitySetSeq_subset_probSimplex X δ 1000 ω hy_mem).2
      linarith
    have hnorm_eq : l2Norm (x - y) = Real.sqrt 2 * |(x 0 - y 0) * sgn| := by
      rw [l2Norm_def, Fin.sum_univ_two]; simp only [Pi.sub_apply]
      rw [show x 1 - y 1 = -(x 0 - y 0) by linarith, neg_sq, ← two_mul,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, abs_mul, hsgn_abs, mul_one]
    have hnorm_gt : 2 * ε999 < l2Norm (x - y) := by
      have hpos_val : 0 ≤ (x 0 - y 0) * sgn := by
        have h999 : 0 ≤ ε999 := l2Radius_nonneg _ _ _
        have h1000 : 0 ≤ ε1000 := l2Radius_nonneg _ _ _
        linarith [div_nonneg (add_nonneg h999 h1000) (Real.sqrt_nonneg (2 : ℝ))]
      rw [hnorm_eq, abs_of_nonneg hpos_val]
      have hmul := mul_lt_mul_of_pos_left hx0_y0 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
      have h_id : Real.sqrt 2 * ((ε999 + ε1000) / Real.sqrt 2 + 4 / 10000) =
          ε999 + ε1000 + 4 * Real.sqrt 2 / 10000 := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      linarith
    have hrhs_eq : 4 * Real.sqrt ((Fintype.card (Fin 2) : ℝ) *
        Real.log (Real.pi * ((1000 - 1 : ℕ) : ℝ) / Real.sqrt (3 * δ)) /
        ((1000 - 1 : ℕ) : ℝ)) = 2 * ε999 := by
      simp only [Fintype.card_fin, Nat.reduceSub]; rw [hε999_eq]; push_cast; ring
    linarith
  refine ⟨ℕ → Fin 2, inferInstance, μ, hμ, X, pStar, δ, hX, hindep, hpStar, hlaw, hδ0, hδ1,
    fun t ht ↦ l2AmbiguitySetSeq_containment hX hindep hpStar hlaw hδ0 hδ1 ht,
    lemma_union_bound_finite hδ0.le 1000 (fun ω ↦ l2AmbiguitySetSeq_zero X δ ω) hpStar
      (fun t _ ↦ (measurableSet_mem_l2AmbiguitySetSeq hX pStar δ t).nullMeasurableSet)
      (fun t ht ↦ l2AmbiguitySetSeq_containment hX hindep hpStar hlaw hδ0 hδ1
        (Finset.mem_Icc.mp ht).1), ?_⟩
  have hm_le := (measureReal_mono hbad_sub (measure_ne_top μ _)).trans hcheb
  linarith

end L2PathLengths

end Papers.arxiv_2304_05377

end
