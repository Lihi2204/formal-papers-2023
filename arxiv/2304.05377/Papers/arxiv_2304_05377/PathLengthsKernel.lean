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

public import Papers.arxiv_2304_05377.DualReformulations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Kernel-Based Path-Length Bounds and Erratum 2 Analysis

This module formalizes the kernel-based ambiguity set path-length bounds of Aigner et al.
(*Data-driven Distributionally Robust Optimization over Time*, `arXiv:2304.05377v1`, Section 3.2
and Appendix A.2) with the repaired spectral factor $\sqrt{\lambda}$ in place of $\lambda$:

1. **Analytic path-length bounds**: `kernelPathBound`, `kernelLinearPathBound`, nonnegativity
   (`kernelPathBound_nonneg`, `kernelLinearPathBound_nonneg`), and sublinear `o(T)` growth
   (`kernelPathBound_div_tendsto_zero`).
2. **Repaired consecutive-step bound (`\label{lemma:kernel_shrinking_difference}`)**:
   `lemma_kernel_shrinking_difference_det` and `lemma_kernel_shrinking_difference` with the
   exact `1 / √(hM.isHermitian.minEigenvalue)` factor.
3. **Repaired cumulative path-length bounds (`\label{lemma:all_path_lengths}` (2),
   `\label{thm:path_length_bounds}` (2))**: `lemma_all_path_lengths_kernel`,
   `thm_path_length_bounds_kernel`, `thm_path_length_bounds_kernel_infinite`, and
   `thm_path_length_bounds_kernel_iid`.
4. **Erratum 2 counterexample**: `erratum_kernel_path_lengths_counterexample` constructs
   `M = 10000 • 1` on `Fin 2` (`hM.isHermitian.minEigenvalue = 10000`, `C = 10000`) with an i.i.d.
   uniform binary stream, certifying `1 - δ` uniform containment while disproving the preprint's
   `λ`-denominator bounds at `t = 10` and `T = 10` on every sample path.

## Main declarations

- `Papers.«arxiv-2304.05377».kernelPathBound`,
  `Papers.«arxiv-2304.05377».kernelPathBound_def`,
  `Papers.«arxiv-2304.05377».kernelPathBound_nonneg`,
  `Papers.«arxiv-2304.05377».kernelPathBound_div_tendsto_zero`
- `Papers.«arxiv-2304.05377».kernelLinearPathBound`,
  `Papers.«arxiv-2304.05377».kernelLinearPathBound_def`,
  `Papers.«arxiv-2304.05377».kernelLinearPathBound_nonneg`
- `Papers.«arxiv-2304.05377».kernelRadius_deltaSeq_eq`,
  `Papers.«arxiv-2304.05377».lemma_kernel_shrinking_difference_det`,
  `Papers.«arxiv-2304.05377».lemma_kernel_shrinking_difference`
- `Papers.«arxiv-2304.05377».lemma_all_path_lengths_kernel`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_kernel`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_kernel_infinite`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_kernel_iid`
- `Papers.«arxiv-2304.05377».erratum_kernel_path_lengths_counterexample`

## Source correspondence

Anchored to `dro_via_online_learning.tex` Section 3.2 and
`extension.tex` Appendix A.2 (all theorems formalized under standard Lean axioms):

- `lemma:kernel_shrinking_difference`: `lemma_kernel_shrinking_difference_det`,
  `lemma_kernel_shrinking_difference`
- `lemma:all_path_lengths` (2), `thm:path_length_bounds` (2): `lemma_all_path_lengths_kernel`,
  `thm_path_length_bounds_kernel`, `thm_path_length_bounds_kernel_infinite`,
  `thm_path_length_bounds_kernel_iid`

## Formalization notes

**Erratum 2 (Kernel spectral factor $\sqrt{\lambda}$ vs. $\lambda$)**: In `extension.tex`
`\label{lemma:kernel_shrinking_difference}`, the proof writes $\|x\|_M \ge \lambda \|x\|_2$
instead of $\sqrt{\lambda} \|x\|_2$ for $M \succ 0$ with minimum eigenvalue $\lambda$. Consequently,
`\label{lemma:kernel_shrinking_difference}`, `\label{lemma:all_path_lengths}` (2), and
`\label{thm:path_length_bounds}` (2) carry $1 / \lambda$ and $1 / \lambda^2$ instead of the true
factors $1 / \sqrt{\lambda}$ and $1 / \lambda$, which fails on $M = 10000 \cdot I_2$ for all
sample paths at $t = 10$ / $T = 10$ (`erratum_kernel_path_lengths_counterexample`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2304_05377

/-! ### 1. Analytic, Kernel Empirical-Step, and Spectral Helpers -/

section KernelHelpers

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  have hharm := harmonic_le_one_add_log n
  have hcast : (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; simp
  rwa [← hcast]

private lemma sum_Icc_sub_two_inv_le_log {T : ℕ} (hT : 3 ≤ T) :
    ∑ t ∈ Finset.Icc 3 T, ((t - 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (T : ℝ) := by
  have hbij :
      ∑ t ∈ Finset.Icc 3 T, ((t - 1 : ℕ) : ℝ)⁻¹ = ∑ k ∈ Finset.Icc 2 (T - 1), (k : ℝ)⁻¹ := by
    refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Icc] at ht₁ ht₂; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  have hsplit : Finset.Icc 1 (T - 1) = insert 1 (Finset.Icc 2 (T - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum1 := sum_Icc_inv_le_one_add_log (T - 1)
  rw [hsplit, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 (T - 1))] at hsum1
  have hlog : Real.log ((T - 1 : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ T - 1))
      (by exact_mod_cast Nat.sub_le T 1)
  norm_num at hsum1
  linarith

private lemma sum_Icc_three_inv_le_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 3 T, (t : ℝ)⁻¹ ≤ Real.log (T : ℝ) := by
  have hsub : Finset.Icc 3 T ⊆ Finset.Icc 2 T := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢; omega
  have hsplit1 : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 := sum_Icc_inv_le_one_add_log T
  rw [hsplit1, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 T)] at h1
  norm_num at h1
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (by linarith)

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
      have hdiff_prod :
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
          rw [Real.sq_sqrt hk1.le]; push_cast; ring
        have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkn
        linear_combination hsq1 - hsq0
      have h1 : 1 ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        calc (1 : ℝ) = (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := hdiff_prod.symm
          _ ≤ (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hs_le)
          _ = 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by ring
      have hstep : (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        rw [← one_div, div_le_iff₀ hs_pos]; linarith
      linarith

private lemma sum_Icc_sub_two_inv_sqrt_le_two_sub {T : ℕ} (hT : 3 ≤ T) :
    ∑ t ∈ Finset.Icc 3 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * Real.sqrt (T : ℝ) - 2 := by
  have hsplit : Finset.Icc 2 T = insert 2 (Finset.Icc 3 T) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hbij :
      ∑ t ∈ Finset.Icc 2 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ =
        ∑ k ∈ Finset.range (T - 1), (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
    refine Finset.sum_bij (fun t _ ↦ t - 2) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_Icc] at ht₁ ht₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht
      have heq : t - 2 + 1 = t - 1 := by omega
      rw [heq]
  have hbase := sum_range_inv_sqrt_le (T - 1)
  rw [ite_eq_right_iff.mpr (by omega), ← hbij, hsplit,
    Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 T)] at hbase
  have hle : Real.sqrt ((T - 1 : ℕ) : ℝ) ≤ Real.sqrt (T : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le T 1)
  norm_num at hbase
  linarith

private lemma sum_Icc_inv_mul_sqrt_sub_one_le_two (T : ℕ) :
    ∑ t ∈ Finset.Icc 3 T, ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤ 2 := by
  rcases lt_or_ge T 3 with hT3 | hT3
  · simp [Finset.Icc_eq_empty (by omega : ¬ 3 ≤ T)]
  · have hterm : ∀ t ∈ Finset.Icc 3 T,
        ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤
          2 * ((Real.sqrt ((t - 2 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) := by
      intro t ht
      have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
      have ht2_pos : (0 : ℝ) < ((t - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 2)
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      have hs2 : 0 < Real.sqrt ((t - 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr ht2_pos
      have hs1 : 0 < Real.sqrt ((t - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr ht1_pos
      have hs_le : Real.sqrt ((t - 2 : ℕ) : ℝ) ≤ Real.sqrt ((t - 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : t - 2 ≤ t - 1))
      have hdiff :
          (Real.sqrt ((t - 1 : ℕ) : ℝ) - Real.sqrt ((t - 2 : ℕ) : ℝ)) *
            (Real.sqrt ((t - 1 : ℕ) : ℝ) + Real.sqrt ((t - 2 : ℕ) : ℝ)) = 1 := by
        have hsq1 : Real.sqrt ((t - 1 : ℕ) : ℝ) ^ 2 = ((t - 2 : ℕ) : ℝ) + 1 := by
          rw [Real.sq_sqrt ht1_pos.le, show (t - 1 : ℕ) = (t - 2) + 1 by omega]; push_cast; ring
        have hsq2 : Real.sqrt ((t - 2 : ℕ) : ℝ) ^ 2 = ((t - 2 : ℕ) : ℝ) := Real.sq_sqrt ht2_pos.le
        linear_combination hsq1 - hsq2
      have hprod_le :
          Real.sqrt ((t - 2 : ℕ) : ℝ) *
              (Real.sqrt ((t - 1 : ℕ) : ℝ) + Real.sqrt ((t - 2 : ℕ) : ℝ)) ≤ 2 * (t : ℝ) := by
        have ht1_le_t : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
        calc Real.sqrt ((t - 2 : ℕ) : ℝ) *
              (Real.sqrt ((t - 1 : ℕ) : ℝ) + Real.sqrt ((t - 2 : ℕ) : ℝ))
            ≤ Real.sqrt ((t - 1 : ℕ) : ℝ) * (2 * Real.sqrt ((t - 1 : ℕ) : ℝ)) :=
              mul_le_mul hs_le (by linarith) (by positivity) hs1.le
          _ = 2 * ((t - 1 : ℕ) : ℝ) := by
              rw [show Real.sqrt ((t - 1 : ℕ) : ℝ) * (2 * Real.sqrt ((t - 1 : ℕ) : ℝ)) =
                2 * Real.sqrt ((t - 1 : ℕ) : ℝ) ^ 2 by ring, Real.sq_sqrt ht1_pos.le]
          _ ≤ 2 * (t : ℝ) := by linarith
      have hnum_le :
          Real.sqrt ((t - 2 : ℕ) : ℝ) ≤
            2 * (t : ℝ) * (Real.sqrt ((t - 1 : ℕ) : ℝ) - Real.sqrt ((t - 2 : ℕ) : ℝ)) := by
        have hpos_sum : 0 < Real.sqrt ((t - 1 : ℕ) : ℝ) + Real.sqrt ((t - 2 : ℕ) : ℝ) := by
          positivity
        rw [← mul_le_mul_iff_left₀ hpos_sum]
        have hr :
            2 * (t : ℝ) * (Real.sqrt ((t - 1 : ℕ) : ℝ) - Real.sqrt ((t - 2 : ℕ) : ℝ)) *
              (Real.sqrt ((t - 1 : ℕ) : ℝ) + Real.sqrt ((t - 2 : ℕ) : ℝ)) = 2 * (t : ℝ) := by
          linear_combination (2 * (t : ℝ)) * hdiff
        linarith
      rw [show 2 * ((Real.sqrt ((t - 2 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) =
          2 * (Real.sqrt ((t - 1 : ℕ) : ℝ) - Real.sqrt ((t - 2 : ℕ) : ℝ)) /
            (Real.sqrt ((t - 2 : ℕ) : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ)) by
          field_simp [hs2.ne', hs1.ne'], ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hs1.le]
    have htel :
        ∑ t ∈ Finset.Icc 3 T,
            ((Real.sqrt ((t - 2 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) =
          1 - (Real.sqrt ((T - 1 : ℕ) : ℝ))⁻¹ := by
      clear hterm
      induction T, hT3 using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc 3 k), ih,
          show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega]
        ring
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
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : u ≠ 0 := by linarith
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (a * t)) (1 / u) u := by
      have hc := (Real.hasDerivAt_log (mul_ne_zero ha_pos.ne' hu0)).comp u
        (by simpa using (hasDerivAt_id u).const_mul a)
      refine hc.congr_deriv ?_; field_simp [ha_pos.ne', hu0]
    refine ((hd_log.div (hasDerivAt_id' u) hu0).congr_deriv ?_).hasDerivWithinAt
    field_simp [hu0]
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hlog : 1 ≤ Real.log (a * u) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (ha.trans (by nlinarith))
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog) (sq_nonneg u)

private lemma log_mul_div_le_of_le {a : ℝ} (ha : 9 / 8 ≤ a) {m n : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    Real.log (a * (n : ℝ)) / (n : ℝ) ≤ Real.log (a * (m : ℝ)) / (m : ℝ) := by
  have hexp3 : Real.exp 1 ≤ 3 * a := by have he := Real.exp_one_lt_d9; linarith
  have hanti := log_mul_div_antitoneOn hexp3
  have h3_le : ∀ {k : ℕ}, 3 ≤ k →
      Real.log (a * (k : ℝ)) / (k : ℝ) ≤ Real.log (a * 3) / 3 := fun {k} hk ↦
    hanti (by simp : (3 : ℝ) ∈ Set.Ici 3) (by rw [Set.mem_Ici]; exact_mod_cast hk)
      (by exact_mod_cast hk)
  have h3_to_2 : Real.log (a * 3) / 3 ≤ Real.log (a * 2) / 2 := by
    have hpow : (a * 3) ^ 2 ≤ (a * 2) ^ 3 := by nlinarith [sq_nonneg a]
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  rcases Nat.lt_or_ge m 3 with hm2 | hm3
  · obtain rfl : m = 2 := by omega
    rcases Nat.lt_or_ge n 3 with hn2 | hn3
    · obtain rfl : n = 2 := by omega
      exact le_rfl
    · exact (h3_le hn3).trans (by norm_num at h3_to_2 ⊢; exact h3_to_2)
  · exact hanti (by rw [Set.mem_Ici]; exact_mod_cast hm3)
      (by rw [Set.mem_Ici]; exact_mod_cast hm3.trans hmn) (by exact_mod_cast hmn)

private lemma log_inv_deltaSeq_one_eq {δ : ℝ} (hδ : 0 < δ) {t : ℕ} (ht : 1 ≤ t) :
    Real.log (1 / deltaSeq δ t) = 2 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have harg : 1 / deltaSeq δ t = (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) ^ 2 := by
    rw [deltaSeq_def, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hδ.ne', ht_pos.ne', Real.pi_ne_zero]
  rw [harg, Real.log_pow]; norm_num

private lemma nine_div_eight_le_pi_div_sqrt_six_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    9 / 8 ≤ Real.pi / Real.sqrt (6 * δ) := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hs_le : Real.sqrt (6 * δ) ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by linarith)
  have hsq : (9 / 8 * Real.sqrt 6) ^ 2 < Real.pi ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [Real.pi_gt_three]
  nlinarith [Real.pi_pos, Real.sqrt_nonneg 6]

private lemma one_div_eight_le_log_pi_div_sqrt_six_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 / 8 ≤ Real.log (Real.pi / Real.sqrt (6 * δ)) := by
  have hpow : Real.exp 1 ≤ (Real.pi / Real.sqrt (6 * δ)) ^ 8 := by
    have hge : Real.pi / Real.sqrt 6 ≤ Real.pi / Real.sqrt (6 * δ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith))
    have hsq_ge : (3 / 2 : ℝ) ≤ (Real.pi / Real.sqrt 6) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), le_div_iff₀ (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have h8_ge : (81 / 16 : ℝ) ≤ (Real.pi / Real.sqrt 6) ^ 8 := by
      have hpow4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hsq_ge 4
      rw [← pow_mul] at hpow4; norm_num at hpow4; exact hpow4
    linarith [Real.exp_one_lt_d9, pow_le_pow_left₀ (by positivity) hge 8]
  have hlog := Real.log_le_log (Real.exp_pos 1) hpow
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma half_lt_log_pi_mul_two_div_sqrt_six {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 / 2 < Real.log (Real.pi * 2 / Real.sqrt (6 * δ)) := by
  have hpow : Real.exp 1 < (Real.pi * 2 / Real.sqrt (6 * δ)) ^ 2 := by
    have hge : Real.pi * 2 / Real.sqrt 6 ≤ Real.pi * 2 / Real.sqrt (6 * δ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith))
    have hsq_ge : 6 < (Real.pi * 2 / Real.sqrt 6) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), lt_div_iff₀ (by norm_num)]
      nlinarith [Real.pi_gt_three]
    linarith [Real.exp_one_lt_d9, pow_le_pow_left₀ (by positivity) hge 2]
  have hlog := Real.log_lt_log (Real.exp_pos 1) hpow
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma one_lt_log_pi_mul_three_div_sqrt_six {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < Real.log (Real.pi * 3 / Real.sqrt (6 * δ)) := by
  have hpow : Real.exp 2 < (Real.pi * 3 / Real.sqrt (6 * δ)) ^ 2 := by
    have hge : Real.pi * 3 / Real.sqrt 6 ≤ Real.pi * 3 / Real.sqrt (6 * δ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith))
    have hsq_ge : 27 / 2 < (Real.pi * 3 / Real.sqrt 6) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), lt_div_iff₀ (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow2 : Real.exp 1 ^ 2 < (28 / 10 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
    norm_num at hpow2; linarith [pow_le_pow_left₀ (by positivity) hge 2]
  have hlog := Real.log_lt_log (Real.exp_pos 2) hpow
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

private lemma kernelNorm_le_sqrt_of_mem_probSimplex {S : Type*} [Fintype S]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    {p : S → ℝ} (hp : p ∈ probSimplex S) :
    kernelNorm M p ≤ Real.sqrt C := by
  rw [kernelNorm_def]
  refine Real.sqrt_le_sqrt ?_
  calc kernelNormSq M p
      = ∑ s : S, ∑ s' : S, p s * (M s s' * p s') := by
        simp only [kernelNormSq_def, dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ s : S, ∑ s' : S, p s * (C * p s') :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (abs_entry_le_of_posSemidef hM hdiag s s')) (hp.1 s'))
            (hp.1 s)
    _ = C * (∑ s : S, p s) * (∑ s' : S, p s') := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ = C := by rw [hp.2]; ring

private lemma empiricalDist_step_kernelNorm_le {Ω S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.PosSemidef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (X : ℕ → Ω → S) {t : ℕ} (ht : 2 ≤ t) (ω : Ω) :
    kernelNorm M (empiricalDist X (t - 1) ω - empiricalDist X t ω) ≤
      2 * Real.sqrt C / (t : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hm : 1 ≤ m := by omega
  rw [Nat.succ_sub_one, empiricalDist_sub_succ_eq X hm ω, kernelNorm_smul M,
    abs_of_nonneg (by positivity)]
  have h1 := kernelNorm_le_sqrt_of_mem_probSimplex hM hdiag (empiricalDist_mem_probSimplex X hm ω)
  have h2_mem : (fun s : S ↦ if X m ω = s then (1 : ℝ) else 0) ∈ probSimplex S := by
    simpa only [eq_comm] using single_mem_probSimplex (X m ω)
  have h2 := kernelNorm_le_sqrt_of_mem_probSimplex hM hdiag h2_mem
  have htri : kernelNorm M (empiricalDist X m ω - fun s ↦ if X m ω = s then (1 : ℝ) else 0) ≤
      kernelNorm M (empiricalDist X m ω) +
        kernelNorm M (fun s ↦ if X m ω = s then (1 : ℝ) else 0) := by
    rw [sub_eq_add_neg]; exact (kernelNorm_add_le hM _ _).trans_eq (by rw [kernelNorm_neg])
  calc ((m + 1 : ℕ) : ℝ)⁻¹ *
        kernelNorm M (empiricalDist X m ω - fun s ↦ if X m ω = s then (1 : ℝ) else 0)
      ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * (2 * Real.sqrt C) := mul_le_mul_of_nonneg_left (by linarith)
          (by positivity)
    _ = 2 * Real.sqrt C / ((m + 1 : ℕ) : ℝ) := by ring

private lemma fin2_uniform_iid_space :
    ∃ (μ : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure μ),
      (∀ k : ℕ, Measurable (fun ω : ℕ → Fin 2 ↦ ω k)) ∧
      iIndepFun (fun k (ω : ℕ → Fin 2) ↦ ω k) μ ∧
      (![(1 / 2 : ℝ), 1 / 2] ∈ probSimplex (Fin 2)) ∧
      (∀ k (s : Fin 2), μ.real {ω | ω k = s} = (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) s) := by
  let ν : Measure (Fin 2) := MeasureTheory.uniformProbMeasure (id : Fin 2 → Fin 2)
  have hν_prob : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_uniformProbMeasure id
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

end KernelHelpers

/-! ### 2. Kernel-Based Path-Length Bounds and Erratum 2 -/

section KernelPathLengths

/-- Repaired quadratic path-length bound `h(T)` for kernel-based ambiguity sets with positive
definite kernel matrix `M`, diagonal bound `C`, and minimum eigenvalue `lam`:
`(1/2) (2 + 4 √C / √lam)^2 + (32 C / lam) log(π T / √(6 δ)) (1 + log T)`. -/
def kernelPathBound (C lam : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / Real.sqrt lam) ^ 2 +
    (32 * C / lam) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
      (1 + Real.log (T : ℝ))

/-- Definitional equation for `kernelPathBound`. -/
theorem kernelPathBound_def (C lam : ℝ) (T : ℕ) (δ : ℝ) :
    kernelPathBound C lam T δ =
      (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / Real.sqrt lam) ^ 2 +
        (32 * C / lam) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
          (1 + Real.log (T : ℝ)) := by rfl

/-- Nonnegativity of `kernelPathBound C lam T δ` for `0 ≤ C`, `0 < lam`, `0 < δ < 1`, and
`1 ≤ T`. -/
theorem kernelPathBound_nonneg {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) : 0 ≤ kernelPathBound C lam T δ := by
  have hlog_c : 0 ≤ Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) := by
    have hle : Real.pi / Real.sqrt (6 * δ) ≤ Real.pi * (T : ℝ) / Real.sqrt (6 * δ) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hT))
        (Real.sqrt_nonneg _)
    linarith [one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1,
      Real.log_le_log (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))) hle]
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  rw [kernelPathBound_def]; positivity

/-- Sublinear growth `kernelPathBound C lam T δ / T → 0` as `T → ∞`. -/
theorem kernelPathBound_div_tendsto_zero (C lam : ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun T : ℕ ↦ kernelPathBound C lam T δ / (T : ℝ)) atTop (𝓝 0) := by
  let c0 : ℝ := (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / Real.sqrt lam) ^ 2
  have h1 : Tendsto (fun T : ℕ ↦ c0 / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun T : ℕ ↦ (32 * C / lam) * Real.log ((Real.pi / Real.sqrt (6 * δ)) *
      (T : ℝ)) * (1 + Real.log (T : ℝ)) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_log_mul_add_div_atTop (32 * C / lam) 1
      (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))
  have heq : (fun T : ℕ ↦ kernelPathBound C lam T δ / (T : ℝ)) =
      fun T : ℕ ↦ c0 / (T : ℝ) + (32 * C / lam) *
        Real.log ((Real.pi / Real.sqrt (6 * δ)) * (T : ℝ)) * (1 + Real.log (T : ℝ)) / (T : ℝ) := by
    ext T; rw [kernelPathBound_def]; dsimp only [c0]
    rw [add_div, mul_div_right_comm Real.pi (T : ℝ) (Real.sqrt (6 * δ))]
  rw [heq]; simpa using h1.add h2

/-- Repaired linear path-length bound `h'(T)` for kernel-based ambiguity sets:
`(16 √C / √lam) √(T log(π T / √(6 δ)))`. -/
def kernelLinearPathBound (C lam : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  (16 * Real.sqrt C / Real.sqrt lam) *
    Real.sqrt ((T : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)))

/-- Definitional equation for `kernelLinearPathBound`. -/
theorem kernelLinearPathBound_def (C lam : ℝ) (T : ℕ) (δ : ℝ) :
    kernelLinearPathBound C lam T δ =
      (16 * Real.sqrt C / Real.sqrt lam) *
        Real.sqrt ((T : ℝ) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ))) := by rfl

/-- Nonnegativity of `kernelLinearPathBound C lam T δ`. -/
theorem kernelLinearPathBound_nonneg (C lam : ℝ) (T : ℕ) (δ : ℝ) :
    0 ≤ kernelLinearPathBound C lam T δ := by rw [kernelLinearPathBound_def]; positivity

/-- Exact simplification of `kernelRadius C t (deltaSeq δ t)` for `0 < δ` and `1 ≤ t`. -/
theorem kernelRadius_deltaSeq_eq (C : ℝ) {δ : ℝ} (hδ0 : 0 < δ) {t : ℕ} (ht : 1 ≤ t) :
    kernelRadius C t (deltaSeq δ t) =
      2 * (Real.sqrt C / Real.sqrt (t : ℝ)) *
        (1 + Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))) := by
  rw [kernelRadius_def, log_inv_deltaSeq_one_eq hδ0 ht]
  rw [show 2 * (2 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ))) =
      2 ^ 2 * Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

private lemma kernelAmbiguitySetSeq_step_l2_le {Ω S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ω : Ω) {t : ℕ} (ht : 2 ≤ t)
    {x y : S → ℝ} (hx : x ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω)
    (hy : y ∈ kernelAmbiguitySetSeq M C X δ t ω) :
    l2Norm (x - y) ≤
      (if t = 2 then 2 * Real.sqrt C else
        4 * Real.sqrt C *
          (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
            Real.sqrt ((t - 1 : ℕ) : ℝ) +
          2 * Real.sqrt C / (t : ℝ)) / Real.sqrt hM.isHermitian.minEigenvalue := by
  have hlam_pos : 0 < hM.isHermitian.minEigenvalue := hM.minEigenvalue_pos
  have hx_simp := kernelAmbiguitySetSeq_subset_probSimplex M C X δ (t - 1) ω hx
  have hy_simp := kernelAmbiguitySetSeq_subset_probSimplex M C X δ t ω hy
  have hl2_ker :
      l2Norm (x - y) ≤ kernelNorm M (x - y) / Real.sqrt hM.isHermitian.minEigenvalue := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hlam_pos), mul_comm]
    exact sqrt_minEigenvalue_mul_l2Norm_le_kernelNorm hM (x - y)
  refine hl2_ker.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  split_ifs with ht2
  · have hx_k := kernelNorm_le_sqrt_of_mem_probSimplex hM.posSemidef hdiag hx_simp
    have hy_k := kernelNorm_le_sqrt_of_mem_probSimplex hM.posSemidef hdiag hy_simp
    have htri : kernelNorm M (x - y) ≤ kernelNorm M x + kernelNorm M y := by
      rw [sub_eq_add_neg]; exact (kernelNorm_add_le hM.posSemidef x (-y)).trans_eq
        (by rw [kernelNorm_neg])
    linarith
  · have ht3 : 3 ≤ t := by omega
    have ht1_ge2 : 2 ≤ t - 1 := by omega
    rw [kernelAmbiguitySetSeq_def, ite_eq_right_iff.mpr (by omega),
      mem_kernelAmbiguitySet_iff] at hx
    rw [kernelAmbiguitySetSeq_def, ite_eq_right_iff.mpr (by omega),
      mem_kernelAmbiguitySet_iff] at hy
    have htri1 : kernelNorm M (x - y) ≤
        kernelNorm M (x - empiricalDist X (t - 1) ω) +
          kernelNorm M (empiricalDist X (t - 1) ω - y) := by
      rw [show x - y = (x - empiricalDist X (t - 1) ω) + (empiricalDist X (t - 1) ω - y) by ring]
      exact kernelNorm_add_le hM.posSemidef _ _
    have htri2 : kernelNorm M (empiricalDist X (t - 1) ω - y) ≤
        kernelNorm M (empiricalDist X (t - 1) ω - empiricalDist X t ω) +
          kernelNorm M (y - empiricalDist X t ω) := by
      rw [show empiricalDist X (t - 1) ω - y =
          (empiricalDist X (t - 1) ω - empiricalDist X t ω) + (empiricalDist X t ω - y) by ring,
        ← kernelNorm_neg M (y - empiricalDist X t ω), neg_sub]
      exact kernelNorm_add_le hM.posSemidef _ _
    have hstep := empiricalDist_step_kernelNorm_le hM.posSemidef hdiag X ht ω
    have hr_mono : kernelRadius C t (deltaSeq δ t) ≤
        kernelRadius C (t - 1) (deltaSeq δ (t - 1)) := by
      rw [kernelRadius_deltaSeq_eq C hδ0 (by omega : 1 ≤ t),
        kernelRadius_deltaSeq_eq C hδ0 (by omega : 1 ≤ t - 1)]
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 1 ≤ t)
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
      have hL1 : 0 ≤ Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) := by
        have hle2 : Real.pi * 2 / Real.sqrt (6 * δ) ≤
            Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast ht1_ge2)
            Real.pi_pos.le) (Real.sqrt_nonneg _)
        linarith [half_lt_log_pi_mul_two_div_sqrt_six hδ0 hδ1,
          Real.log_le_log (by positivity) hle2]
      have hL_le : Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) ≤
          Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le t 1) Real.pi_pos.le)
          (Real.sqrt_nonneg _))
      have h_sqrt_t :
          (1 + Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))) / Real.sqrt (t : ℝ) ≤
            (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
              Real.sqrt ((t - 1 : ℕ) : ℝ) := by
        have hlog_mono := log_mul_div_le_of_le (nine_div_eight_le_pi_div_sqrt_six_mul hδ0 hδ1)
          ht1_ge2 (by omega : t - 1 ≤ t)
        have hlog_mono' : Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ) ≤
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ) := by
          simpa [mul_div_right_comm] using hlog_mono
        have hsqrt_mono :
            Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ))) / Real.sqrt (t : ℝ) ≤
              Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ))) /
                Real.sqrt ((t - 1 : ℕ) : ℝ) := by
          rw [← Real.sqrt_div (by linarith), ← Real.sqrt_div (by linarith)]
          exact Real.sqrt_le_sqrt hlog_mono'
        have h1_mono : 1 / Real.sqrt (t : ℝ) ≤ 1 / Real.sqrt ((t - 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr ht1_pos)
            (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le t 1))
        linarith [add_div (1 : ℝ) (Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ))))
            (Real.sqrt (t : ℝ)),
          add_div (1 : ℝ) (Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ))))
            (Real.sqrt ((t - 1 : ℕ) : ℝ))]
      calc 2 * (Real.sqrt C / Real.sqrt (t : ℝ)) *
            (1 + Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ))))
          = 2 * Real.sqrt C *
              ((1 + Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))) /
                Real.sqrt (t : ℝ)) := by ring
        _ ≤ 2 * Real.sqrt C *
              ((1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
                Real.sqrt ((t - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h_sqrt_t (by positivity)
        _ = 2 * (Real.sqrt C / Real.sqrt ((t - 1 : ℕ) : ℝ)) *
              (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) := by
            ring
    have hr_eq :
        2 * kernelRadius C (t - 1) (deltaSeq δ (t - 1)) =
          4 * Real.sqrt C *
            (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
              Real.sqrt ((t - 1 : ℕ) : ℝ) := by
      rw [kernelRadius_deltaSeq_eq C hδ0 (by omega : 1 ≤ t - 1)]; ring
    linarith [hx.2, hy.2]

/-- **Repaired deterministic consecutive-step bound for kernel ambiguity sets**
(`\label{lemma:kernel_shrinking_difference}`): for any `x ∈ P_{t-1}` and `y ∈ P_t` in
`kernelAmbiguitySetSeq M C X δ`, `‖x - y‖₂` is bounded with exact
`1 / √hM.isHermitian.minEigenvalue` scaling. -/
theorem lemma_kernel_shrinking_difference_det {Ω S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ω : Ω) :
    (∀ x ∈ kernelAmbiguitySetSeq M C X δ 0 ω, ∀ y ∈ kernelAmbiguitySetSeq M C X δ 1 ω,
      l2Norm (x - y) ≤ 2 * Real.sqrt C / Real.sqrt hM.isHermitian.minEigenvalue) ∧
    (∀ {t : ℕ}, 2 ≤ t → ∀ x ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω,
      ∀ y ∈ kernelAmbiguitySetSeq M C X δ t ω,
      l2Norm (x - y) ≤
        (4 * Real.sqrt C *
          (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
            Real.sqrt ((t - 1 : ℕ) : ℝ) +
          2 * Real.sqrt C / (t : ℝ)) / Real.sqrt hM.isHermitian.minEigenvalue) := by
  have hlam_pos : 0 < hM.isHermitian.minEigenvalue := hM.minEigenvalue_pos
  refine ⟨fun x hx y hy ↦ ?_, fun {t} ht x hx y hy ↦ ?_⟩
  · have hl2_ker :
        l2Norm (x - y) ≤ kernelNorm M (x - y) / Real.sqrt hM.isHermitian.minEigenvalue := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hlam_pos), mul_comm]
      exact sqrt_minEigenvalue_mul_l2Norm_le_kernelNorm hM (x - y)
    have htri : kernelNorm M (x - y) ≤ kernelNorm M x + kernelNorm M y := by
      rw [sub_eq_add_neg]; exact (kernelNorm_add_le hM.posSemidef x (-y)).trans_eq
        (by rw [kernelNorm_neg])
    have hx_k := kernelNorm_le_sqrt_of_mem_probSimplex hM.posSemidef hdiag
      (kernelAmbiguitySetSeq_subset_probSimplex M C X δ 0 ω hx)
    have hy_k := kernelNorm_le_sqrt_of_mem_probSimplex hM.posSemidef hdiag
      (kernelAmbiguitySetSeq_subset_probSimplex M C X δ 1 ω hy)
    exact hl2_ker.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · refine (kernelAmbiguitySetSeq_step_l2_le hM hdiag X hδ0 hδ1 ω ht hx hy).trans
      (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    split_ifs with ht2
    · subst ht2
      have hlog_nn : 0 ≤ Real.log (Real.pi * ((2 - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) := by
        simpa using (one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1).trans' (by norm_num)
      have hs_nn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
      simp only [Nat.reduceSub, Nat.cast_one, mul_one, Real.sqrt_one, div_one, Nat.cast_ofNat]
      have hnonneg : 0 ≤ 2 * Real.sqrt C + 4 * Real.sqrt C *
          Real.sqrt (Real.log (Real.pi / Real.sqrt (6 * δ))) := by positivity
      linarith
    · exact le_rfl

/-- **Repaired probabilistic consecutive-step bound for kernel ambiguity sets**
(`\label{lemma:kernel_shrinking_difference}`): with probability at least `1 - δ`, the repaired
`1 / √hM.isHermitian.minEigenvalue` consecutive-step bound holds on `kernelAmbiguitySetSeq`. -/
theorem lemma_kernel_shrinking_difference {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [Nonempty S] [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ) :
    1 - δ ≤ μ.real {ω |
      (∀ x ∈ kernelAmbiguitySetSeq M C X δ 0 ω, ∀ y ∈ kernelAmbiguitySetSeq M C X δ 1 ω,
        l2Norm (x - y) ≤ 2 * Real.sqrt C / Real.sqrt hM.isHermitian.minEigenvalue) ∧
      (∀ t ∈ Finset.Icc 2 T,
        ∀ x ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω,
        ∀ y ∈ kernelAmbiguitySetSeq M C X δ t ω,
          l2Norm (x - y) ≤
            (4 * Real.sqrt C *
              (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
                Real.sqrt ((t - 1 : ℕ) : ℝ) +
              2 * Real.sqrt C / (t : ℝ)) / Real.sqrt hM.isHermitian.minEigenvalue)} := by
  have heq : {ω |
      (∀ x ∈ kernelAmbiguitySetSeq M C X δ 0 ω, ∀ y ∈ kernelAmbiguitySetSeq M C X δ 1 ω,
        l2Norm (x - y) ≤ 2 * Real.sqrt C / Real.sqrt hM.isHermitian.minEigenvalue) ∧
      (∀ t ∈ Finset.Icc 2 T,
        ∀ x ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω,
        ∀ y ∈ kernelAmbiguitySetSeq M C X δ t ω,
          l2Norm (x - y) ≤
            (4 * Real.sqrt C *
              (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
                Real.sqrt ((t - 1 : ℕ) : ℝ) +
              2 * Real.sqrt C / (t : ℝ)) / Real.sqrt hM.isHermitian.minEigenvalue)} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hdet := lemma_kernel_shrinking_difference_det hM hdiag X hδ0 hδ1 ω
    exact ⟨hdet.1, fun t ht ↦ hdet.2 (Finset.mem_Icc.mp ht).1⟩
  rw [heq, probReal_univ]; linarith

private lemma kernel_quad_path_le_of_mem {Ω S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) (ω : Ω)
    {pt qt : ℕ → EuclideanSpace ℝ S}
    (hmem : ∀ t ∈ Finset.Icc 1 T,
      WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
        WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) :
    ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
      kernelPathBound C hM.isHermitian.minEigenvalue T δ := by
  set lam : ℝ := hM.isHermitian.minEigenvalue
  have hlam_pos : 0 < lam := hM.minEigenvalue_pos
  have hs0 : S := Classical.arbitrary S
  have hdiag0 : 0 ≤ M hs0 hs0 := hM.posSemidef.diag_nonneg
  have hC_nn : 0 ≤ C := hdiag0.trans (hdiag hs0)
  have hdet := lemma_kernel_shrinking_difference_det hM hdiag X hδ0 hδ1 ω
  have hstep12 : ∀ t ∈ Finset.Icc 1 T, t ≤ 2 →
      (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ 2 * C / lam := fun t ht ht2 ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hmt := hmem t ht
    rw [norm_eq_l2Norm, WithLp.ofLp_sub]
    have hl2_bd : l2Norm (WithLp.ofLp (pt t) - WithLp.ofLp (qt t)) ≤
        2 * Real.sqrt C / Real.sqrt lam := by
      rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
      · exact hdet.1 _ hmt.1 _ hmt.2
      · simpa using kernelAmbiguitySetSeq_step_l2_le hM hdiag X hδ0 hδ1 ω le_rfl hmt.1 hmt.2
    have hsq : l2Norm (WithLp.ofLp (pt t) - WithLp.ofLp (qt t)) ^ 2 ≤
        (2 * Real.sqrt C / Real.sqrt lam) ^ 2 :=
      pow_le_pow_left₀ (l2Norm_nonneg _) hl2_bd 2
    have hsq_eq : (2 * Real.sqrt C / Real.sqrt lam) ^ 2 = 4 * C / lam := by
      rw [div_pow, mul_pow, Real.sq_sqrt hC_nn, Real.sq_sqrt hlam_pos.le]; ring
    rw [hsq_eq] at hsq
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq (by ring)
  rcases lt_or_ge T 3 with hT3 | hT3
  · have hsum_le : ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ 4 * C / lam := by
      calc ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2
          ≤ ∑ _t ∈ Finset.Icc 1 T, (2 * C / lam) :=
            Finset.sum_le_sum fun t ht ↦ hstep12 t ht (by have := (Finset.mem_Icc.mp ht).2; omega)
        _ = (T : ℝ) * (2 * C / lam) := by simp [Nat.card_Icc]
        _ ≤ 2 * (2 * C / lam) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : T ≤ 2)) (by positivity)
        _ = 4 * C / lam := by ring
    have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
    have hlog_c : 0 ≤ Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) := by
      have hle : Real.pi / Real.sqrt (6 * δ) ≤ Real.pi * (T : ℝ) / Real.sqrt (6 * δ) :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hT))
          (Real.sqrt_nonneg _)
      linarith [one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1,
        Real.log_le_log (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))) hle]
    have hconst : 4 * C / lam ≤ (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / Real.sqrt lam) ^ 2 := by
      have hsq_eq : (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / Real.sqrt lam) ^ 2 =
          2 + 8 * Real.sqrt C / Real.sqrt lam + 8 * C / lam := by
        have hc : (Real.sqrt C / Real.sqrt lam) ^ 2 = C / lam := by
          rw [div_pow, Real.sq_sqrt hC_nn, Real.sq_sqrt hlam_pos.le]
        linear_combination 8 * hc
      rw [hsq_eq]
      have h1 : 0 ≤ 2 + 8 * Real.sqrt C / Real.sqrt lam := by positivity
      have h2 : 4 * C / lam ≤ 8 * C / lam := by gcongr; norm_num
      linarith
    rw [kernelPathBound_def]
    have htail_nn : 0 ≤ (32 * C / lam) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
        (1 + Real.log (T : ℝ)) := by positivity
    linarith
  · have hsplit1 : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 2 T = insert 2 (Finset.Icc 3 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_bd := hstep12 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩) (by norm_num)
    have h2_bd := hstep12 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) le_rfl
    let L : ℝ := Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ))
    have hL_gt1 : 1 < L := by
      have hle : Real.pi * 3 / Real.sqrt (6 * δ) ≤ Real.pi * (T : ℝ) / Real.sqrt (6 * δ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hT3)
          Real.pi_pos.le) (Real.sqrt_nonneg _)
      exact (one_lt_log_pi_mul_three_div_sqrt_six hδ0 hδ1).trans_le
        (Real.log_le_log (by positivity) hle)
    have hL_nn : 0 ≤ L := by linarith
    have hsq_L : (1 + Real.sqrt L) ^ 2 ≤ 4 * L := by
      have h1_lt : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL_gt1.le
      have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_nn
      nlinarith
    have htail : ∀ t ∈ Finset.Icc 3 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
        (32 * C / lam) * L * ((t - 1 : ℕ) : ℝ)⁻¹ +
          (16 * C / lam) * L * ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ +
          (2 * C / lam) * ((t : ℝ) ^ 2)⁻¹ := fun t ht ↦ by
      have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      have hmt := hmem t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)
      have hdiff := hdet.2 (by omega : 2 ≤ t) _ hmt.1 _ hmt.2
      rw [norm_eq_l2Norm, WithLp.ofLp_sub]
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
      have hlog_le : Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) ≤ L :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : t - 1 ≤ T)) Real.pi_pos.le)
          (Real.sqrt_nonneg _))
      have hstep_ub : l2Norm (WithLp.ofLp (pt t) - WithLp.ofLp (qt t)) ≤
          (4 * Real.sqrt C * (1 + Real.sqrt L) / Real.sqrt ((t - 1 : ℕ) : ℝ) +
            2 * Real.sqrt C / (t : ℝ)) / Real.sqrt lam := by
        refine hdiff.trans (div_le_div_of_nonneg_right (add_le_add ?_ le_rfl)
          (Real.sqrt_nonneg _))
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Real.sqrt_le_sqrt hlog_le)) (by positivity)) (Real.sqrt_nonneg _)
      have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) hstep_ub 2
      have hexp :
          (1 / 2 : ℝ) * ((4 * Real.sqrt C * (1 + Real.sqrt L) / Real.sqrt ((t - 1 : ℕ) : ℝ) +
              2 * Real.sqrt C / (t : ℝ)) / Real.sqrt lam) ^ 2 =
            (8 * C / lam) * (1 + Real.sqrt L) ^ 2 * ((t - 1 : ℕ) : ℝ)⁻¹ +
              (8 * C / lam) * (1 + Real.sqrt L) * ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ +
              (2 * C / lam) * ((t : ℝ) ^ 2)⁻¹ := by
        have hc : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC_nn
        have hl : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
        have ht1s : Real.sqrt ((t - 1 : ℕ) : ℝ) ^ 2 = ((t - 1 : ℕ) : ℝ) := Real.sq_sqrt ht1_pos.le
        rw [div_pow, add_pow_two, div_pow, div_pow]
        ring_nf
        simp only [inv_pow, hc, hl, ht1s]
        ring
      have h_lin1 : (8 * C / lam) * (1 + Real.sqrt L) ^ 2 * ((t - 1 : ℕ) : ℝ)⁻¹ ≤
          (32 * C / lam) * L * ((t - 1 : ℕ) : ℝ)⁻¹ := by
        have h1 : (8 * C / lam) * (1 + Real.sqrt L) ^ 2 ≤ (32 * C / lam) * L :=
          (mul_le_mul_of_nonneg_left hsq_L (by positivity)).trans_eq (by ring)
        exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr ht1_pos.le)
      have h_lin2 : (8 * C / lam) * (1 + Real.sqrt L) *
            ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤
          (16 * C / lam) * L * ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ := by
        have h1L : 1 + Real.sqrt L ≤ 2 * L := by
          have h1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL_gt1.le
          have h2 : Real.sqrt L ≤ L := by nlinarith [Real.sqrt_sq hL_nn]
          linarith
        have h1 : (8 * C / lam) * (1 + Real.sqrt L) ≤ (16 * C / lam) * L :=
          (mul_le_mul_of_nonneg_left h1L (by positivity)).trans_eq (by ring)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    have hsum_tail :
        ∑ t ∈ Finset.Icc 3 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
          (32 * C / lam) * L * Real.log (T : ℝ) + (32 * C / lam) * L + C / lam := by
      calc ∑ t ∈ Finset.Icc 3 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2
          ≤ (32 * C / lam) * L * (∑ t ∈ Finset.Icc 3 T, ((t - 1 : ℕ) : ℝ)⁻¹) +
              (16 * C / lam) * L *
                (∑ t ∈ Finset.Icc 3 T, ((t : ℝ) * Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) +
              (2 * C / lam) * (∑ t ∈ Finset.Icc 3 T, ((t : ℝ) ^ 2)⁻¹) := by
            refine (Finset.sum_le_sum htail).trans_eq ?_
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (32 * C / lam) * L * Real.log (T : ℝ) + (16 * C / lam) * L * 2 +
              (2 * C / lam) * (1 / 2) :=
            add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left (sum_Icc_sub_two_inv_le_log hT3) (by positivity))
              (mul_le_mul_of_nonneg_left (sum_Icc_inv_mul_sqrt_sub_one_le_two T) (by positivity)))
              (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_half T) (by positivity))
        _ = (32 * C / lam) * L * Real.log (T : ℝ) + (32 * C / lam) * L + C / lam := by ring
    have hconst : 5 * C / lam ≤ (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / Real.sqrt lam) ^ 2 := by
      have hsq_eq : (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / Real.sqrt lam) ^ 2 =
          2 + 8 * Real.sqrt C / Real.sqrt lam + 8 * C / lam := by
        have hc : (Real.sqrt C / Real.sqrt lam) ^ 2 = C / lam := by
          rw [div_pow, Real.sq_sqrt hC_nn, Real.sq_sqrt hlam_pos.le]
        linear_combination 8 * hc
      rw [hsq_eq]
      have h1 : 0 ≤ 2 + 8 * Real.sqrt C / Real.sqrt lam := by positivity
      have h2 : 5 * C / lam ≤ 8 * C / lam := by gcongr; norm_num
      linarith
    have h5 : 2 * C / lam + 2 * C / lam + C / lam = 5 * C / lam := by ring
    rw [hsplit1, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 T),
      hsplit2, Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 T), kernelPathBound_def]
    dsimp only [L] at hsum_tail
    have hmul_add : (32 * C / lam) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) *
        (1 + Real.log (T : ℝ)) =
        (32 * C / lam) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) * Real.log (T : ℝ) +
          (32 * C / lam) * Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ)) := by ring
    linarith

private lemma kernel_linear_path_le_of_mem {Ω S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) (ω : Ω)
    {pt qt : ℕ → EuclideanSpace ℝ S}
    (hmem : ∀ t ∈ Finset.Icc 2 T,
      WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
        WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) :
    ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤
      kernelLinearPathBound C hM.isHermitian.minEigenvalue T δ := by
  set lam : ℝ := hM.isHermitian.minEigenvalue
  have hlam_pos : 0 < lam := hM.minEigenvalue_pos
  have hs0 : S := Classical.arbitrary S
  have hdiag0 : 0 ≤ M hs0 hs0 := hM.posSemidef.diag_nonneg
  have hC_nn : 0 ≤ C := hdiag0.trans (hdiag hs0)
  have hdet := lemma_kernel_shrinking_difference_det hM hdiag X hδ0 hδ1 ω
  rcases lt_or_ge T 3 with hT3 | hT3
  · rcases eq_or_lt_of_le hT with rfl | hT2
    · simp [kernelLinearPathBound_nonneg]
    · obtain rfl : T = 2 := by omega
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hmt := hmem 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      rw [norm_eq_l2Norm, WithLp.ofLp_sub]
      have h2_bd : l2Norm (WithLp.ofLp (pt 2) - WithLp.ofLp (qt 2)) ≤
          2 * Real.sqrt C / Real.sqrt lam := by
        simpa using kernelAmbiguitySetSeq_step_l2_le hM hdiag X hδ0 hδ1 ω le_rfl hmt.1 hmt.2
      rw [kernelLinearPathBound_def]
      have hL2 := half_lt_log_pi_mul_two_div_sqrt_six hδ0 hδ1
      have h1 : 1 ≤ Real.sqrt (((2 : ℕ) : ℝ) *
          Real.log (Real.pi * ((2 : ℕ) : ℝ) / Real.sqrt (6 * δ))) := by
        rw [Real.one_le_sqrt]; push_cast; linarith
      have h16 : 2 * Real.sqrt C / Real.sqrt lam ≤ (16 * Real.sqrt C / Real.sqrt lam) *
          Real.sqrt (((2 : ℕ) : ℝ) * Real.log (Real.pi * ((2 : ℕ) : ℝ) / Real.sqrt (6 * δ))) := by
        have h16_le : 2 * Real.sqrt C / Real.sqrt lam ≤ 16 * Real.sqrt C / Real.sqrt lam := by
          have hpos : 0 ≤ Real.sqrt C / Real.sqrt lam := by positivity
          rw [show 2 * Real.sqrt C / Real.sqrt lam = 2 * (Real.sqrt C / Real.sqrt lam) by ring,
            show 16 * Real.sqrt C / Real.sqrt lam = 16 * (Real.sqrt C / Real.sqrt lam) by ring]
          linarith
        exact h16_le.trans (le_mul_of_one_le_right (by positivity) h1)
      exact h2_bd.trans h16
  · have hsplit2 : Finset.Icc 2 T = insert 2 (Finset.Icc 3 T) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2_bd : ‖pt 2 - qt 2‖ ≤ 2 * Real.sqrt C / Real.sqrt lam := by
      have hmt := hmem 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      rw [norm_eq_l2Norm, WithLp.ofLp_sub]
      simpa using kernelAmbiguitySetSeq_step_l2_le hM hdiag X hδ0 hδ1 ω le_rfl hmt.1 hmt.2
    let L : ℝ := Real.log (Real.pi * (T : ℝ) / Real.sqrt (6 * δ))
    have hL_gt1 : 1 < L := by
      have hle : Real.pi * 3 / Real.sqrt (6 * δ) ≤ Real.pi * (T : ℝ) / Real.sqrt (6 * δ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hT3)
          Real.pi_pos.le) (Real.sqrt_nonneg _)
      exact (one_lt_log_pi_mul_three_div_sqrt_six hδ0 hδ1).trans_le
        (Real.log_le_log (by positivity) hle)
    have htail : ∀ t ∈ Finset.Icc 3 T, ‖pt t - qt t‖ ≤
        (Real.sqrt C / Real.sqrt lam) *
          (4 * (1 + Real.sqrt L) * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ + 2 * (t : ℝ)⁻¹) := by
      intro t ht
      have ht3 : 3 ≤ t := (Finset.mem_Icc.mp ht).1
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      have hmt := hmem t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)
      have hdiff := hdet.2 (by omega : 2 ≤ t) _ hmt.1 _ hmt.2
      rw [norm_eq_l2Norm, WithLp.ofLp_sub]
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
      have hlog_le : Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) ≤ L :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : t - 1 ≤ T)) Real.pi_pos.le)
          (Real.sqrt_nonneg _))
      have h1 : (4 * Real.sqrt C *
          (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
            Real.sqrt ((t - 1 : ℕ) : ℝ) +
          2 * Real.sqrt C / (t : ℝ)) / Real.sqrt lam ≤
          (Real.sqrt C / Real.sqrt lam) *
            (4 * (1 + Real.sqrt L) * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ + 2 * (t : ℝ)⁻¹) := by
        have hsqrt_le := Real.sqrt_le_sqrt hlog_le
        have hnum : 4 * Real.sqrt C *
            (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
              Real.sqrt ((t - 1 : ℕ) : ℝ) + 2 * Real.sqrt C / (t : ℝ) ≤ Real.sqrt C *
              (4 * (1 + Real.sqrt L) * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ + 2 * (t : ℝ)⁻¹) := by
          have hmul : 4 * Real.sqrt C *
              (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) *
                (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ ≤
              4 * Real.sqrt C * (1 + Real.sqrt L) * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt_le)
              (by positivity)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
          linarith [div_eq_mul_inv (4 * Real.sqrt C *
              (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))))
              (Real.sqrt ((t - 1 : ℕ) : ℝ)), div_eq_mul_inv (2 * Real.sqrt C) (t : ℝ)]
        calc (4 * Real.sqrt C *
              (1 + Real.sqrt (Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)))) /
                Real.sqrt ((t - 1 : ℕ) : ℝ) +
              2 * Real.sqrt C / (t : ℝ)) / Real.sqrt lam
            ≤ Real.sqrt C *
                (4 * (1 + Real.sqrt L) * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ + 2 * (t : ℝ)⁻¹) /
                Real.sqrt lam := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
          _ = (Real.sqrt C / Real.sqrt lam) *
                (4 * (1 + Real.sqrt L) * (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹ + 2 * (t : ℝ)⁻¹) := by
              ring
      exact hdiff.trans h1
    have hsum_tail : ∑ t ∈ Finset.Icc 3 T, ‖pt t - qt t‖ ≤ (Real.sqrt C / Real.sqrt lam) *
        (4 * (1 + Real.sqrt L) * (2 * Real.sqrt (T : ℝ) - 2) + 2 * Real.log (T : ℝ)) := by
      calc ∑ t ∈ Finset.Icc 3 T, ‖pt t - qt t‖
          ≤ (Real.sqrt C / Real.sqrt lam) *
              (4 * (1 + Real.sqrt L) *
                (∑ t ∈ Finset.Icc 3 T, (Real.sqrt ((t - 1 : ℕ) : ℝ))⁻¹) +
                2 * ∑ t ∈ Finset.Icc 3 T, (t : ℝ)⁻¹) := by
            refine (Finset.sum_le_sum htail).trans_eq ?_
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (Real.sqrt C / Real.sqrt lam) *
              (4 * (1 + Real.sqrt L) * (2 * Real.sqrt (T : ℝ) - 2) + 2 * Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (sum_Icc_sub_two_inv_sqrt_le_two_sub hT3) (by positivity))
              (mul_le_mul_of_nonneg_left (sum_Icc_three_inv_le_log hT) (by norm_num)))
              (by positivity)
    have h_alg : 2 + (4 * (1 + Real.sqrt L) * (2 * Real.sqrt (T : ℝ) - 2) + 2 * Real.log (T : ℝ)) ≤
        16 * (Real.sqrt (T : ℝ) * Real.sqrt L) := by
      have hlog_bd : 2 * Real.log (T : ℝ) ≤
          8 * Real.sqrt (T : ℝ) * (Real.sqrt L - 1) + 8 * Real.sqrt L + 6 := by
        by_cases h4 : Real.log (T : ℝ) ≤ 4
        · have hsL_gt1 : 1 < Real.sqrt L := by rw [Real.lt_sqrt (by norm_num)]; linarith
          have h1 : 0 ≤ 8 * Real.sqrt (T : ℝ) * (Real.sqrt L - 1) :=
            mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (sub_nonneg.mpr hsL_gt1.le)
          linarith
        · have hlog4 : 4 < Real.log (T : ℝ) := lt_of_not_ge h4
          have hL_ge_log : Real.log (T : ℝ) < L := by
            have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
            have hsplit : L = Real.log (Real.pi / Real.sqrt (6 * δ)) + Real.log (T : ℝ) := by
              dsimp only [L]
              rw [show Real.pi * (T : ℝ) / Real.sqrt (6 * δ) =
                  (Real.pi / Real.sqrt (6 * δ)) * (T : ℝ) by ring,
                Real.log_mul (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'
                  hT_pos.ne']
            linarith [one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1]
          have hsL_gt2 : 2 < Real.sqrt L := by rw [Real.lt_sqrt (by norm_num)]; linarith
          have hsqrtT_ge : Real.log (T : ℝ) / 2 < Real.sqrt (T : ℝ) := by
            have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
            have hexp2 : Real.exp (Real.log (T : ℝ) / 2) ^ 2 = (T : ℝ) := by
              rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log (T : ℝ) / 2) = Real.log (T : ℝ)
                by ring, Real.exp_log hT_pos]
            have hsr : Real.sqrt (Real.exp (Real.log (T : ℝ) / 2) ^ 2) =
                Real.exp (Real.log (T : ℝ) / 2) := Real.sqrt_sq (Real.exp_pos _).le
            have hlt_exp := Real.add_one_lt_exp (by positivity : Real.log (T : ℝ) / 2 ≠ 0)
            rw [hexp2] at hsr
            linarith
          nlinarith [Real.sqrt_nonneg L]
      linarith
    rw [hsplit2, Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 T), kernelLinearPathBound_def]
    have hsplit_sqrt : Real.sqrt ((T : ℝ) * L) = Real.sqrt (T : ℝ) * Real.sqrt L :=
      Real.sqrt_mul (Nat.cast_nonneg T) L
    have htot : ‖pt 2 - qt 2‖ + ∑ t ∈ Finset.Icc 3 T, ‖pt t - qt t‖ ≤
        (Real.sqrt C / Real.sqrt lam) *
          (2 + (4 * (1 + Real.sqrt L) * (2 * Real.sqrt (T : ℝ) - 2) + 2 * Real.log (T : ℝ))) := by
      have h2_eq : 2 * Real.sqrt C / Real.sqrt lam = (Real.sqrt C / Real.sqrt lam) * 2 := by ring
      linarith
    refine htot.trans ((mul_le_mul_of_nonneg_left h_alg (by positivity)).trans_eq ?_)
    dsimp only [L] at hsplit_sqrt ⊢; rw [hsplit_sqrt]; ring

/-- **Infinite-horizon kernel path-length bounds**: holds simultaneously for all `T ≥ 1`. -/
theorem thm_path_length_bounds_kernel_infinite {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [Nonempty S] [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | ∀ T : ℕ, 1 ≤ T →
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
            kernelPathBound C hM.isHermitian.minEigenvalue T δ) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤
            kernelLinearPathBound C hM.isHermitian.minEigenvalue T δ)} := by
  have heq : {ω | ∀ T : ℕ, 1 ≤ T → (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T, WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
            kernelPathBound C hM.isHermitian.minEigenvalue T δ) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T, WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤
            kernelLinearPathBound C hM.isHermitian.minEigenvalue T δ)} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun T hT ↦ ⟨fun pt qt hmem ↦ kernel_quad_path_le_of_mem hM hdiag X hδ0 hδ1 hT ω hmem,
      fun pt qt hmem ↦ kernel_linear_path_le_of_mem hM hdiag X hδ0 hδ1 hT ω hmem⟩
  rw [heq, probReal_univ]; linarith

/-- **Repaired kernel quadratic path-length bound** (`\label{lemma:all_path_lengths}` (2)):
holds with `kernelPathBound C hM.isHermitian.minEigenvalue T δ`. -/
theorem lemma_all_path_lengths_kernel {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [Nonempty S] [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 1 T,
        WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
          kernelPathBound C hM.isHermitian.minEigenvalue T δ} :=
  (thm_path_length_bounds_kernel_infinite hM hdiag X hδ0 hδ1).trans
    (measureReal_mono fun _ hω ↦ (hω T hT).1)

/-- **Repaired joint kernel path-length bounds** (`\label{thm:path_length_bounds}` (2)):
both `kernelPathBound` and `kernelLinearPathBound` hold with `hM.isHermitian.minEigenvalue`. -/
theorem thm_path_length_bounds_kernel {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [Nonempty S] [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ μ.real {ω |
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
            kernelPathBound C hM.isHermitian.minEigenvalue T δ) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤
            kernelLinearPathBound C hM.isHermitian.minEigenvalue T δ)} :=
  (thm_path_length_bounds_kernel_infinite hM hdiag X hδ0 hδ1).trans
    (measureReal_mono fun _ hω ↦ hω T hT)

/-- **I.i.d. uniform-inclusion + kernel path-length bounds**: simultaneously certifies
`∀ t ≤ T, pStar ∈ kernelAmbiguitySetSeq M C X δ t ω` and both repaired path-length bounds with
probability at least `1 - δ`. -/
theorem thm_path_length_bounds_kernel_iid {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [Nonempty S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix S S ℝ} (hM : M.PosDef)
    {C : ℝ} (hdiag : ∀ s, M s s ≤ C) {X : ℕ → Ω → S} (hX : ∀ k, Measurable (X k))
    (h_indep : iIndepFun X μ) {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | X k ω = s} = pStar s) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ μ.real {ω |
      (∀ t ≤ T, pStar ∈ kernelAmbiguitySetSeq M C X δ t ω) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
            kernelPathBound C hM.isHermitian.minEigenvalue T δ) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤
            kernelLinearPathBound C hM.isHermitian.minEigenvalue T δ)} := by
  have hu := lemma_union_bound_finite hδ0.le T (fun ω ↦ kernelAmbiguitySetSeq_zero M C X δ ω)
    hpStar (fun t _ ↦ (measurableSet_mem_kernelAmbiguitySetSeq M C hX pStar δ t).nullMeasurableSet)
    (fun t ht ↦ kernelAmbiguitySetSeq_containment hM.posSemidef hdiag hX h_indep hpStar hlaw
      hδ0 hδ1 (Finset.mem_Icc.mp ht).1)
  refine hu.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact ⟨hω, fun pt qt hmem ↦ kernel_quad_path_le_of_mem hM hdiag X hδ0 hδ1 hT ω hmem,
    fun pt qt hmem ↦ kernel_linear_path_le_of_mem hM hdiag X hδ0 hδ1 hT ω hmem⟩

/-- **Erratum 2 disproof of `λ`-denominator kernel path-length bounds**
(`\label{lemma:kernel_shrinking_difference}`, `\label{lemma:all_path_lengths}` (2),
`\label{thm:path_length_bounds}` (2)): on `M = 10000 • 1` over `Fin 2`
(`hM.isHermitian.minEigenvalue = 10000`) with an i.i.d. uniform binary process
(`pStar = ![1/2, 1/2]`, `δ = 1/2`), uniform containment holds with probability `≥ 1 - δ`, yet all
three preprint `λ`-denominator statements (`1/λ` in the step bound of `extension.tex:269`, `1/λ^2`
in the quadratic path bound, `1/λ` in the linear path bound) fail at `t = 10` and `T = 10` on
every sample path (probability `0 < 1 - δ`). -/
theorem erratum_kernel_path_lengths_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → Fin 2) (pStar : Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
      (hM : M.PosDef) (C δ : ℝ),
      (∀ k, Measurable (X k)) ∧ iIndepFun X μ ∧ pStar ∈ probSimplex (Fin 2) ∧
      (∀ k s, μ.real {ω | X k ω = s} = pStar s) ∧ (∀ s, M s s ≤ C) ∧ 0 < δ ∧ δ < 1 ∧
      1 - δ ≤ μ.real {ω | ∀ t ≤ 10, pStar ∈ kernelAmbiguitySetSeq M C X δ t ω} ∧
      (¬ 1 - δ ≤ μ.real {ω | ∀ t ∈ Finset.Icc 2 10,
        ∀ x ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω,
          ∀ y ∈ kernelAmbiguitySetSeq M C X δ t ω,
            l2Norm (x - y) ≤
              (8 * Real.sqrt C /
                (hM.isHermitian.minEigenvalue * Real.sqrt ((t - 1 : ℕ) : ℝ))) *
                Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))}) ∧
      (¬ 1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ∈ Finset.Icc 1 10,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 1 10, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
            (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / hM.isHermitian.minEigenvalue) ^ 2 +
              (32 * C / hM.isHermitian.minEigenvalue ^ 2) *
                Real.log (Real.pi * 10 / Real.sqrt (6 * δ)) * (1 + Real.log 10)}) ∧
      (¬ 1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ∈ Finset.Icc 2 10,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 2 10, ‖pt t - qt t‖ ≤
            (16 * Real.sqrt C / hM.isHermitian.minEigenvalue) *
              Real.sqrt (10 * Real.log (Real.pi * 10 / Real.sqrt (6 * δ)))}) := by
  obtain ⟨μ, hμ, hX, hindep, hpStar, hlaw⟩ := fin2_uniform_iid_space
  let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let X : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
  let M : Matrix (Fin 2) (Fin 2) ℝ := (10000 : ℝ) • 1
  have hM : M.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10000)
  let C : ℝ := 10000
  let δ : ℝ := 1 / 2
  have hdiag : ∀ s : Fin 2, M s s ≤ C := fun s ↦ by dsimp only [M, C]; simp
  have hlam_eq : hM.isHermitian.minEigenvalue = 10000 :=
    minEigenvalue_smul_one (by norm_num : (0 : ℝ) < 10000)
  have hL10_lt : Real.log (Real.pi * 10 / Real.sqrt (6 * δ)) < 4 := by
    have hexp4 : Real.pi * 10 / Real.sqrt (6 * δ) < Real.exp 4 := by
      have hexp4_eq : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (27 / 10 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      have hs6 : (1 : ℝ) < Real.sqrt (6 * δ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num [δ]
      have hdiv : Real.pi * 10 / Real.sqrt (6 * δ) < 40 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]; nlinarith [Real.pi_lt_four]
      norm_num at hpow; linarith
    exact (Real.log_lt_log (by positivity) hexp4).trans_eq (Real.log_exp 4)
  have hL_ge_t : ∀ {t : ℕ}, 1 ≤ t → t ≤ 10 →
      (1 / 8 : ℝ) ≤ Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) ∧
      Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) < 4 := fun {t} ht ht10 ↦ by
    have hlo : (1 / 8 : ℝ) ≤ Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) := by
      have hle : Real.pi / Real.sqrt (6 * δ) ≤ Real.pi * (t : ℝ) / Real.sqrt (6 * δ) :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast ht))
          (Real.sqrt_nonneg _)
      linarith [one_div_eight_le_log_pi_div_sqrt_six_mul (by norm_num : (0 : ℝ) < δ)
        (by norm_num : δ < 1),
        Real.log_le_log (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))) hle]
    have hhi : Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) < 4 :=
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast ht10) Real.pi_pos.le)
        (Real.sqrt_nonneg _))).trans_lt hL10_lt
    exact ⟨hlo, hhi⟩
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  have hmem_e : ∀ p : Fin 2 → ℝ, p ∈ probSimplex (Fin 2) →
      ∀ ω {t : ℕ}, t ≤ 10 → p ∈ kernelAmbiguitySetSeq M C X δ t ω := by
    intro p hp ω t ht10
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [kernelAmbiguitySetSeq_zero]; exact hp
    · rw [kernelAmbiguitySetSeq_def, ite_eq_right_iff.mpr (by omega), mem_kernelAmbiguitySet_iff]
      refine ⟨hp, ?_⟩
      have hemp := empiricalDist_mem_probSimplex X ht_pos ω
      have hker_eq : kernelNorm M (p - empiricalDist X t ω) =
          100 * l2Norm (p - empiricalDist X t ω) := by
        rw [kernelNorm_def, l2Norm_def]
        have hsum : kernelNormSq M (p - empiricalDist X t ω) =
            100 ^ 2 * ∑ s : Fin 2, ((p - empiricalDist X t ω) s) ^ 2 := by
          simp only [kernelNormSq_def, dotProduct, mulVec, M, Matrix.smul_apply, Matrix.one_apply,
            Fin.sum_univ_two, Pi.sub_apply, smul_eq_mul]; norm_num; ring
        rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hker_bd : kernelNorm M (p - empiricalDist X t ω) ≤ 100 * Real.sqrt 2 := by
        rw [hker_eq]; nlinarith [l2Norm_sub_le_sqrt_two hp hemp]
      rw [kernelRadius_deltaSeq_eq C (by norm_num : (0 : ℝ) < δ) ht_pos]
      have hC_sqrt : Real.sqrt C = 100 := by
        rw [show C = 100 ^ 2 by norm_num [C], Real.sqrt_sq (by norm_num)]
      rw [hC_sqrt]
      have ht_pos_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
      have h6d : (6 : ℝ) * δ = 3 := by norm_num [δ]
      by_cases ht4 : t ≤ 4
      · have ht_sqrt_le2 : Real.sqrt (t : ℝ) ≤ 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact_mod_cast ht4⟩
        have hlog_gt : (1 / 2 : ℝ) < Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) := by
          have hpow : Real.exp 1 < (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) ^ 2 := by
            rw [h6d, div_pow, Real.sq_sqrt (by norm_num)]
            have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
            have ht_pi : 3 < Real.pi * (t : ℝ) := by nlinarith [Real.pi_gt_three]
            have hpi : 9 < (Real.pi * (t : ℝ)) ^ 2 := by nlinarith
            linarith [Real.exp_one_lt_d9]
          have hlg := Real.log_lt_log (Real.exp_pos 1) hpow
          rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlg; linarith
        have hsL : 7 / 10 < Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ))) := by
          rw [Real.lt_sqrt (by norm_num)]; linarith
        have hdiv : (100 / 2 : ℝ) ≤ 100 / Real.sqrt (t : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ht_pos_r) ht_sqrt_le2
        have hrhs : (170 : ℝ) ≤ 2 * (100 / Real.sqrt (t : ℝ)) *
            (1 + Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))) := by
          have h1 : (170 : ℝ) ≤ 2 * (100 / Real.sqrt (t : ℝ)) * (17 / 10) := by linarith
          have h2 : 2 * (100 / Real.sqrt (t : ℝ)) * (17 / 10) ≤ 2 * (100 / Real.sqrt (t : ℝ)) *
              (1 + Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hsqrt2_lt : Real.sqrt 2 < 17 / 10 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      · have ht5 : 5 ≤ t := by omega
        have ht_sqrt_le : Real.sqrt (t : ℝ) ≤ Real.sqrt 10 :=
          Real.sqrt_le_sqrt (by exact_mod_cast ht10)
        have hlog_gt2 : (2 : ℝ) < Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) := by
          have hpow : Real.exp 4 < (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) ^ 2 := by
            rw [h6d, div_pow, Real.sq_sqrt (by norm_num)]
            have hexp4_eq : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
            have hpow4 : Real.exp 1 ^ 4 < (28 / 10 : ℝ) ^ 4 := by
              gcongr; linarith [Real.exp_one_lt_d9]
            have ht5r : (5 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht5
            have ht_pi : 15 < Real.pi * (t : ℝ) := by nlinarith [Real.pi_gt_three]
            have hpi : 225 ≤ (Real.pi * (t : ℝ)) ^ 2 := by nlinarith
            norm_num at hpow4; linarith
          have hlg := Real.log_lt_log (Real.exp_pos 4) hpow
          rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlg; linarith
        have hsL : 7 / 5 < Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ))) := by
          rw [Real.lt_sqrt (by norm_num)]; linarith
        have hdiv : 480 / Real.sqrt 10 ≤ 2 * (100 / Real.sqrt (t : ℝ)) *
            (1 + Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))) := by
          have h1 :
              2 * (100 / Real.sqrt 10) * (12 / 5) ≤ 2 * (100 / Real.sqrt (t : ℝ)) * (12 / 5) := by
            gcongr
          have h2 : 2 * (100 / Real.sqrt (t : ℝ)) * (12 / 5) ≤ 2 * (100 / Real.sqrt (t : ℝ)) *
              (1 + Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          rw [show 2 * (100 / Real.sqrt 10) * (12 / 5) = 480 / Real.sqrt 10 by ring] at h1
          linarith
        have h10_lt : Real.sqrt 2 * Real.sqrt 10 < 24 / 5 := by
          rw [← Real.sqrt_mul (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
        have hnum_le : 100 * Real.sqrt 2 < 480 / Real.sqrt 10 := by
          rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10))]; linarith
        linarith
  have he0_mem : ∀ ω {t : ℕ}, t ≤ 10 → e0 ∈ kernelAmbiguitySetSeq M C X δ t ω :=
    hmem_e e0 ⟨fun s ↦ by fin_cases s <;> norm_num [e0], by norm_num [Fin.sum_univ_two, e0]⟩
  have he1_mem : ∀ ω {t : ℕ}, t ≤ 10 → e1 ∈ kernelAmbiguitySetSeq M C X δ t ω :=
    hmem_e e1 ⟨fun s ↦ by fin_cases s <;> norm_num [e1], by norm_num [Fin.sum_univ_two, e1]⟩
  have hl2_e0_e1 : l2Norm (e0 - e1) = Real.sqrt 2 := by
    rw [l2Norm_def, Fin.sum_univ_two]; norm_num [e0, e1]
  have hC_sqrt : Real.sqrt C = 100 := by
    rw [show C = 100 ^ 2 by norm_num [C], Real.sqrt_sq (by norm_num)]
  have hlog10_lt : Real.log 10 < 3 := by
    have he3 : (10 : ℝ) < Real.exp 3 := by
      have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (27 / 10 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      norm_num at hpow; linarith
    exact (Real.log_lt_log (by norm_num) he3).trans_eq (Real.log_exp 3)
  have hfail1 : ∀ ω : ℕ → Fin 2, ¬ (∀ t ∈ Finset.Icc 2 10,
      ∀ x ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω,
        ∀ y ∈ kernelAmbiguitySetSeq M C X δ t ω,
          l2Norm (x - y) ≤
            (8 * Real.sqrt C /
              (hM.isHermitian.minEigenvalue * Real.sqrt ((t - 1 : ℕ) : ℝ))) *
              Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))) := fun ω hω ↦ by
    have h10 := hω 10 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
      e0 (he0_mem ω (by norm_num)) e1 (he1_mem ω (by norm_num))
    rw [hl2_e0_e1, hlam_eq, hC_sqrt] at h10
    have hs9 : Real.sqrt ((10 - 1 : ℕ) : ℝ) = 3 := by
      rw [show ((10 - 1 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsL10 : Real.sqrt (Real.log (Real.pi * ((10 : ℕ) : ℝ) / Real.sqrt (6 * δ))) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hL10_lt
    have hs2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [hs9] at h10; norm_num at h10 hsL10; nlinarith
  have hfail2 : ∀ ω : ℕ → Fin 2, ¬ (∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Finset.Icc 1 10,
        WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
        ∑ t ∈ Finset.Icc 1 10, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
          (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / hM.isHermitian.minEigenvalue) ^ 2 +
            (32 * C / hM.isHermitian.minEigenvalue ^ 2) *
              Real.log (Real.pi * 10 / Real.sqrt (6 * δ)) * (1 + Real.log 10)) := fun ω hω ↦ by
    have hsum := hω (fun _ ↦ WithLp.toLp 2 e0) (fun _ ↦ WithLp.toLp 2 e1) fun t ht ↦
      ⟨he0_mem ω (by have := (Finset.mem_Icc.mp ht).2; omega),
        he1_mem ω (by have := (Finset.mem_Icc.mp ht).2; omega)⟩
    have hnorm : ‖WithLp.toLp 2 e0 - WithLp.toLp 2 e1‖ ^ 2 = 2 := by
      rw [norm_eq_l2Norm, WithLp.ofLp_sub, hl2_e0_e1, Real.sq_sqrt (by norm_num)]
    simp only [hnorm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    rw [hlam_eq, hC_sqrt] at hsum
    norm_num [C] at hsum
    have hL10_hi : Real.log (Real.pi * 10 / Real.sqrt 3) < 4 := by
      simpa [show 6 * δ = 3 by norm_num [δ]] using hL10_lt
    have hL10_nn : 0 ≤ Real.log (Real.pi * 10 / Real.sqrt 3) := by
      have := (hL_ge_t (t := 10) (by norm_num) (by norm_num)).1
      have heq : 6 * δ = 3 := by norm_num [δ]
      rw [heq] at this; linarith
    have hlog10_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    nlinarith
  have hfail3 : ∀ ω : ℕ → Fin 2, ¬ (∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Finset.Icc 2 10,
        WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
        ∑ t ∈ Finset.Icc 2 10, ‖pt t - qt t‖ ≤
          (16 * Real.sqrt C / hM.isHermitian.minEigenvalue) *
            Real.sqrt (10 * Real.log (Real.pi * 10 / Real.sqrt (6 * δ)))) := fun ω hω ↦ by
    have hsum := hω (fun _ ↦ WithLp.toLp 2 e0) (fun _ ↦ WithLp.toLp 2 e1) fun t ht ↦
      ⟨he0_mem ω (by have := (Finset.mem_Icc.mp ht).2; omega),
        he1_mem ω (by have := (Finset.mem_Icc.mp ht).2; omega)⟩
    have hnorm : ‖WithLp.toLp 2 e0 - WithLp.toLp 2 e1‖ = Real.sqrt 2 := by
      rw [norm_eq_l2Norm, WithLp.ofLp_sub, hl2_e0_e1]
    simp only [hnorm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    rw [hlam_eq, hC_sqrt] at hsum
    have hs10L : Real.sqrt (10 * Real.log (Real.pi * 10 / Real.sqrt 3)) < 7 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have hL10_hi : Real.log (Real.pi * 10 / Real.sqrt 3) < 4 := by
        simpa [show 6 * δ = 3 by norm_num [δ]] using hL10_lt
      linarith
    have hs2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [show 6 * δ = 3 by norm_num [δ]] at hsum
    norm_num at hsum hs10L; nlinarith
  refine ⟨ℕ → Fin 2, inferInstance, μ, hμ, X, pStar, M, hM, C, δ, hX, hindep, hpStar, hlaw,
    hdiag, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact lemma_union_bound_finite (by norm_num : (0 : ℝ) ≤ δ) 10
      (fun ω ↦ kernelAmbiguitySetSeq_zero M C X δ ω) hpStar
      (fun t _ ↦ (measurableSet_mem_kernelAmbiguitySetSeq M C hX pStar δ t).nullMeasurableSet)
      fun t ht ↦ kernelAmbiguitySetSeq_containment hM.posSemidef hdiag hX hindep hpStar hlaw
        (by norm_num) (by norm_num) (Finset.mem_Icc.mp ht).1
  · have hemp : {ω | ∀ t ∈ Finset.Icc 2 10,
        ∀ x ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω,
          ∀ y ∈ kernelAmbiguitySetSeq M C X δ t ω,
            l2Norm (x - y) ≤
              (8 * Real.sqrt C /
                (hM.isHermitian.minEigenvalue * Real.sqrt ((t - 1 : ℕ) : ℝ))) *
                Real.sqrt (Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hfail1 ω
    rw [hemp]; norm_num [δ]
  · have hemp : {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ∈ Finset.Icc 1 10,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 1 10, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
            (1 / 2 : ℝ) * (2 + 4 * Real.sqrt C / hM.isHermitian.minEigenvalue) ^ 2 +
              (32 * C / hM.isHermitian.minEigenvalue ^ 2) *
                Real.log (Real.pi * 10 / Real.sqrt (6 * δ)) * (1 + Real.log 10)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hfail2 ω
    rw [hemp]; norm_num [δ]
  · have hemp : {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ t ∈ Finset.Icc 2 10,
          WithLp.ofLp (pt t) ∈ kernelAmbiguitySetSeq M C X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ kernelAmbiguitySetSeq M C X δ t ω) →
          ∑ t ∈ Finset.Icc 2 10, ‖pt t - qt t‖ ≤
            (16 * Real.sqrt C / hM.isHermitian.minEigenvalue) *
              Real.sqrt (10 * Real.log (Real.pi * 10 / Real.sqrt (6 * δ)))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hfail3 ω
    rw [hemp]; norm_num [δ]

end KernelPathLengths

end Papers.arxiv_2304_05377

end
