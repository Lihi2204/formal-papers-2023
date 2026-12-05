/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung-Hsu Chou, Holger Rauhut, Rachel Ward,
   "Robust Implicit Regularization via Weight Normalization", arXiv:2305.05448 (v4),
   https://arxiv.org/abs/2305.05448, DOI: https://doi.org/10.1093/imaiai/iaae022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05448.DynamicRateConvergence

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted $\ell_1$ Optimality Bounds for Unnormalized and Dynamic-Rate Flows

This module derives the weighted $\ell_1$-optimality error bounds from Bregman optimality, proves
scaling and monotonicity properties of `l1ErrorBound`, and establishes
`\ref{theorem:L1_equivalence_positive}` (Theorem 2.1 of Chou–Maly–Rauhut, 2023) and the full
statement of `\ref{theorem:optimality_dynamic_rate}` under the sound threshold condition
$c_L \beta_1 < Q$ (`arXiv:2305.05448v4`):

- Scaling invariance and monotonicity of `initWeight`, `betaOne`, `betaMin`, `minWeightedL1Norm`,
  and `l1ErrorBound` under positive radial rescaling $\mathbf{q}_0 \mapsto c^L \mathbf{q}_0$.
- Weighted $\ell_1$-optimality bound for any limit $\tilde{\mathbf{x}}_\infty \in S_+$
  minimizing the specific Bregman divergence $D_F(\cdot, \mathbf{q}_0)$ on $S_+$.
- Full convergence and weighted $\ell_1$-optimality theorems for unnormalized gradient flow
  (`\ref{theorem:L1_equivalence_positive}`) and dynamic-rate weight-normalized gradient flow
  (`\ref{theorem:optimality_dynamic_rate}`).

## Main declarations

- `Papers.arxiv_2305_05448.l1ErrorBound_scale_mono`
- `Papers.arxiv_2305_05448.initWeight_smul_pow`, `minWeightedL1Norm_smul`,
  `betaOne_smul_pow`, `betaMin_smul_pow`, `l1ErrorBound_smul_pow`
- `Papers.arxiv_2305_05448.bregman_l1_bound_of_min`
- `Papers.arxiv_2305_05448.l1_equivalence_positive`
- `Papers.arxiv_2305_05448.optimality_dynamic_rate`

## Source correspondence

- `\label{theorem:L1_equivalence_positive}` (`main.tex:397-424`):
  `l1_equivalence_positive`.
- `\label{theorem:optimality_dynamic_rate}` (`main.tex:521-527`):
  `optimality_dynamic_rate`.

## Formalization notes

In `\label{theorem:L1_equivalence_positive}` (`main.tex:405`), the threshold condition
is written $Q > c_L \beta_1^{2/L}$; since $\beta_1 = \|\tilde{\mathbf{x}}(0)\|_{\mathbf{w},1}$
already carries the $2/L$ homogeneity, the sharp hypothesis is $c_L \beta_1 < Q$. Furthermore,
`v4` writes $1 - L/2$ instead of $1 - 2/L$ in `\eqref{eq:eps}` (`main.tex:421`), and
`\label{theorem:optimality_dynamic_rate}` (Part 2, `main.tex:525`) inherits the threshold
condition $c_L \beta_1 < Q$, which is omitted in the paper text. See
`Papers/arxiv_2305_05448/Refutations.lean` and `Papers/arxiv_2305_05448/README.md`.
-/

public section

noncomputable section

open Filter Set Topology Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

/-! ### Scaling Identities and Monotonicity for Weighted $\ell_1$ Quantities -/

section ScalingAndMonotonicity

theorem weightedL1Norm_smul_left {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (w z : EuclideanSpace ℝ (Fin N)) :
    weightedL1Norm (c • w) z = c * weightedL1Norm w z := by
  simp only [weightedL1Norm_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, abs_mul, abs_of_nonneg hc]

theorem initWeight_smul_pow {N : ℕ} {L : ℕ} (hL : 2 ≤ L) {c : ℝ} (hc : 0 < c)
    {q₀ : EuclideanSpace ℝ (Fin N)} (hq₀ : isPosVec q₀) :
    initWeight (c ^ L • q₀) L = c ^ ((2 : ℝ) - (L : ℝ)) • initWeight q₀ L := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq₀' := isPosVec_iff.mp hq₀
  ext i
  simp only [initWeight_def, hadamardPowReal_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Real.mul_rpow (pow_nonneg (le_of_lt hc) L) (le_of_lt (hq₀' i)),
    ← Real.rpow_natCast c L, ← Real.rpow_mul (le_of_lt hc),
    show (L : ℝ) * ((2 : ℝ) / (L : ℝ) - 1) = (2 : ℝ) - (L : ℝ) by field_simp [hL_ne]]

theorem minWeightedL1Norm_smul {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {c : ℝ} (hc : 0 < c)
    {w : EuclideanSpace ℝ (Fin N)} (hw : isPosVec w)
    (hS : (nonnegSolSet A b).Nonempty) :
    minWeightedL1Norm A b (c • w) = c * minWeightedL1Norm A b w := by
  have hcw : isPosVec (c • w) := isPosVec_iff.mpr fun i ↦ by
    simp [mul_pos hc (isPosVec_iff.mp hw i)]
  obtain ⟨z₁, hz₁_mem, hz₁_eq, hz₁_min⟩ := exists_isMinOn_weightedL1Norm hS hw
  obtain ⟨z₂, hz₂_mem, hz₂_eq, hz₂_min⟩ := exists_isMinOn_weightedL1Norm hS hcw
  have hle1 : c * minWeightedL1Norm A b w ≤ minWeightedL1Norm A b (c • w) := by
    calc c * minWeightedL1Norm A b w
        ≤ c * weightedL1Norm w z₂ := mul_le_mul_of_nonneg_left (hz₁_min z₂ hz₂_mem) (le_of_lt hc)
      _ = weightedL1Norm (c • w) z₂ := (weightedL1Norm_smul_left (le_of_lt hc) w z₂).symm
      _ = minWeightedL1Norm A b (c • w) := hz₂_eq
  have hle2 : minWeightedL1Norm A b (c • w) ≤ c * minWeightedL1Norm A b w := by
    calc minWeightedL1Norm A b (c • w)
        ≤ weightedL1Norm (c • w) z₁ := hz₂_min z₁ hz₁_mem
      _ = c * weightedL1Norm w z₁ := weightedL1Norm_smul_left (le_of_lt hc) w z₁
      _ = c * minWeightedL1Norm A b w := by rw [hz₁_eq]
  exact le_antisymm hle2 hle1

theorem betaOne_smul_pow {N : ℕ} {L : ℕ} (hL : 2 ≤ L) {c : ℝ} (hc : 0 < c)
    {q₀ : EuclideanSpace ℝ (Fin N)} (hq₀ : isPosVec q₀) :
    betaOne (c ^ L • q₀) L = c ^ 2 * betaOne q₀ L := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq₀' := isPosVec_iff.mp hq₀
  simp only [betaOne_def, initWeight_smul_pow hL hc hq₀]
  have hq_nn : isNonnegVec (c ^ L • q₀) := isPosVec_iff.mpr (fun i ↦ by
    simp [mul_pos (pow_pos hc L) (hq₀' i)]) |>.isNonnegVec
  have hq₀_nn : isNonnegVec q₀ := hq₀.isNonnegVec
  have hw_nn : isNonnegVec (initWeight q₀ L) := isPosVec_iff.mpr (fun i ↦ by
    simp [initWeight_def, Real.rpow_pos_of_pos (hq₀' i)]) |>.isNonnegVec
  have hcw_nn : isNonnegVec (c ^ ((2 : ℝ) - (L : ℝ)) • initWeight q₀ L) :=
    (isPosVec_iff.mpr fun i ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, initWeight_def, hadamardPowReal_apply]
      exact mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos (hq₀' i) _)).isNonnegVec
  rw [weightedL1Norm_eq_sum_of_nonneg hcw_nn hq_nn,
    weightedL1Norm_eq_sum_of_nonneg hw_nn hq₀_nn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hpow : c ^ ((2 : ℝ) - (L : ℝ)) * c ^ L = c ^ 2 := by
    rw [← Real.rpow_natCast c L, ← Real.rpow_add hc,
      show (2 : ℝ) - (L : ℝ) + (L : ℝ) = (2 : ℝ) by ring, Real.rpow_two]
  calc (c ^ ((2 : ℝ) - (L : ℝ)) * initWeight q₀ L i) * (c ^ L * q₀ i)
      = (c ^ ((2 : ℝ) - (L : ℝ)) * c ^ L) * (initWeight q₀ L i * q₀ i) := by ring
    _ = c ^ 2 * (initWeight q₀ L i * q₀ i) := by rw [hpow]

theorem betaMin_smul_pow {N : ℕ} [NeZero N] {L : ℕ} (hL : 2 ≤ L) {c : ℝ} (hc : 0 < c)
    {q₀ : EuclideanSpace ℝ (Fin N)} (hq₀ : isPosVec q₀) :
    betaMin (c ^ L • q₀) L = c ^ 2 * betaMin q₀ L := by
  simp only [betaMin_def, initWeight_smul_pow hL hc hq₀]
  have hterm : ∀ i : Fin N,
      (c ^ ((2 : ℝ) - (L : ℝ)) • initWeight q₀ L) i * (c ^ L • q₀) i =
        c ^ 2 * (initWeight q₀ L i * q₀ i) := fun i ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hpow : c ^ ((2 : ℝ) - (L : ℝ)) * c ^ L = c ^ 2 := by
      rw [← Real.rpow_natCast c L, ← Real.rpow_add hc,
        show (2 : ℝ) - (L : ℝ) + (L : ℝ) = (2 : ℝ) by ring, Real.rpow_two]
    calc (c ^ ((2 : ℝ) - (L : ℝ)) * initWeight q₀ L i) * (c ^ L * q₀ i)
        = (c ^ ((2 : ℝ) - (L : ℝ)) * c ^ L) * (initWeight q₀ L i * q₀ i) := by ring
      _ = c ^ 2 * (initWeight q₀ L i * q₀ i) := by rw [hpow]
  have hcongr :
      (Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin N ↦ (c ^ ((2 : ℝ) - (L : ℝ)) • initWeight q₀ L) i * (c ^ L • q₀) i) =
      Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin N ↦ c ^ 2 * (initWeight q₀ L i * q₀ i) :=
    Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ hterm i
  rw [hcongr]
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin N ↦ initWeight q₀ L i * q₀ i)
  have hle1 : Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin N ↦ c ^ 2 * (initWeight q₀ L i * q₀ i)) ≤ c ^ 2 * (initWeight q₀ L i₀ * q₀ i₀) :=
    Finset.inf'_le (fun i : Fin N ↦ c ^ 2 * (initWeight q₀ L i * q₀ i)) (Finset.mem_univ i₀)
  have hle2 : c ^ 2 * (initWeight q₀ L i₀ * q₀ i₀) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin N ↦ c ^ 2 * (initWeight q₀ L i * q₀ i)) := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    rw [← hi₀_min]
    exact Finset.inf'_le (fun i : Fin N ↦ initWeight q₀ L i * q₀ i) (Finset.mem_univ j)
  rw [← hi₀_min] at hle1 hle2
  exact le_antisymm hle1 hle2

theorem l1ErrorBound_smul_pow {L : ℕ} (hL : 2 ≤ L) {c Q β₁ βmin : ℝ}
    (hc : 0 < c) (hQ : 0 ≤ Q) (hβ₁ : 0 ≤ β₁) (hβmin : 0 ≤ βmin) :
    l1ErrorBound L (c ^ ((2 : ℝ) - (L : ℝ)) * Q) (c ^ 2 * β₁) (c ^ 2 * βmin) =
      l1ErrorBound L Q (c ^ L * β₁) (c ^ L * βmin) := by
  by_cases hL2 : L = 2
  · subst hL2
    simp only [l1ErrorBound_def, ↓reduceIte, Nat.cast_ofNat, sub_self, Real.rpow_zero, one_mul]
  · have hL3 : 3 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    set γ : ℝ := 1 - (2 : ℝ) / (L : ℝ)
    set k : ℝ := c ^ (((2 : ℝ) - (L : ℝ)) * γ)
    have hk_ne : k ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
    have hc2 : c ^ (2 * γ) = k * (c ^ L) ^ γ := by
      rw [← Real.rpow_natCast c L, ← Real.rpow_mul (le_of_lt hc), ← Real.rpow_add hc]
      congr 1; simp [γ]; field_simp [ne_of_gt hL_pos]; ring
    have h1 : (c ^ 2 * β₁) ^ γ = k * (c ^ L * β₁) ^ γ := by
      rw [Real.mul_rpow (sq_nonneg c) hβ₁, Real.mul_rpow (pow_nonneg (le_of_lt hc) L) hβ₁,
        ← Real.rpow_natCast c 2, ← Real.rpow_mul (le_of_lt hc), Nat.cast_ofNat, hc2, mul_assoc]
    have h2 : (c ^ 2 * βmin) ^ γ = k * (c ^ L * βmin) ^ γ := by
      rw [Real.mul_rpow (sq_nonneg c) hβmin, Real.mul_rpow (pow_nonneg (le_of_lt hc) L) hβmin,
        ← Real.rpow_natCast c 2, ← Real.rpow_mul (le_of_lt hc), Nat.cast_ofNat, hc2, mul_assoc]
    have h3 : (c ^ ((2 : ℝ) - (L : ℝ)) * Q) ^ γ = k * Q ^ γ := by
      rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hc) _) hQ, ← Real.rpow_mul (le_of_lt hc)]
    simp only [l1ErrorBound_def, hL2, ↓reduceIte]
    change (L : ℝ) * ((c ^ 2 * β₁) ^ γ - (c ^ 2 * βmin) ^ γ) /
        (2 * (c ^ ((2 : ℝ) - (L : ℝ)) * Q) ^ γ - (L : ℝ) * (c ^ 2 * β₁) ^ γ) =
      (L : ℝ) * ((c ^ L * β₁) ^ γ - (c ^ L * βmin) ^ γ) /
        (2 * Q ^ γ - (L : ℝ) * (c ^ L * β₁) ^ γ)
    rw [h1, h2, h3]
    have hnum : (L : ℝ) * (k * (c ^ L * β₁) ^ γ - k * (c ^ L * βmin) ^ γ) =
        k * ((L : ℝ) * ((c ^ L * β₁) ^ γ - (c ^ L * βmin) ^ γ)) := by ring
    have hden : 2 * (k * Q ^ γ) - (L : ℝ) * (k * (c ^ L * β₁) ^ γ) =
        k * (2 * Q ^ γ - (L : ℝ) * (c ^ L * β₁) ^ γ) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hk_ne]

private lemma l1ErrorBound_scale_mono_one {L : ℕ} (hL : 2 ≤ L) {Q β₁ βmin s : ℝ}
    (hβmin_pos : 0 < βmin) (hβmin_le : βmin ≤ β₁)
    (hs_pos : 0 < s) (hs_le : s ≤ 1) (hthresh : thresholdConst L * β₁ < Q) :
    l1ErrorBound L Q (s * β₁) (s * βmin) ≤ l1ErrorBound L Q β₁ βmin := by
  have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le hβmin_pos hβmin_le
  by_cases hL2 : L = 2
  · subst hL2
    have hβ₁_lt_Q : β₁ < Q := by simpa [thresholdConst_def] using hthresh
    have hQ_pos : 0 < Q := lt_trans hβ₁_pos hβ₁_lt_Q
    have hnum_nonneg : 0 ≤ Real.log (β₁ / βmin) :=
      Real.log_nonneg ((one_le_div hβmin_pos).mpr hβmin_le)
    have hden_pos : 0 < Real.log (Q / β₁) :=
      Real.log_pos ((one_lt_div hβ₁_pos).mpr hβ₁_lt_Q)
    have hden_le : Real.log (Q / β₁) ≤ Real.log (Q / (s * β₁)) :=
      Real.log_le_log (div_pos hQ_pos hβ₁_pos)
        (div_le_div_of_nonneg_left (le_of_lt hQ_pos) (mul_pos hs_pos hβ₁_pos)
          (mul_le_of_le_one_left (le_of_lt hβ₁_pos) hs_le))
    simp only [l1ErrorBound_def, ↓reduceIte]
    rw [mul_div_mul_left _ _ (ne_of_gt hs_pos)]
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  · have hL3 : 3 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : (3 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL3
    have hLsub2_pos : (0 : ℝ) < (L : ℝ) - 2 := by linarith
    set γ : ℝ := 1 - (2 : ℝ) / (L : ℝ)
    have hγ_pos : 0 < γ := by rw [sub_pos, div_lt_one hL_pos]; linarith
    have hγ_eq : γ = ((L : ℝ) - 2) / (L : ℝ) := by simp [γ]; field_simp [ne_of_gt hL_pos]
    have hthresh3 : ((L : ℝ) / 2) ^ ((L : ℝ) / ((L : ℝ) - 2)) * β₁ < Q := by
      simpa [thresholdConst_def, hL2] using hthresh
    have hpow := Real.rpow_lt_rpow (by positivity) hthresh3 hγ_pos
    rw [Real.mul_rpow (by positivity) (le_of_lt hβ₁_pos), ← Real.rpow_mul (by positivity),
      show ((L : ℝ) / ((L : ℝ) - 2)) * γ = 1 by
        rw [hγ_eq, div_mul_div_cancel₀ (ne_of_gt hLsub2_pos), div_self (ne_of_gt hL_pos)],
      Real.rpow_one] at hpow
    have hden_pos : 0 < 2 * Q ^ γ - (L : ℝ) * β₁ ^ γ := by linarith
    have hsγ_pos : 0 < s ^ γ := Real.rpow_pos_of_pos hs_pos γ
    have hsγ_le : s ^ γ ≤ 1 := Real.rpow_le_one (le_of_lt hs_pos) hs_le (le_of_lt hγ_pos)
    have hnum_nn : 0 ≤ (L : ℝ) * (β₁ ^ γ - βmin ^ γ) :=
      mul_nonneg (le_of_lt hL_pos)
        (sub_nonneg.mpr (Real.rpow_le_rpow (le_of_lt hβmin_pos) hβmin_le (le_of_lt hγ_pos)))
    simp only [l1ErrorBound_def, hL2, ↓reduceIte]
    change (L : ℝ) * ((s * β₁) ^ γ - (s * βmin) ^ γ) / (2 * Q ^ γ - (L : ℝ) * (s * β₁) ^ γ) ≤
      (L : ℝ) * (β₁ ^ γ - βmin ^ γ) / (2 * Q ^ γ - (L : ℝ) * β₁ ^ γ)
    rw [Real.mul_rpow (le_of_lt hs_pos) (le_of_lt hβ₁_pos),
      Real.mul_rpow (le_of_lt hs_pos) (le_of_lt hβmin_pos)]
    have hnum_le : (L : ℝ) * (s ^ γ * β₁ ^ γ - s ^ γ * βmin ^ γ) ≤
        (L : ℝ) * (β₁ ^ γ - βmin ^ γ) := by
      calc (L : ℝ) * (s ^ γ * β₁ ^ γ - s ^ γ * βmin ^ γ)
          = s ^ γ * ((L : ℝ) * (β₁ ^ γ - βmin ^ γ)) := by ring
        _ ≤ 1 * ((L : ℝ) * (β₁ ^ γ - βmin ^ γ)) := mul_le_mul_of_nonneg_right hsγ_le hnum_nn
        _ = (L : ℝ) * (β₁ ^ γ - βmin ^ γ) := one_mul _
    have hden_le : 2 * Q ^ γ - (L : ℝ) * β₁ ^ γ ≤ 2 * Q ^ γ - (L : ℝ) * (s ^ γ * β₁ ^ γ) := by
      have h1 : s ^ γ * ((L : ℝ) * β₁ ^ γ) ≤ 1 * ((L : ℝ) * β₁ ^ γ) :=
        mul_le_mul_of_nonneg_right hsγ_le
          (mul_nonneg (le_of_lt hL_pos) (Real.rpow_nonneg (le_of_lt hβ₁_pos) γ))
      linarith
    exact div_le_div₀ hnum_nn hnum_le hden_pos hden_le

/-- Monotonicity of `l1ErrorBound` with respect to positive rescaling $s_1 \le s_2$ of
$(\beta_1, \beta_{\min})$ below the threshold $c_L (s_2 \beta_1) < Q$. -/
theorem l1ErrorBound_scale_mono {L : ℕ} (hL : 2 ≤ L) {Q β₁ βmin s₁ s₂ : ℝ}
    (hβmin_pos : 0 < βmin) (hβmin_le : βmin ≤ β₁)
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hthresh : thresholdConst L * (s₂ * β₁) < Q) :
    l1ErrorBound L Q (s₁ * β₁) (s₁ * βmin) ≤ l1ErrorBound L Q (s₂ * β₁) (s₂ * βmin) := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
  have h1 := l1ErrorBound_scale_mono_one hL (mul_pos hs₂ hβmin_pos)
    (mul_le_mul_of_nonneg_left hβmin_le (le_of_lt hs₂)) (div_pos hs₁ hs₂)
    ((div_le_one hs₂).mpr hs₁₂) hthresh
  rwa [show (s₁ / s₂) * (s₂ * β₁) = s₁ * β₁ by field_simp [ne_of_gt hs₂],
    show (s₁ / s₂) * (s₂ * βmin) = s₁ * βmin by field_simp [ne_of_gt hs₂]] at h1

end ScalingAndMonotonicity

/-! ### Weighted $\ell_1$ Optimality from Bregman Optimality -/

section OptimalityFromBregman

/-- Weighted $\ell_1$-optimality bound for any $\tilde{\mathbf{x}}_\infty \in S_+$ that
minimizes $D_F(\cdot, \mathbf{q}_0)$ on $S_+$, under $c_L \beta_1 < Q$. -/
theorem bregman_l1_bound_of_min {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {q₀ xprod_inf : EuclideanSpace ℝ (Fin N)}
    (hq₀_pos : isPosVec q₀) (hxprod_mem : xprod_inf ∈ nonnegSolSet A b)
    (hBreg_min : ∀ z ∈ nonnegSolSet A b,
      specificBregmanDiv L xprod_inf q₀ ≤ specificBregmanDiv L z q₀)
    (hthresh : thresholdConst L * betaOne q₀ L < minWeightedL1Norm A b (initWeight q₀ L)) :
    let w := initWeight q₀ L
    let Q := minWeightedL1Norm A b w
    let β₁ := betaOne q₀ L
    let βmin := betaMin q₀ L
    weightedL1Norm w xprod_inf - Q ≤ l1ErrorBound L Q β₁ βmin * Q := by
  dsimp only
  set w : EuclideanSpace ℝ (Fin N) := initWeight q₀ L
  set Q : ℝ := minWeightedL1Norm A b w
  set β₁ : ℝ := betaOne q₀ L
  set βmin : ℝ := betaMin q₀ L
  have hq₀' : ∀ i : Fin N, 0 < q₀ i := isPosVec_iff.mp hq₀_pos
  have hw_pos : isPosVec w := isPosVec_iff.mpr fun i ↦ by
    simp only [w, initWeight_def, hadamardPowReal_apply]; exact Real.rpow_pos_of_pos (hq₀' i) _
  obtain ⟨zstar, hzstar_mem, hzstar_eq, hzstar_min⟩ :=
    exists_isMinOn_weightedL1Norm ⟨xprod_inf, hxprod_mem⟩ hw_pos
  have hxprod_nn : isNonnegVec xprod_inf := (mem_nonnegSolSet_iff.mp hxprod_mem).1
  have hzstar_nn : isNonnegVec zstar := (mem_nonnegSolSet_iff.mp hzstar_mem).1
  have hBreg_comp : specificBregmanDiv L xprod_inf q₀ ≤ specificBregmanDiv L zstar q₀ :=
    hBreg_min zstar hzstar_mem
  set P : ℝ := weightedL1Norm w xprod_inf
  have hQ_le_P : Q ≤ P := hzstar_min xprod_inf hxprod_mem
  have hβmin_pos : 0 < βmin := by
    simp only [βmin, betaMin_def]
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      mul_pos (isPosVec_iff.mp hw_pos i) (hq₀' i)
  have hβmin_le_β₁ : βmin ≤ β₁ := by
    let idx : Fin N := ⟨0, Nat.pos_of_ne_zero ‹NeZero N›.ne⟩
    have h1 : βmin ≤ w idx * q₀ idx := by
      simp only [βmin, betaMin_def]
      exact Finset.inf'_le (fun j : Fin N ↦ initWeight q₀ L j * q₀ j) (Finset.mem_univ idx)
    have h2 : w idx * q₀ idx ≤ β₁ := by
      simp only [β₁, betaOne_def]
      rw [weightedL1Norm_eq_sum_of_nonneg hw_pos.isNonnegVec hq₀_pos.isNonnegVec]
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (isPosVec_iff.mp hw_pos j))
        (le_of_lt (hq₀' j))) (Finset.mem_univ idx)
    exact h1.trans h2
  have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le hβmin_pos hβmin_le_β₁
  have hP_sum : P = ∑ i : Fin N, w i * xprod_inf i :=
    weightedL1Norm_eq_sum_of_nonneg hw_pos.isNonnegVec hxprod_nn
  have hQ_sum : Q = ∑ i : Fin N, w i * zstar i := by
    simp only [Q, ← hzstar_eq]; exact weightedL1Norm_eq_sum_of_nonneg hw_pos.isNonnegVec hzstar_nn
  by_cases hL2 : L = 2
  · have hthresh2 : β₁ < Q := by simpa [thresholdConst_def, hL2] using hthresh
    have hQ_pos : 0 < Q := lt_trans hβ₁_pos hthresh2
    have hP_pos : 0 < P := lt_of_lt_of_le hQ_pos hQ_le_P
    have hw_one : ∀ i : Fin N, w i = 1 := fun i ↦ by simp [w, initWeight_def, hL2]
    have hβ₁_sum : β₁ = ∑ i : Fin N, q₀ i := by
      simp only [β₁, betaOne_def]
      rw [weightedL1Norm_eq_sum_of_nonneg hw_pos.isNonnegVec hq₀_pos.isNonnegVec]
      simp [hw_one]
    have hP_sum' : P = ∑ i : Fin N, xprod_inf i := by simp [hP_sum, hw_one]
    have hQ_sum' : Q = ∑ i : Fin N, zstar i := by simp [hQ_sum, hw_one]
    have hβmin_le_q₀ : ∀ i : Fin N, βmin ≤ q₀ i := fun i ↦ by
      have h := Finset.inf'_le (fun j : Fin N ↦ initWeight q₀ 2 j * q₀ j) (Finset.mem_univ i)
      have h1 : initWeight q₀ 2 i * q₀ i = q₀ i := by simp [initWeight_def]
      have h2 : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ initWeight q₀ 2 j * q₀ j) =
          βmin := by simp [βmin, betaMin_def, hL2]
      linarith
    have hsum_ineq :
        ∑ i : Fin N, (xprod_inf i * Real.log (xprod_inf i) - xprod_inf i * Real.log (q₀ i) -
          xprod_inf i) ≤
        ∑ i : Fin N, (zstar i * Real.log (zstar i) - zstar i * Real.log (q₀ i) - zstar i) := by
      have h1 := hBreg_comp
      rw [specificBregmanDiv_eq_sum, specificBregmanDiv_eq_sum] at h1
      simp only [bregmanTerm_def, hL2, ↓reduceIte, ← Finset.mul_sum] at h1
      have h2 : ∑ i : Fin N, (xprod_inf i * Real.log (xprod_inf i) -
            xprod_inf i * Real.log (q₀ i) - xprod_inf i + q₀ i) ≤
          ∑ i : Fin N, (zstar i * Real.log (zstar i) -
            zstar i * Real.log (q₀ i) - zstar i + q₀ i) := by linarith
      simp only [Finset.sum_add_distrib] at h2; linarith
    have hlhs_lb : P * Real.log (P / β₁) - P ≤
        ∑ i : Fin N, (xprod_inf i * Real.log (xprod_inf i) - xprod_inf i * Real.log (q₀ i) -
          xprod_inf i) := by
      have hpt : ∀ i : Fin N,
          xprod_inf i - P * (q₀ i / β₁) ≤
            xprod_inf i * Real.log (xprod_inf i) - xprod_inf i * Real.log (q₀ i) -
              xprod_inf i * Real.log (P / β₁) := by
        intro i
        rcases eq_or_lt_of_le (isNonnegVec_iff.mp hxprod_nn i) with h0 | hpos
        · have hnonneg : 0 ≤ P * (q₀ i / β₁) :=
            mul_nonneg (le_of_lt hP_pos) (div_nonneg (le_of_lt (hq₀' i)) (le_of_lt hβ₁_pos))
          simp only [← h0, zero_mul, sub_zero]; linarith
        · have hb_pos : 0 < P * (q₀ i / β₁) := mul_pos hP_pos (div_pos (hq₀' i) hβ₁_pos)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos hpos)
          have hlog_lhs : Real.log (P * (q₀ i / β₁) / xprod_inf i) =
              Real.log (P / β₁) + Real.log (q₀ i) - Real.log (xprod_inf i) := by
            rw [Real.log_div (ne_of_gt hb_pos) (ne_of_gt hpos),
              Real.log_mul (ne_of_gt hP_pos) (ne_of_gt (div_pos (hq₀' i) hβ₁_pos)),
              Real.log_div (ne_of_gt (hq₀' i)) (ne_of_gt hβ₁_pos),
              Real.log_div (ne_of_gt hP_pos) (ne_of_gt hβ₁_pos)]
            ring
          rw [hlog_lhs] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
          have hdiv_cancel : xprod_inf i * (P * (q₀ i / β₁) / xprod_inf i) = P * (q₀ i / β₁) :=
            mul_div_cancel₀ _ (ne_of_gt hpos)
          rw [mul_sub, mul_sub, hdiv_cancel, mul_one] at hmul; linarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hpt i
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hP_sum',
        ← Finset.sum_div, ← hβ₁_sum, div_self (ne_of_gt hβ₁_pos), mul_one, sub_self] at hsum
      simp only [Finset.sum_sub_distrib, ← hP_sum']
      linarith
    have hrhs_ub :
        ∑ i : Fin N, (zstar i * Real.log (zstar i) - zstar i * Real.log (q₀ i) - zstar i) ≤
          Q * Real.log (Q / βmin) - Q := by
      have hpt : ∀ i : Fin N,
          zstar i * Real.log (zstar i) - zstar i * Real.log (q₀ i) - zstar i ≤
            zstar i * Real.log Q - zstar i * Real.log βmin - zstar i := by
        intro i
        have hz_le_Q : zstar i ≤ Q := by
          rw [hQ_sum']
          exact Finset.single_le_sum (fun j _ ↦ isNonnegVec_iff.mp hzstar_nn j) (Finset.mem_univ i)
        have h1 : zstar i * Real.log (zstar i) ≤ zstar i * Real.log Q := by
          rcases eq_or_lt_of_le (isNonnegVec_iff.mp hzstar_nn i) with h0 | hpos
          · simp [← h0]
          · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hz_le_Q) (le_of_lt hpos)
        have h2 : zstar i * Real.log βmin ≤ zstar i * Real.log (q₀ i) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hβmin_pos (hβmin_le_q₀ i))
            (isNonnegVec_iff.mp hzstar_nn i)
        linarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hpt i
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hQ_sum'] at hsum
      simp only [Finset.sum_sub_distrib, ← hQ_sum']
      rw [Real.log_div (ne_of_gt hQ_pos) (ne_of_gt hβmin_pos)]
      linarith
    have hPQ_log : P - Q ≤ P * Real.log (P / Q) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hQ_pos hP_pos)
      rw [Real.log_div (ne_of_gt hQ_pos) (ne_of_gt hP_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hP_pos)
      have hdiv_cancel : P * (Q / P) = Q := mul_div_cancel₀ Q (ne_of_gt hP_pos)
      rw [mul_sub, mul_sub, hdiv_cancel, mul_one] at hmul
      rw [Real.log_div (ne_of_gt hP_pos) (ne_of_gt hQ_pos)]
      linarith
    have hlog_split1 : P * Real.log (P / β₁) = P * Real.log (P / Q) + P * Real.log (Q / β₁) := by
      rw [Real.log_div (ne_of_gt hP_pos) (ne_of_gt hβ₁_pos),
        Real.log_div (ne_of_gt hP_pos) (ne_of_gt hQ_pos),
        Real.log_div (ne_of_gt hQ_pos) (ne_of_gt hβ₁_pos)]; ring
    have hlog_split2 :
        Q * Real.log (Q / βmin) = Q * Real.log (Q / β₁) + Q * Real.log (β₁ / βmin) := by
      rw [Real.log_div (ne_of_gt hQ_pos) (ne_of_gt hβmin_pos),
        Real.log_div (ne_of_gt hQ_pos) (ne_of_gt hβ₁_pos),
        Real.log_div (ne_of_gt hβ₁_pos) (ne_of_gt hβmin_pos)]; ring
    have hlog_denom_pos : 0 < Real.log (Q / β₁) :=
      Real.log_pos ((one_lt_div hβ₁_pos).mpr hthresh2)
    rw [l1ErrorBound_def, ite_eq_left_iff.mpr fun h ↦ absurd hL2 h,
      div_mul_eq_mul_div, le_div_iff₀ hlog_denom_pos]
    linarith
  · have hL3 : 3 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3r : (3 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL3
    have hLsub2_pos : (0 : ℝ) < (L : ℝ) - 2 := by linarith
    set α : ℝ := (2 : ℝ) / (L : ℝ)
    set γ : ℝ := 1 - α
    have hα_pos : 0 < α := div_pos two_pos hL_pos
    have hγ_pos : 0 < γ := by rw [sub_pos, div_lt_one hL_pos]; linarith
    have hγ_eq : γ = ((L : ℝ) - 2) / (L : ℝ) := by simp [γ, α]; field_simp [ne_of_gt hL_pos]
    have hthresh3 : ((L : ℝ) / 2) ^ ((L : ℝ) / ((L : ℝ) - 2)) * β₁ < Q := by
      simpa [thresholdConst_def, hL2] using hthresh
    have hQ_pos : 0 < Q := lt_trans (by positivity) hthresh3
    have hP_pos : 0 < P := lt_of_lt_of_le hQ_pos hQ_le_P
    have hw_q₀ : ∀ i : Fin N, w i * q₀ i = q₀ i ^ α := fun i ↦ by
      simp only [w, initWeight_def, hadamardPowReal_apply]
      conv_rhs => rw [show α = ((2 : ℝ) / (L : ℝ) - 1) + 1 by ring]
      rw [Real.rpow_add (hq₀' i), Real.rpow_one]
    have hβ₁_sum : β₁ = ∑ i : Fin N, q₀ i ^ α := by
      simp only [β₁, betaOne_def]
      rw [weightedL1Norm_eq_sum_of_nonneg hw_pos.isNonnegVec hq₀_pos.isNonnegVec]
      exact Finset.sum_congr rfl fun i _ ↦ hw_q₀ i
    have hβmin_le : ∀ i : Fin N, βmin ≤ q₀ i ^ α := fun i ↦ by
      rw [← hw_q₀ i]; simp only [βmin, betaMin_def]
      exact Finset.inf'_le (fun j : Fin N ↦ initWeight q₀ L j * q₀ j) (Finset.mem_univ i)
    have hsum_ineq :
        2 * P - (L : ℝ) * ∑ i : Fin N, xprod_inf i ^ α ≤
        2 * Q - (L : ℝ) * ∑ i : Fin N, zstar i ^ α := by
      have h1 := hBreg_comp
      rw [specificBregmanDiv_eq_sum, specificBregmanDiv_eq_sum] at h1
      have heq_z : ∀ z : EuclideanSpace ℝ (Fin N),
          ∑ i : Fin N, bregmanTerm L (z i) (q₀ i) =
          (1 / (2 * ((L : ℝ) - 2))) *
            (((L : ℝ) - 2) * ∑ i : Fin N, q₀ i ^ α +
              2 * ∑ i : Fin N, w i * z i - (L : ℝ) * ∑ i : Fin N, z i ^ α) := by
        intro z
        rw [Finset.sum_congr rfl fun i _ ↦ bregmanTerm_gt_two_eq hL3 (z i) (hq₀' i)]
        have hwz : ∀ i : Fin N, 2 * q₀ i ^ ((2 : ℝ) / (L : ℝ) - 1) * z i = 2 * (w i * z i) :=
          fun i ↦ by simp [w, initWeight_def, hadamardPowReal_apply]; ring
        simp only [hwz, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, α]
      rw [heq_z xprod_inf, heq_z zstar, mul_le_mul_iff_of_pos_left (by positivity),
        ← hP_sum, ← hQ_sum] at h1
      linarith
    have hprod_factor : ∀ (i : Fin N) {y : ℝ}, 0 < y →
        y ^ α = (w i * y) ^ α * (q₀ i ^ α) ^ γ := by
      intro i y hy
      have hwi : w i = q₀ i ^ (α - 1) := by simp [w, initWeight_def, hadamardPowReal_apply, α]
      rw [hwi, Real.mul_rpow (Real.rpow_nonneg (le_of_lt (hq₀' i)) _) (le_of_lt hy),
        ← Real.rpow_mul (le_of_lt (hq₀' i)), ← Real.rpow_mul (le_of_lt (hq₀' i)),
        mul_right_comm, ← Real.rpow_add (hq₀' i),
        show (α - 1) * α + α * γ = 0 by simp [γ]; ring, Real.rpow_zero, one_mul]
    have hholder : ∑ i : Fin N, xprod_inf i ^ α ≤ P ^ α * β₁ ^ γ := by
      have hpq : Real.HolderConjugate (1 / α) (1 / γ) := by
        rw [Real.holderConjugate_iff]; exact ⟨one_lt_one_div hα_pos (by linarith), by simp [γ]⟩
      have hprod : ∀ i : Fin N, xprod_inf i ^ α = (w i * xprod_inf i) ^ α * (q₀ i ^ α) ^ γ :=
        fun i ↦ by
        rcases eq_or_lt_of_le (isNonnegVec_iff.mp hxprod_nn i) with h0 | hpos
        · simp [← h0, Real.zero_rpow (ne_of_gt hα_pos)]
        · exact hprod_factor i hpos
      have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpq
        (fun i _ ↦ Real.rpow_nonneg
          (mul_nonneg (le_of_lt (isPosVec_iff.mp hw_pos i)) (isNonnegVec_iff.mp hxprod_nn i)) α)
        (fun i _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (le_of_lt (hq₀' i)) α) γ)
      have h1' : ∑ i : Fin N, xprod_inf i ^ α ≤
          (∑ i : Fin N, ((w i * xprod_inf i) ^ α) ^ (1 / α)) ^ (1 / (1 / α)) *
          (∑ i : Fin N, ((q₀ i ^ α) ^ γ) ^ (1 / γ)) ^ (1 / (1 / γ)) := by simpa [hprod] using h1
      refine h1'.trans_eq ?_
      simp only [one_div_one_div, hP_sum, hβ₁_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul
          (mul_nonneg (le_of_lt (isPosVec_iff.mp hw_pos i)) (isNonnegVec_iff.mp hxprod_nn i)),
          mul_one_div_cancel (ne_of_gt hα_pos), Real.rpow_one]
      · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (Real.rpow_nonneg (le_of_lt (hq₀' i)) α),
          mul_one_div_cancel (ne_of_gt hγ_pos), Real.rpow_one]
    have hz_lb : Q ^ (-γ) * βmin ^ γ * Q ≤ ∑ i : Fin N, zstar i ^ α := by
      have hpt : ∀ i : Fin N, Q ^ (-γ) * βmin ^ γ * (w i * zstar i) ≤ zstar i ^ α := by
        intro i
        rcases eq_or_lt_of_le (isNonnegVec_iff.mp hzstar_nn i) with h0 | hpos
        · simp [← h0, Real.zero_rpow (ne_of_gt hα_pos)]
        · have hwi_le_Q : w i * zstar i ≤ Q := by
            rw [hQ_sum]
            exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (isPosVec_iff.mp hw_pos j))
              (isNonnegVec_iff.mp hzstar_nn j)) (Finset.mem_univ i)
          have h1 : Q ^ (-γ) * (w i * zstar i) ≤ (w i * zstar i) ^ α := by
            have hpow := Real.rpow_le_rpow_of_exponent_ge
              (div_pos (mul_pos (isPosVec_iff.mp hw_pos i) hpos) hQ_pos)
              ((div_le_one hQ_pos).mpr hwi_le_Q) (by linarith : α ≤ 1)
            rw [Real.rpow_one, Real.div_rpow
              (mul_nonneg (le_of_lt (isPosVec_iff.mp hw_pos i)) (le_of_lt hpos))
              (le_of_lt hQ_pos), div_le_div_iff₀ hQ_pos (Real.rpow_pos_of_pos hQ_pos _)] at hpow
            have hQ_split : Q ^ α * Q ^ γ = Q := by
              rw [← Real.rpow_add hQ_pos, show α + γ = 1 by simp [γ], Real.rpow_one]
            have hQ_neg_cancel : Q ^ (-γ) * Q ^ γ = 1 := by
              rw [← Real.rpow_add hQ_pos, neg_add_cancel, Real.rpow_zero]
            refine (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hQ_pos α)).mp ?_
            have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (le_of_lt hQ_pos) (-γ))
            calc Q ^ (-γ) * (w i * zstar i) * Q ^ α
                = Q ^ (-γ) * ((w i * zstar i) * Q ^ α) := by ring
              _ ≤ Q ^ (-γ) * ((w i * zstar i) ^ α * Q) := hmul
              _ = Q ^ (-γ) * ((w i * zstar i) ^ α * (Q ^ α * Q ^ γ)) := by rw [hQ_split]
              _ = (w i * zstar i) ^ α * (Q ^ (-γ) * Q ^ γ) * Q ^ α := by ring
              _ = (w i * zstar i) ^ α * Q ^ α := by rw [hQ_neg_cancel, mul_one]
          have h2 : βmin ^ γ ≤ (q₀ i ^ α) ^ γ :=
            Real.rpow_le_rpow (le_of_lt hβmin_pos) (hβmin_le i) (le_of_lt hγ_pos)
          rw [hprod_factor i hpos]
          calc Q ^ (-γ) * βmin ^ γ * (w i * zstar i)
              = (Q ^ (-γ) * (w i * zstar i)) * βmin ^ γ := by ring
            _ ≤ (w i * zstar i) ^ α * (q₀ i ^ α) ^ γ :=
                mul_le_mul h1 h2 (Real.rpow_nonneg (le_of_lt hβmin_pos) γ)
                  (Real.rpow_nonneg
                    (mul_nonneg (le_of_lt (isPosVec_iff.mp hw_pos i)) (le_of_lt hpos)) α)
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hpt i
      simpa [← Finset.mul_sum, ← hQ_sum] using hsum
    have hP_amgm : P ^ α ≤ γ * Q ^ α + α * (Q ^ (-γ) * P) := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (le_of_lt hγ_pos) (le_of_lt hα_pos)
        (Real.rpow_nonneg (le_of_lt hQ_pos) α)
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hQ_pos) (-γ)) (le_of_lt hP_pos))
        (by simp [γ])
      have hgm_eq : (Q ^ α) ^ γ * (Q ^ (-γ) * P) ^ α = P ^ α := by
        rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hQ_pos) _) (le_of_lt hP_pos),
          ← Real.rpow_mul (le_of_lt hQ_pos), ← Real.rpow_mul (le_of_lt hQ_pos), ← mul_assoc,
          ← Real.rpow_add hQ_pos, show α * γ + -γ * α = 0 by ring, Real.rpow_zero, one_mul]
      rwa [hgm_eq] at hgm
    have h_step : 2 * P - (L : ℝ) * (γ * Q ^ α + α * (Q ^ (-γ) * P)) * β₁ ^ γ ≤
        2 * Q - (L : ℝ) * (Q ^ (-γ) * βmin ^ γ * Q) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hP_amgm (Real.rpow_nonneg (le_of_lt hβ₁_pos) γ))
        (le_of_lt hL_pos)
      have h2 := mul_le_mul_of_nonneg_left hz_lb (le_of_lt hL_pos)
      linarith [mul_le_mul_of_nonneg_left hholder (le_of_lt hL_pos)]
    have hL_alpha : (L : ℝ) * α = 2 := by simp [α, mul_div_cancel₀ _ (ne_of_gt hL_pos)]
    have hL_gamma : (L : ℝ) * γ = (L : ℝ) - 2 := by
      rw [hγ_eq, mul_div_cancel₀ _ (ne_of_gt hL_pos)]
    have hmul_Qγ := mul_le_mul_of_nonneg_left h_step (Real.rpow_nonneg (le_of_lt hQ_pos) γ)
    have hQ_cancel : Q ^ γ * Q ^ (-γ) = 1 := by
      rw [← Real.rpow_add hQ_pos, add_neg_cancel, Real.rpow_zero]
    have hQ_pow1 : Q ^ γ * Q ^ α = Q := by
      rw [← Real.rpow_add hQ_pos, show γ + α = 1 by simp [γ], Real.rpow_one]
    have hexpand :
        (2 * Q ^ γ - 2 * β₁ ^ γ) * (P - Q) ≤ (L : ℝ) * (β₁ ^ γ - βmin ^ γ) * Q := by
      have hL_rewr :
          Q ^ γ * (2 * P - (L : ℝ) * (γ * Q ^ α + α * (Q ^ (-γ) * P)) * β₁ ^ γ) =
          2 * Q ^ γ * P - ((L : ℝ) - 2) * Q * β₁ ^ γ - 2 * P * β₁ ^ γ := by
        calc Q ^ γ * (2 * P - (L : ℝ) * (γ * Q ^ α + α * (Q ^ (-γ) * P)) * β₁ ^ γ)
            = 2 * Q ^ γ * P - ((L : ℝ) * γ) * (Q ^ γ * Q ^ α) * β₁ ^ γ -
                ((L : ℝ) * α) * (Q ^ γ * Q ^ (-γ)) * P * β₁ ^ γ := by ring
          _ = 2 * Q ^ γ * P - ((L : ℝ) - 2) * Q * β₁ ^ γ - 2 * P * β₁ ^ γ := by
              rw [hL_gamma, hQ_pow1, hL_alpha, hQ_cancel, mul_one]
      have hR_rewr :
          Q ^ γ * (2 * Q - (L : ℝ) * (Q ^ (-γ) * βmin ^ γ * Q)) =
          2 * Q ^ γ * Q - (L : ℝ) * βmin ^ γ * Q := by
        calc Q ^ γ * (2 * Q - (L : ℝ) * (Q ^ (-γ) * βmin ^ γ * Q))
            = 2 * Q ^ γ * Q - (L : ℝ) * (Q ^ γ * Q ^ (-γ)) * βmin ^ γ * Q := by ring
          _ = 2 * Q ^ γ * Q - (L : ℝ) * βmin ^ γ * Q := by rw [hQ_cancel, mul_one]
      rw [hL_rewr, hR_rewr] at hmul_Qγ
      linarith
    have hdenom_pos : 0 < 2 * Q ^ γ - (L : ℝ) * β₁ ^ γ := by
      have hpow := Real.rpow_lt_rpow (by positivity) hthresh3 hγ_pos
      rw [Real.mul_rpow (by positivity) (le_of_lt hβ₁_pos),
        ← Real.rpow_mul (by positivity),
        show ((L : ℝ) / ((L : ℝ) - 2)) * γ = 1 by
          rw [hγ_eq, div_mul_div_cancel₀ (ne_of_gt hLsub2_pos), div_self (ne_of_gt hL_pos)],
        Real.rpow_one] at hpow
      linarith
    have hdenom_le : 2 * Q ^ γ - (L : ℝ) * β₁ ^ γ ≤ 2 * Q ^ γ - 2 * β₁ ^ γ := by
      nlinarith [Real.rpow_pos_of_pos hβ₁_pos γ]
    have hfinal : (2 * Q ^ γ - (L : ℝ) * β₁ ^ γ) * (P - Q) ≤
        (L : ℝ) * (β₁ ^ γ - βmin ^ γ) * Q :=
      (mul_le_mul_of_nonneg_right hdenom_le (sub_nonneg.mpr hQ_le_P)).trans hexpand
    rw [l1ErrorBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hL2]
    dsimp only
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
    linarith [hfinal]

end OptimalityFromBregman

/-! ### Unnormalized and Dynamic-Rate $\ell_1$-Equivalence Theorems -/

section MainL1Theorems

/-- Weighted $\ell_1$-equivalence theorem for unnormalized gradient flow
(`\ref{theorem:L1_equivalence_positive}`, Theorem 2.1 of Chou–Maly–Rauhut 2023), using the sound
threshold condition $c_L \beta_1 < Q$. -/
theorem l1_equivalence_positive {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    (hS : (nonnegSolSet A b).Nonempty) {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsUnnormGradientFlow A b L x) (hx0 : isPosVec (x 0))
    (hthresh :
      let q₀ := hadamardPowNat (x 0) L
      thresholdConst L * betaOne q₀ L < minWeightedL1Norm A b (initWeight q₀ L)) :
    ∃ xprod_inf ∈ nonnegSolSet A b,
      Tendsto (fun t ↦ hadamardPowNat (x t) L) atTop (nhds xprod_inf) ∧
      ∀ [NeZero N],
        let q₀ := hadamardPowNat (x 0) L
        let w := initWeight q₀ L
        let Q := minWeightedL1Norm A b w
        let β₁ := betaOne q₀ L
        let βmin := betaMin q₀ L
        weightedL1Norm w xprod_inf - Q ≤ l1ErrorBound L Q β₁ βmin * Q := by
  obtain ⟨xprod_inf, hxprod_mem, hxprod_lim, _, hBreg_min⟩ :=
    unnorm_flow_convergence A b hL hS hflow hx0
  refine ⟨xprod_inf, hxprod_mem, hxprod_lim, fun [NeZero N] ↦ ?_⟩
  exact bregman_l1_bound_of_min A b hL (isPosVec_hadamardPowNat hx0 L) hxprod_mem hBreg_min
    hthresh

/-- Convergence and weighted $\ell_1$-optimality bound for weight-normalized gradient flow with
the time-dependent learning rate $(\eta_r, \eta_{\mathbf{u}}) = (r^2, 1)$
(`\ref{theorem:optimality_dynamic_rate}`, with the weighted $\ell_1$ bound conditioned on
$c_L \beta_1 < Q$). -/
theorem optimality_dynamic_rate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u)
    (hu0 : ‖u 0‖ = 1) (hr0 : 0 < r 0) (hu0_pos : isPosVec (u 0))
    (hb : b ≠ 0) (hS : (nonnegSolSet A b).Nonempty) :
    ∃ xprod_inf ∈ nonnegSolSet A b,
      Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) L) atTop (nhds xprod_inf) ∧
      ∀ [NeZero N],
        let q₀ := hadamardPowNat (polarParam (r 0) (u 0)) L
        let w := initWeight q₀ L
        let Q := minWeightedL1Norm A b w
        let β₁ := betaOne q₀ L
        let βmin := betaMin q₀ L
        thresholdConst L * β₁ < Q →
        weightedL1Norm w xprod_inf - Q ≤ l1ErrorBound L Q β₁ βmin * Q := by
  have hflow_pos :
      (∀ t ≥ (0 : ℝ), 0 < r t) ∧ (∀ t ≥ (0 : ℝ), isPosVec (u t)) := by
    have hηr : ContinuousOn (fun t ↦ r t ^ 2) (Ici (0 : ℝ)) := fun t ht ↦
      (((isWnGradientFlow_def _ _ _ _ _ _ _).mp hflow t ht).1.continuousAt.continuousWithinAt).pow
        2
    exact ⟨fun t ht ↦ (non_negative hL hηr continuousOn_const hflow hr0 hu0_pos ht).1,
      fun t ht ↦ (non_negative hL hηr continuousOn_const hflow hr0 hu0_pos ht).2⟩
  have hx_pos : ∀ t ≥ (0 : ℝ), isPosVec (polarParam (r t) (u t)) := fun t ht ↦
    isPosVec_iff.mpr fun i ↦ by
      have hunorm : ‖u t‖ = 1 := (constant_norm hflow ht).trans hu0
      simp only [polarParam_apply, hunorm, div_one]
      exact mul_pos (hflow_pos.1 t ht) (isPosVec_iff.mp (hflow_pos.2 t ht) i)
  have hx_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ polarParam (r s) (u s))
        (-(‖polarParam (r t) (u t)‖ ^ 2 •
          gradFactorizedLoss A b L (polarParam (r t) (u t)))) t :=
    fun t ht ↦ corollary_dynamic_reduction_dynamic_rate A b L hflow hu0 ht
  have hloss_zero := convergence_dynamic_rate A b hL hflow hu0 hr0 hu0_pos hb hS
  obtain ⟨xprod_inf, hxprod_mem, hxprod_lim, _, hBreg_min⟩ :=
    bregman_limit_convergence A b hL hx_deriv hx_pos (fun _ _ ↦ sq_nonneg _) hloss_zero hS
  refine ⟨xprod_inf, hxprod_mem, hxprod_lim, fun [NeZero N] hthresh ↦ ?_⟩
  exact bregman_l1_bound_of_min A b hL (isPosVec_hadamardPowNat (hx_pos 0 le_rfl) L)
    hxprod_mem hBreg_min hthresh

end MainL1Theorems

end Papers.arxiv_2305_05448
