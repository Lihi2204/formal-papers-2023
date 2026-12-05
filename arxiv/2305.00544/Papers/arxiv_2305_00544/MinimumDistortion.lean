module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Siyao Li and Giuseppe Caire,
"On the State Estimation Error of \"Beam-Pointing\" Channels: The Binary Case",
arXiv:2305.00544 (v1), https://arxiv.org/abs/2305.00544.
Original paper copyright (c) 2023 Siyao Li and Giuseppe Caire, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2305_00544.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Minimum Sequences, Closed-Form Peak Distortion, and Global Optimality

Optimization sequence $\{c_j\}_{j=1}^L$ and minimum distortion expression $D(B_{\mathrm{peak}})$
for the binary beam-pointing channel with in-block memory under a peak input cost constraint.

## Main declarations

- `Papers.«arxiv-2305.00544».optRem`, `Papers.«arxiv-2305.00544».optSeq`: iterative
  remaining-mass and beam-allocation sequence $c_1 = \min(M/2, B_{\mathrm{peak}})$,
  $c_j = \min((M - \sum_{k < j} c_k)/2, B_{\mathrm{peak}})$.
- `Papers.«arxiv-2305.00544».peakDistortionFormula`: minimum distortion objective
  $\sum_{j=1}^L \frac{2[c_j - 2^{L-j}]^+}{M} + \frac{2[M - \sum_{j=1}^L c_j - 1]^+}{M}$.
- `Papers.«arxiv-2305.00544».peakDistortionFormula_eq_closedForm`: exact closed-form identity
  $D(B_{\mathrm{peak}}) = \frac{2}{M} \max\bigl(0, M - 1 - \sum_{r=0}^{L-1}
  \min(B_{\mathrm{peak}}, 2^r)\bigr)$.
- `Papers.«arxiv-2305.00544».peakDistortionFormula_le_of_le`: global optimality of `optSeq`
  among all sequences satisfying $c_j \le B_{\mathrm{peak}}$.
- `Papers.«arxiv-2305.00544».remark1_optimal_interval`: non-uniqueness characterization for
  $L = 1$, showing every $c_1 \in [1, \min(B_{\mathrm{peak}}, M - 1)]$ achieves
  $D(B_{\mathrm{peak}})$.

## Source correspondence

Corresponds to Section III-A (Theorem 1 equations `\eqref{eq:peak-each-d}`–`\eqref{eq:b0s-peak}`,
optimality step in lines 487–500, and Remark 1 in lines 502–505) of
`ITW2023SL_v3.tex` (`arXiv:2305.00544v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00544

open scoped BigOperators

/-! ### Iterative Beam-Allocation Sequence and Closed-Form Identity -/

/-- Iterative remaining state mass $R_j = M - \sum_{k < j} c_k$ for the sequence in
\eqref{eq:b0s-peak}, with $R_0 = M$ and $R_{j+1} = R_j - \min(R_j / 2, B)$. -/
@[expose] def optRem (M : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => (M : ℝ)
  | j + 1 => optRem M B j - min (optRem M B j / 2) B

/-- Definitional unfolding of `optRem` at `0`. -/
@[simp, grind =]
theorem optRem_zero (M : ℕ) (B : ℝ) : optRem M B 0 = (M : ℝ) := rfl

/-- Definitional unfolding of `optRem` at `j + 1`. -/
theorem optRem_succ (M : ℕ) (B : ℝ) (j : ℕ) :
    optRem M B (j + 1) = optRem M B j - min (optRem M B j / 2) B := rfl

/-- Iterative beam-allocation sequence $\{c_j\}_{j \ge 0}$ (0-indexed) from \eqref{eq:b0s-peak}:
$c_0 = \min(M/2, B)$ and $c_j = \min((M - \sum_{k < j} c_k)/2, B)$. -/
@[expose] def optSeq (M : ℕ) (B : ℝ) (j : ℕ) : ℝ :=
  min (optRem M B j / 2) B

/-- Definitional unfolding of `optSeq`. -/
lemma optSeq_def (M : ℕ) (B : ℝ) (j : ℕ) :
    optSeq M B j = min (optRem M B j / 2) B := rfl

/-- Recurrence relation `optRem M B (j + 1) = optRem M B j - optSeq M B j`. -/
theorem optRem_succ_eq_sub (M : ℕ) (B : ℝ) (j : ℕ) :
    optRem M B (j + 1) = optRem M B j - optSeq M B j := rfl

/-- Partial-sum conservation `(∑ k ∈ Finset.range j, optSeq M B k) + optRem M B j = M`. -/
theorem sum_optSeq_add_optRem (M : ℕ) (B : ℝ) (j : ℕ) :
    (∑ k ∈ Finset.range j, optSeq M B k) + optRem M B j = (M : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, optRem_succ_eq_sub]
    linarith

/-- Explicit cumulative-sum form of `optSeq` matching \eqref{eq:b0s-peak}. -/
theorem optSeq_eq_recurrence (M : ℕ) (B : ℝ) (j : ℕ) :
    optSeq M B j = min (((M : ℝ) - ∑ k ∈ Finset.range j, optSeq M B k) / 2) B := by
  rw [optSeq_def, ← sum_optSeq_add_optRem M B j]
  ring_nf

/-- Non-negativity of `optRem M B j`. -/
theorem optRem_nonneg (M : ℕ) (B : ℝ) (j : ℕ) : 0 ≤ optRem M B j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [optRem_succ]
    have hle : min (optRem M B j / 2) B ≤ optRem M B j / 2 := min_le_left _ _
    linarith

/-- Non-negativity of `optSeq M B j` when `0 ≤ B`. -/
theorem optSeq_nonneg {M : ℕ} {B : ℝ} (hB : 0 ≤ B) (j : ℕ) : 0 ≤ optSeq M B j :=
  le_min (div_nonneg (optRem_nonneg M B j) (by norm_num)) hB

/-- Peak upper bound `optSeq M B j ≤ B`. -/
theorem optSeq_le_peak (M : ℕ) (B : ℝ) (j : ℕ) : optSeq M B j ≤ B :=
  min_le_right _ _

/-- Cumulative upper bound `∑ k ∈ Finset.range L, optSeq M B k ≤ M`. -/
theorem sum_optSeq_le (M : ℕ) (B : ℝ) (L : ℕ) :
    (∑ k ∈ Finset.range L, optSeq M B k) ≤ (M : ℝ) := by
  have hsum := sum_optSeq_add_optRem M B L
  have hrem := optRem_nonneg M B L
  linarith

/-- Minimum distortion objective $D(B_{\mathrm{peak}})$ from \eqref{eq:peak-each-d}:
$\sum_{j=0}^{L-1} \frac{2 [c_j - 2^{L-1-j}]^+}{M} +
\frac{2 [M - \sum_{j=0}^{L-1} c_j - 1]^+}{M}$. -/
@[expose] def peakDistortionFormula (M L : ℕ) (B : ℝ) : ℝ :=
  (∑ j : Fin L, 2 * max 0 (optSeq M B j.1 - (2 : ℝ) ^ (L - 1 - j.1)) / (M : ℝ)) +
    2 * max 0 ((M : ℝ) - (∑ j : Fin L, optSeq M B j.1) - 1) / (M : ℝ)

/-- Definitional unfolding of `peakDistortionFormula`. -/
lemma peakDistortionFormula_def (M L : ℕ) (B : ℝ) :
    peakDistortionFormula M L B =
      (∑ j : Fin L, 2 * max 0 (optSeq M B j.1 - (2 : ℝ) ^ (L - 1 - j.1)) / (M : ℝ)) +
        2 * max 0 ((M : ℝ) - (∑ j : Fin L, optSeq M B j.1) - 1) / (M : ℝ) := rfl

private def remSeq (R B : ℝ) : ℕ → ℝ
  | 0 => R
  | j + 1 => remSeq R B j - min (remSeq R B j / 2) B

private def allocSeq (R B : ℝ) (j : ℕ) : ℝ :=
  min (remSeq R B j / 2) B

private lemma remSeq_shift (R B : ℝ) (j : ℕ) :
    remSeq R B (j + 1) = remSeq (R - allocSeq R B 0) B j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change remSeq R B (j + 1) - min (remSeq R B (j + 1) / 2) B =
      remSeq (R - allocSeq R B 0) B j - min (remSeq (R - allocSeq R B 0) B j / 2) B
    rw [ih]

private lemma allocSeq_shift (R B : ℝ) (j : ℕ) :
    allocSeq R B (j + 1) = allocSeq (R - allocSeq R B 0) B j := by
  simp only [allocSeq, remSeq_shift]

private def excessSum (R B : ℝ) : ℕ → ℝ
  | 0 => max 0 (R - 1)
  | L + 1 => max 0 (allocSeq R B 0 - (2 : ℝ) ^ L) + excessSum (R - allocSeq R B 0) B L

private lemma excessSum_eq (R B : ℝ) :
    ∀ L : ℕ, excessSum R B L =
      (∑ j : Fin L, max 0 (allocSeq R B j.1 - (2 : ℝ) ^ (L - 1 - j.1))) +
        max 0 (R - (∑ j : Fin L, allocSeq R B j.1) - 1)
  | 0 => by simp [excessSum]
  | L + 1 => by
    rw [excessSum, excessSum_eq (R - allocSeq R B 0) B L]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htop : (L + 1 - 1 - (0 : Fin (L + 1)).1) = L := by simp
    rw [htop]
    have hcong1 :
        (∑ j : Fin L, max 0 (allocSeq (R - allocSeq R B 0) B j.1 - (2 : ℝ) ^ (L - 1 - j.1))) =
        ∑ j : Fin L, max 0 (allocSeq R B j.succ.1 - (2 : ℝ) ^ (L + 1 - 1 - j.succ.1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, allocSeq_shift]
      have hexp : L - 1 - j.1 = L + 1 - 1 - (j.1 + 1) := by omega
      rw [hexp]
    have hcong2 :
        (∑ j : Fin L, allocSeq (R - allocSeq R B 0) B j.1) =
        ∑ j : Fin L, allocSeq R B j.succ.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, allocSeq_shift]
    rw [hcong1, hcong2]
    simp only [Fin.val_zero]
    have hsub :
        R - allocSeq R B 0 - (∑ j : Fin L, allocSeq R B j.succ.1) - 1 =
        R - (allocSeq R B 0 + ∑ j : Fin L, allocSeq R B j.succ.1) - 1 := by ring
    rw [hsub, add_assoc]

private def capSum (B : ℝ) (L : ℕ) : ℝ :=
  ∑ r ∈ Finset.range L, min B ((2 : ℝ) ^ r)

private lemma capSum_nonneg {B : ℝ} (hB : 0 ≤ B) (L : ℕ) : 0 ≤ capSum B L :=
  Finset.sum_nonneg fun r _ ↦ le_min hB (by positivity)

private lemma capSum_le_pow_sub_one (B : ℝ) (L : ℕ) :
    1 + capSum B L ≤ (2 : ℝ) ^ L := by
  induction L with
  | zero => simp [capSum]
  | succ L ih =>
    rw [capSum, Finset.sum_range_succ, ← capSum]
    have hmin : min B ((2 : ℝ) ^ L) ≤ (2 : ℝ) ^ L := min_le_right _ _
    have hpow : (2 : ℝ) ^ (L + 1) = (2 : ℝ) ^ L + (2 : ℝ) ^ L := by ring
    linarith

private lemma capSum_eq_pow_sub_one_of_lt {B : ℝ} {L : ℕ} (hLT : (2 : ℝ) ^ L < B) :
    1 + capSum B L = (2 : ℝ) ^ L := by
  induction L with
  | zero => simp [capSum]
  | succ L ih =>
    rw [capSum, Finset.sum_range_succ, ← capSum]
    have hpowL : (2 : ℝ) ^ L < (2 : ℝ) ^ (L + 1) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self L)
    have hLT' : (2 : ℝ) ^ L < B := lt_trans hpowL hLT
    have hmin : min B ((2 : ℝ) ^ L) = (2 : ℝ) ^ L := min_eq_right hLT'.le
    rw [hmin]
    have hpow : (2 : ℝ) ^ (L + 1) = (2 : ℝ) ^ L + (2 : ℝ) ^ L := by ring
    linarith [ih hLT']

private lemma min_le_one_add_capSum {B : ℝ} (hB : 0 ≤ B) (L : ℕ) :
    min B ((2 : ℝ) ^ L) ≤ 1 + capSum B L := by
  induction L with
  | zero =>
    simp only [pow_zero, capSum, Finset.range_zero, Finset.sum_empty, add_zero]
    exact min_le_right _ _
  | succ L ih =>
    rw [capSum, Finset.sum_range_succ, ← capSum]
    by_cases hBp : B ≤ (2 : ℝ) ^ L
    · have h1 : min B ((2 : ℝ) ^ L) = B := min_eq_left hBp
      have h2 : min B ((2 : ℝ) ^ (L + 1)) ≤ B := min_le_left _ _
      have h3 : 0 ≤ capSum B L := capSum_nonneg hB L
      linarith
    · push Not at hBp
      have h1 : min B ((2 : ℝ) ^ L) = (2 : ℝ) ^ L := min_eq_right hBp.le
      have h2 : min B ((2 : ℝ) ^ (L + 1)) ≤ (2 : ℝ) ^ (L + 1) := min_le_right _ _
      have hpow : (2 : ℝ) ^ (L + 1) = (2 : ℝ) ^ L + (2 : ℝ) ^ L := by ring
      linarith

private lemma excessSum_eq_max_sub {B : ℝ} (hB : 0 ≤ B) :
    ∀ (L : ℕ) (R : ℝ), 0 ≤ R → excessSum R B L = max 0 (R - 1 - capSum B L)
  | 0, R, _ => by
    simp [excessSum, capSum]
  | L + 1, R, hR => by
    let c := allocSeq R B 0
    have hc_def : c = min (R / 2) B := rfl
    have hc_nonneg : 0 ≤ c := le_min (div_nonneg hR (by norm_num)) hB
    have hc_le_half : c ≤ R / 2 := min_le_left _ _
    have hc_le_B : c ≤ B := min_le_right _ _
    have hR' : 0 ≤ R - c := by linarith
    rw [excessSum, excessSum_eq_max_sub hB L (R - allocSeq R B 0) hR']
    change max 0 (c - (2 : ℝ) ^ L) + max 0 (R - c - 1 - capSum B L) =
      max 0 (R - 1 - capSum B (L + 1))
    have hcap_succ : capSum B (L + 1) = capSum B L + min B ((2 : ℝ) ^ L) := by
      rw [capSum, Finset.sum_range_succ, ← capSum]
    rw [hcap_succ]
    set T := capSum B L
    set p := (2 : ℝ) ^ L
    set u := min B p
    have hu_le_B : u ≤ B := min_le_left _ _
    have hu_le_p : u ≤ p := min_le_right _ _
    have hu_le_T : u ≤ 1 + T := min_le_one_add_capSum hB L
    have hT_le_p : 1 + T ≤ p := capSum_le_pow_sub_one B L
    by_cases hreg : 1 + T + u ≤ R
    · have hu_half : u ≤ R / 2 := by linarith
      by_cases hBp : B ≤ p
      · have huB : u = B := min_eq_left hBp
        have hcB : c = B := by rw [hc_def]; exact min_eq_right (by linarith)
        have h1 : max 0 (c - p) = 0 := max_eq_left (by linarith)
        have h2 : max 0 (R - c - 1 - T) = R - c - 1 - T := max_eq_right (by linarith)
        have h3 : max 0 (R - 1 - (T + u)) = R - 1 - (T + u) := max_eq_right (by linarith)
        rw [h1, h2, h3, hcB, huB]
        ring
      · push Not at hBp
        have hup : u = p := min_eq_right hBp.le
        have hTp : 1 + T = p := capSum_eq_pow_sub_one_of_lt hBp
        have hp_half : p ≤ R / 2 := by linarith
        have hpc : p ≤ c := by rw [hc_def]; exact le_min hp_half hBp.le
        have h1 : max 0 (c - p) = c - p := max_eq_right (by linarith)
        have hRc_nonneg : 0 ≤ R - c - 1 - T := by
          rcases le_total (R / 2) B with hRB | hBR
          · have hcR : c = R / 2 := by rw [hc_def]; exact min_eq_left hRB
            linarith
          · have hcB : c = B := by rw [hc_def]; exact min_eq_right hBR
            linarith
        have h2 : max 0 (R - c - 1 - T) = R - c - 1 - T := max_eq_right hRc_nonneg
        have h3 : max 0 (R - 1 - (T + u)) = R - 1 - (T + u) := max_eq_right (by linarith)
        rw [h1, h2, h3, hup]
        ring
    · push Not at hreg
      have hc_le_p : c ≤ p := by linarith
      have h1 : max 0 (c - p) = 0 := max_eq_left (by linarith)
      have hRc_nonpos : R - c - 1 - T ≤ 0 := by
        rcases le_total (R / 2) B with hRB | hBR
        · have hcR : c = R / 2 := by rw [hc_def]; exact min_eq_left hRB
          linarith
        · have hcB : c = B := by rw [hc_def]; exact min_eq_right hBR
          linarith
      have h2 : max 0 (R - c - 1 - T) = 0 := max_eq_left hRc_nonpos
      have h3 : max 0 (R - 1 - (T + u)) = 0 := max_eq_left (by linarith)
      rw [h1, h2, h3, add_zero]

private lemma optRem_eq_remSeq (M : ℕ) (B : ℝ) (j : ℕ) :
    optRem M B j = remSeq (M : ℝ) B j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [optRem_succ, remSeq, ih]

private lemma optSeq_eq_allocSeq (M : ℕ) (B : ℝ) (j : ℕ) :
    optSeq M B j = allocSeq (M : ℝ) B j := by
  rw [optSeq_def, allocSeq, optRem_eq_remSeq]

/-- Closed-form characterization of `peakDistortionFormula`: for any $M, L \in \mathbb{N}$ and
$B_{\mathrm{peak}} \ge 0$,
$$D(B_{\mathrm{peak}}) = \frac{2}{M} \max\left(0, M - 1 - \sum_{r=0}^{L-1}
\min(B_{\mathrm{peak}}, 2^r)\right).$$ -/
theorem peakDistortionFormula_eq_closedForm (M L : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    peakDistortionFormula M L B =
      (2 / (M : ℝ)) * max 0 ((M : ℝ) - 1 - ∑ r ∈ Finset.range L, min B ((2 : ℝ) ^ r)) := by
  rw [peakDistortionFormula_def]
  have hsum_div :
      (∑ j : Fin L, 2 * max 0 (optSeq M B j.1 - (2 : ℝ) ^ (L - 1 - j.1)) / (M : ℝ)) +
        2 * max 0 ((M : ℝ) - (∑ j : Fin L, optSeq M B j.1) - 1) / (M : ℝ) =
      (2 / (M : ℝ)) *
        ((∑ j : Fin L, max 0 (optSeq M B j.1 - (2 : ℝ) ^ (L - 1 - j.1))) +
          max 0 ((M : ℝ) - (∑ j : Fin L, optSeq M B j.1) - 1)) := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hsum_div]
  have hex :
      (∑ j : Fin L, max 0 (optSeq M B j.1 - (2 : ℝ) ^ (L - 1 - j.1))) +
        max 0 ((M : ℝ) - (∑ j : Fin L, optSeq M B j.1) - 1) =
      excessSum (M : ℝ) B L := by
    rw [excessSum_eq (M : ℝ) B L]
    simp_rw [optSeq_eq_allocSeq]
  rw [hex, excessSum_eq_max_sub hB L (M : ℝ) (Nat.cast_nonneg M), capSum]

/-! ### Global Optimality of `optSeq` and Remark 1 -/

private lemma max_zero_sub_ge_sub_min {d B t : ℝ} (hd : d ≤ B) :
    d - min B t ≤ max 0 (d - t) := by
  rcases le_total B t with hBt | htB
  · rw [min_eq_left hBt]
    exact le_trans (sub_nonpos.mpr hd) (le_max_left 0 (d - t))
  · rw [min_eq_right htB]
    exact le_max_right 0 (d - t)

/-- Global optimality of `optSeq` over all sequences $\{c_j\}_{j=0}^{L-1}$ satisfying
$c_j \le B_{\mathrm{peak}}$: for any $d : \mathrm{Fin}\,L \to \mathbb{R}$ with $d_j \le B$,
`peakDistortionFormula M L B` is at most the objective evaluated at `d`. -/
theorem peakDistortionFormula_le_of_le (M L : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (d : Fin L → ℝ) (hd : ∀ j : Fin L, d j ≤ B) :
    peakDistortionFormula M L B ≤
      (∑ j : Fin L, 2 * max 0 (d j - (2 : ℝ) ^ (L - 1 - j.1)) / (M : ℝ)) +
        2 * max 0 ((M : ℝ) - (∑ j : Fin L, d j) - 1) / (M : ℝ) := by
  rw [peakDistortionFormula_eq_closedForm M L hB]
  have hrhs :
      (∑ j : Fin L, 2 * max 0 (d j - (2 : ℝ) ^ (L - 1 - j.1)) / (M : ℝ)) +
        2 * max 0 ((M : ℝ) - (∑ j : Fin L, d j) - 1) / (M : ℝ) =
      (2 / (M : ℝ)) *
        ((∑ j : Fin L, max 0 (d j - (2 : ℝ) ^ (L - 1 - j.1))) +
          max 0 ((M : ℝ) - (∑ j : Fin L, d j) - 1)) := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [max_le_iff]
  refine ⟨?_, ?_⟩
  · exact add_nonneg
      (Finset.sum_nonneg fun j _ ↦ le_max_left _ _)
      (le_max_left _ _)
  · have hsum_term :
        (∑ j : Fin L, (d j - min B ((2 : ℝ) ^ (L - 1 - j.1)))) ≤
        ∑ j : Fin L, max 0 (d j - (2 : ℝ) ^ (L - 1 - j.1)) :=
      Finset.sum_le_sum fun j _ ↦ max_zero_sub_ge_sub_min (hd j)
    have hrem_term :
        (M : ℝ) - (∑ j : Fin L, d j) - 1 ≤
        max 0 ((M : ℝ) - (∑ j : Fin L, d j) - 1) :=
      le_max_right _ _
    have hpow_rev :
        (∑ j : Fin L, min B ((2 : ℝ) ^ (L - 1 - j.1))) =
        ∑ r ∈ Finset.range L, min B ((2 : ℝ) ^ r) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ min B ((2 : ℝ) ^ r)),
        ← Equiv.sum_comp Fin.revPerm (fun r : Fin L ↦ min B ((2 : ℝ) ^ r.1))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hexp : L - 1 - j.1 = L - (j.1 + 1) := by omega
      rw [hexp]
    have hcomb :
        (M : ℝ) - 1 - (∑ j : Fin L, min B ((2 : ℝ) ^ (L - 1 - j.1))) =
        (∑ j : Fin L, (d j - min B ((2 : ℝ) ^ (L - 1 - j.1)))) +
          ((M : ℝ) - (∑ j : Fin L, d j) - 1) := by
      rw [Finset.sum_sub_distrib]
      ring
    linarith

/-- **Remark 1 (Non-uniqueness for $L = 1$)**: When $L = 1$, $M > 1$, and $B > 1$, any choice
$c_0 \in [1, \min(B, M - 1)]$ achieves the minimum distortion `peakDistortionFormula M 1 B`
(and equals $\frac{2(M - 2)}{M}$). -/
theorem remark1_optimal_interval {M : ℕ} (hM : 1 < M) {B : ℝ} (hB : 1 < B)
    {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ min B ((M : ℝ) - 1)) :
    (2 * max 0 (c - 1) / (M : ℝ) + 2 * max 0 ((M : ℝ) - c - 1) / (M : ℝ)) =
      peakDistortionFormula M 1 B ∧
      peakDistortionFormula M 1 B = 2 * ((M : ℝ) - 2) / (M : ℝ) := by
  have hB_nonneg : 0 ≤ B := by linarith
  have hcB : c ≤ B := le_trans hc2 (min_le_left _ _)
  have hcM : c ≤ (M : ℝ) - 1 := le_trans hc2 (min_le_right _ _)
  have h1 : max 0 (c - 1) = c - 1 := max_eq_right (by linarith)
  have h2 : max 0 ((M : ℝ) - c - 1) = (M : ℝ) - c - 1 := max_eq_right (by linarith)
  have hclosed : peakDistortionFormula M 1 B = 2 * ((M : ℝ) - 2) / (M : ℝ) := by
    rw [peakDistortionFormula_eq_closedForm M 1 hB_nonneg]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero]
    rw [min_eq_right hB.le]
    have hM2 : (0 : ℝ) ≤ (M : ℝ) - 1 - 1 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    rw [max_eq_right hM2]
    ring
  refine ⟨?_, hclosed⟩
  rw [h1, h2, hclosed]
  ring

end Papers.arxiv_2305_00544
