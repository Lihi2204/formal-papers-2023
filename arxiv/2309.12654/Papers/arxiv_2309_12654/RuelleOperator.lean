module

/- Source paper attribution (adapted work):
   Adapted from: Gabriela Ileana Sebe, Dan Lascu, and Bilel Selmi,
   "On the Extreme Value Behavior of vartheta-Expansions" (preprint TeX:
   "Some extreme value theory for theta-expansions", G. I. Sebe and D. Lascu),
   arXiv:2309.12654, https://arxiv.org/abs/2309.12654.
   Copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2309_12654.RuelleBase

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

/-!
# Transfer-Weight Tail Estimate and Contraction of the $\theta$-Ruelle Operator (Lemma 4.2a)

This module completes the formalization of Lemma 4.2a (`lema4.2a`, equation `(4.01)`) from
`main.tex` on top of `Papers.arxiv-2309.12654.RuelleBase`:

1. **Full-sum transfer-weight tail estimate (`tsum_thetaTransferWeight_div_sq_le`)**: proves
   $\sum_{i \ge m} \frac{P_{\theta, i}(x)}{(x + \theta i)^2} \le
   m^2 \sum_{i \ge m} \frac{1}{i^3(i+1)}$
   for all $1 \le m$ and $x \in [0, \theta]$ (a full-sum inequality that fails termwise for
   large $i$ when $x > 0$).
2. **Abel summation and single-step contraction (`thetaRuelleAux_thetaRuelleOp_derivWithin_le`)**:
   differentiates $g_1(x) = \sum_{i \ge m} P_{\theta, i}(x) g(u_{\theta, i}(x))$ on $[0, \theta]$,
   applies Abel summation to $A_i(x) = (\theta^2 i - 1)/(x + \theta i)^2$ ($A_m(x) = 0$), and bounds
   increments by the mean value theorem on $g$.
3. **Exponential contraction (`thetaRuelle_contraction`, `thetaRuelle_contraction_of_boundary`)**:
   proves $\|g'_{\theta, n}\|_\infty \le q_\theta^n \|g'_{\theta, 0}\|_\infty$ for all
   $n \in \mathbb{N}$ together with a non-vacuous witness
   (`exists_thetaRuelle_contraction_witness`).

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `tsum_thetaTransferWeight_div_sq_le`
- `thetaRuelleAux_thetaRuelleOp_derivWithin_le`
- `sSup_abs_derivWithin_thetaRuelleAux_thetaRuelleOp_le`
- `thetaRuelle_contraction`,
  `thetaRuelle_contraction_apply`,
  `thetaRuelle_contraction_of_boundary`,
  `exists_thetaRuelle_contraction_witness`.

## Source correspondence

- Source preprint (`main.tex`, Section 4):
  - Lemma 4.2a (`lema4.2a`, equations `(4.001)`, `(4.01)`, `(4.02)`, and line 514):
    `tsum_thetaTransferWeight_div_sq_le`,
    `thetaRuelleAux_thetaRuelleOp_derivWithin_le`,
    `thetaRuelle_contraction`,
    `thetaRuelle_contraction_of_boundary`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. Full-Sum Transfer-Weight Tail Estimate -/

section TransferWeightBound

private lemma sub_le_inv_cube_mul_succ (i : ℕ) (hi : 1 ≤ i) :
    (1 / 3 : ℝ) * (1 / (i : ℝ) ^ 3 - 1 / ((i + 1 : ℕ) : ℝ) ^ 3) ≤
      1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) := by
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi; push_cast
  have hdiff : 1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) -
      (1 / 3 : ℝ) * (1 / (i : ℝ) ^ 3 - 1 / ((i : ℝ) + 1) ^ 3) =
      (3 * (i : ℝ) + 2) / (3 * (i : ℝ) ^ 3 * ((i : ℝ) + 1) ^ 3) := by
    field_simp [hi0.ne', show (i : ℝ) + 1 ≠ 0 by linarith]; ring
  rw [← sub_nonneg, hdiff]; positivity

private noncomputable def deltaTerm (m i : ℕ) (y : ℝ) : ℝ :=
  1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) -
    (1 + y / (m : ℝ)) / (((i : ℝ) + y) ^ 3 * ((i : ℝ) + y + 1))

private lemma deltaTerm_num_eq (m i : ℕ) (hm : 1 ≤ m) (hi : 1 ≤ i) (y : ℝ) (hy : 0 ≤ y) :
    deltaTerm m i y =
      (y * ((i : ℝ) ^ 2 / (m : ℝ) * ((4 * (m : ℝ) - (i : ℝ) - 1) * (i : ℝ) + 3 * (m : ℝ))) +
        y ^ 2 * (6 * (i : ℝ) ^ 2 + 3 * (i : ℝ)) + y ^ 3 * (4 * (i : ℝ) + 1) + y ^ 4) /
        ((i : ℝ) ^ 3 * ((i : ℝ) + 1) * (((i : ℝ) + y) ^ 3 * ((i : ℝ) + y + 1))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hiy : (0 : ℝ) < (i : ℝ) + y := by linarith
  rw [deltaTerm]; field_simp [hm0, hi0.ne', hiy.ne']; ring

private lemma deltaTerm_nonneg_of_le_three_mul {m i : ℕ} (hm : 1 ≤ m) (hi1 : 1 ≤ i)
    (hi3 : i ≤ 3 * m) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ deltaTerm m i y := by
  rw [deltaTerm_num_eq m i hm hi1 y hy]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
  have hi3' : (i : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hi3
  have h1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hcoef : 0 ≤ (4 * (m : ℝ) - (i : ℝ) - 1) * (i : ℝ) + 3 * (m : ℝ) := by
    nlinarith [mul_pos hm_pos hi_pos]
  positivity

private lemma deltaTerm_ge_on_mid {m i : ℕ} (hm : 2 ≤ m) (him : m ≤ i) (hi2m : i ≤ 2 * m)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y / (9 * (m : ℝ)) * (1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1))) ≤ deltaTerm m i y := by
  have hm1 : 1 ≤ m := by omega
  have hi1 : 1 ≤ i := by omega
  rw [deltaTerm_num_eq m i hm1 hi1 y hy0]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
  have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi_r : (m : ℝ) ≤ i := by exact_mod_cast him
  have hi2_r : (i : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hi2m
  have h2_r : (2 : ℝ) ≤ i := by linarith
  have hcoef : (i : ℝ) * ((i : ℝ) + 1) ≤
      2 * ((4 * (m : ℝ) - (i : ℝ) - 1) * (i : ℝ) + 3 * (m : ℝ)) := by nlinarith
  have hnum : y / (2 * (m : ℝ)) * ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) ≤
      y * ((i : ℝ) ^ 2 / (m : ℝ) * ((4 * (m : ℝ) - (i : ℝ) - 1) * (i : ℝ) + 3 * (m : ℝ))) +
        y ^ 2 * (6 * (i : ℝ) ^ 2 + 3 * (i : ℝ)) + y ^ 3 * (4 * (i : ℝ) + 1) + y ^ 4 := by
    have h2 : y * ((i : ℝ) ^ 2 / (m : ℝ) * ((i : ℝ) * ((i : ℝ) + 1) / 2)) ≤
        y * ((i : ℝ) ^ 2 / (m : ℝ) * ((4 * (m : ℝ) - (i : ℝ) - 1) * (i : ℝ) + 3 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hy0
    have heq : y / (2 * (m : ℝ)) * ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) =
        y * ((i : ℝ) ^ 2 / (m : ℝ) * ((i : ℝ) * ((i : ℝ) + 1) / 2)) := by ring
    linarith [heq, h2, show 0 ≤ y ^ 2 * (6 * (i : ℝ) ^ 2 + 3 * (i : ℝ)) +
      y ^ 3 * (4 * (i : ℝ) + 1) + y ^ 4 by positivity]
  have hden : ((i : ℝ) + y) ^ 3 * ((i : ℝ) + y + 1) ≤ 9 / 2 * ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) := by
    have hprod := mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith : (i : ℝ) + y ≤ 3 / 2 * (i : ℝ)) 3)
      (by linarith : (i : ℝ) + y + 1 ≤ 4 / 3 * ((i : ℝ) + 1)) (by positivity) (by positivity)
    linarith [show (3 / 2 * (i : ℝ)) ^ 3 * (4 / 3 * ((i : ℝ) + 1)) =
      9 / 2 * ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) by ring]
  rw [le_div_iff₀ (by positivity)]
  calc y / (9 * (m : ℝ)) * (1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1))) *
        ((i : ℝ) ^ 3 * ((i : ℝ) + 1) * (((i : ℝ) + y) ^ 3 * ((i : ℝ) + y + 1)))
        = y / (9 * (m : ℝ)) * (((i : ℝ) + y) ^ 3 * ((i : ℝ) + y + 1)) := by field_simp [hi_pos.ne']
    _ ≤ y / (9 * (m : ℝ)) * (9 / 2 * ((i : ℝ) ^ 3 * ((i : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
    _ = y / (2 * (m : ℝ)) * ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) := by field_simp [hm_pos.ne']
    _ ≤ _ := hnum

private lemma deltaTerm_ge_neg_tail {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) {y : ℝ} (hy : 0 ≤ y) :
    -(y / (m : ℝ)) * (1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1))) ≤ deltaTerm m i y := by
  rw [deltaTerm]
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (i : ℝ) ^ 3 * ((i : ℝ) + 1) ≤ ((i : ℝ) + y) ^ 3 * ((i : ℝ) + y + 1) :=
    mul_le_mul (pow_le_pow_left₀ hi_pos.le (by linarith) 3) (by linarith) (by positivity)
      (by positivity)
  have hfrac := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1 + y / (m : ℝ)) (by positivity) hden
  linarith [show 1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) -
      (1 + y / (m : ℝ)) / ((i : ℝ) ^ 3 * ((i : ℝ) + 1)) =
      -(y / (m : ℝ)) * (1 / ((i : ℝ) ^ 3 * ((i : ℝ) + 1))) by ring]

private lemma summable_thetaTransferWeight_div_sq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      thetaTransferWeight m (m + k) x / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) := by
  have hθ := thetaParam_pos hm
  refine Summable.of_nonneg_of_le (fun k ↦ by
    have := thetaTransferWeight_pos hm (by omega : 1 ≤ m + k) hx0; positivity) (fun k ↦ ?_)
    (Summable.mul_left ((thetaParam m * x + 1) * (thetaParam m) ^ (-4 : ℤ))
      (summable_inv_cube_mul_succ hm))
  rw [thetaTransferWeight_def]
  have h1 := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hx0 :
    thetaParam m * ((m + k : ℕ) : ℝ) ≤ x + thetaParam m * ((m + k : ℕ) : ℝ)) 3
  have h2 : thetaParam m * ((m + k + 1 : ℕ) : ℝ) ≤ x + thetaParam m * ((m + k + 1 : ℕ) : ℝ) :=
    le_add_of_nonneg_left hx0
  have hden : (thetaParam m) ^ 4 * (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ)) ≤
      (x + thetaParam m * ((m + k : ℕ) : ℝ)) * (x + thetaParam m * ((m + k + 1 : ℕ) : ℝ)) *
        (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2 := by
    calc (thetaParam m) ^ 4 * (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ))
        = (thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3 * (thetaParam m * ((m + k + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3 * (x + thetaParam m * ((m + k + 1 : ℕ) : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  calc (thetaParam m * x + 1) / ((x + thetaParam m * ((m + k : ℕ) : ℝ)) *
        (x + thetaParam m * ((m + k + 1 : ℕ) : ℝ))) /
        (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2
        = (thetaParam m * x + 1) / ((x + thetaParam m * ((m + k : ℕ) : ℝ)) *
            (x + thetaParam m * ((m + k + 1 : ℕ) : ℝ)) *
            (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) := by rw [div_div]
    _ ≤ (thetaParam m * x + 1) /
          ((thetaParam m) ^ 4 * (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by
        rw [zpow_neg]
        have hθ0 := thetaParam_ne_zero hm
        field_simp [hθ0]

private lemma thetaTransferWeight_div_sq_eq_scaled {m i : ℕ} (hm : 1 ≤ m) {x : ℝ} :
    thetaTransferWeight m i x / (x + thetaParam m * (i : ℝ)) ^ 2 =
      (m : ℝ) ^ 2 * ((1 + (x / thetaParam m) / (m : ℝ)) /
        (((i : ℝ) + x / thetaParam m) ^ 3 * ((i : ℝ) + x / thetaParam m + 1))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow4 : (thetaParam m) ^ 4 = 1 / (m : ℝ) ^ 2 := by
    calc (thetaParam m) ^ 4 = ((thetaParam m) ^ 2) ^ 2 := by ring
      _ = 1 / (m : ℝ) ^ 2 := by rw [thetaParam_sq m]; ring
  rw [thetaTransferWeight_def]
  conv_lhs => rw [← mul_div_cancel₀ x (thetaParam_ne_zero hm)]
  push_cast
  have hnum : thetaParam m * (thetaParam m * (x / thetaParam m)) + 1 =
      1 + (x / thetaParam m) / (m : ℝ) := by
    calc thetaParam m * (thetaParam m * (x / thetaParam m)) + 1
        = (thetaParam m) ^ 2 * (x / thetaParam m) + 1 := by ring
      _ = 1 + (x / thetaParam m) / (m : ℝ) := by rw [thetaParam_sq m]; ring
  have hden : (thetaParam m * (x / thetaParam m) + thetaParam m * (i : ℝ)) *
      (thetaParam m * (x / thetaParam m) + thetaParam m * ((i : ℝ) + 1)) *
      (thetaParam m * (x / thetaParam m) + thetaParam m * (i : ℝ)) ^ 2 =
      (thetaParam m) ^ 4 * (((i : ℝ) + x / thetaParam m) ^ 3 *
        ((i : ℝ) + x / thetaParam m + 1)) := by ring
  rw [div_div, hnum, hden, hpow4]; field_simp [hm0]

/-- Sum inequality in the proof of Lemma 4.2a (line 514): for `1 ≤ m` and `x ∈ [0, thetaParam m]`,
`∑_{i ≥ m} P_{\theta, i}(x) / (x + \theta i)^2 ≤ m^2 ∑_{i ≥ m} 1 / (i^3(i + 1))`. -/
theorem tsum_thetaTransferWeight_div_sq_le {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (thetaParam m)) :
    (∑' k : ℕ, thetaTransferWeight m (m + k) x / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) ≤
      (m : ℝ) ^ 2 * ∑' k : ℕ, 1 / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ)) := by
  have hθ := thetaParam_pos hm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let y : ℝ := x / thetaParam m
  have hy0 : 0 ≤ y := div_nonneg hx.1 hθ.le
  have hy1 : y ≤ 1 := (div_le_one hθ).mpr hx.2
  have hs_ref := summable_inv_cube_mul_succ hm
  have hs_lhs : Summable (fun k : ℕ ↦
      (1 + y / (m : ℝ)) / ((((m + k : ℕ) : ℝ) + y) ^ 3 * (((m + k : ℕ) : ℝ) + y + 1))) := by
    refine (Summable.mul_left ((m : ℝ) ^ 2)⁻¹
      (summable_thetaTransferWeight_div_sq hm hx.1)).congr fun k ↦ ?_
    dsimp only [y]
    rw [thetaTransferWeight_div_sq_eq_scaled hm (i := m + k), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hm_pos.ne'), one_mul]
  have hs_delta : Summable (fun k : ℕ ↦ deltaTerm m (m + k) y) := by
    simpa only [deltaTerm, Nat.cast_add, Nat.cast_one, add_assoc] using hs_ref.sub hs_lhs
  have hrewrite : (∑' k : ℕ,
      thetaTransferWeight m (m + k) x / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) =
      (m : ℝ) ^ 2 * ∑' k : ℕ,
        (1 + y / (m : ℝ)) / ((((m + k : ℕ) : ℝ) + y) ^ 3 * (((m + k : ℕ) : ℝ) + y + 1)) := by
    rw [← tsum_mul_left]; congr 1; ext k; exact thetaTransferWeight_div_sq_eq_scaled hm (i := m + k)
  rw [hrewrite]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  suffices hdelta : 0 ≤ ∑' k : ℕ, deltaTerm m (m + k) y by
    have hsub : ∑' k : ℕ, deltaTerm m (m + k) y =
        (∑' k : ℕ, 1 / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ))) -
          ∑' k : ℕ, (1 + y / (m : ℝ)) /
            ((((m + k : ℕ) : ℝ) + y) ^ 3 * (((m + k : ℕ) : ℝ) + y + 1)) := by
      simpa only [deltaTerm, Nat.cast_add, Nat.cast_one, add_assoc] using hs_ref.tsum_sub hs_lhs
    linarith
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [← hs_delta.sum_add_tsum_nat_add 3]
    have h0 : 5 / 24 * y ≤ deltaTerm 1 1 y := by
      rw [deltaTerm]; push_cast
      have hy_pos : 0 < 1 + y := by linarith
      have hcalc : (1 : ℝ) / (1 ^ 3 * (1 + 1)) - (1 + y / 1) / ((1 + y) ^ 3 * (1 + y + 1)) =
          y * (5 + 4 * y + y ^ 2) / (2 * (1 + y) ^ 2 * (2 + y)) := by
        field_simp [hy_pos.ne']; ring
      have hy2 : y ^ 2 ≤ 1 := by nlinarith
      have hy3 : y ^ 3 ≤ 1 := by nlinarith
      have hpoly : 5 * (2 * (1 + y) ^ 2 * (2 + y)) ≤ 24 * (5 + 4 * y + y ^ 2) := by nlinarith
      rw [hcalc, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hpoly hy0]
    have h1 : 0 ≤ deltaTerm 1 2 y :=
      deltaTerm_nonneg_of_le_three_mul le_rfl (by norm_num) (by norm_num) hy0
    have h2 : 0 ≤ deltaTerm 1 3 y :=
      deltaTerm_nonneg_of_le_three_mul le_rfl (by norm_num) (by norm_num) hy0
    have hfin : 5 / 24 * y ≤ ∑ k ∈ Finset.range 3, deltaTerm 1 (1 + k) y := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; linarith
    have htail : -(y / 81) ≤ ∑' k : ℕ, deltaTerm 1 (1 + (k + 3)) y := by
      have hs_t := (Summable.mul_left y (summable_inv_cube_mul_succ (a := 4) (by norm_num))).neg
      have htsum := hs_t.tsum_le_tsum (fun k ↦ by
        have hstep := deltaTerm_ge_neg_tail (m := 1) (i := 4 + k) le_rfl (by omega) hy0
        simpa only [Nat.cast_one, div_one, show 1 + (k + 3) = 4 + k by omega, neg_mul, mul_assoc,
          show ((4 + k : ℕ) : ℝ) + 1 = ((4 + k + 1 : ℕ) : ℝ) by push_cast; ring] using hstep)
        ((summable_nat_add_iff 3).mpr hs_delta)
      rw [tsum_neg, tsum_mul_left] at htsum
      have h81 : ∑' k : ℕ, 1 / (((4 + k : ℕ) : ℝ) ^ 3 * ((4 + k + 1 : ℕ) : ℝ)) ≤ 1 / 81 := by
        simpa only [show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num] using
          (tsum_inv_cube_mul_succ_tail_le (a := 4) (by norm_num)).trans_eq (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left h81 hy0]
    linarith
  · rw [← hs_delta.sum_add_tsum_nat_add (2 * m + 1), show 2 * m + 1 = (m + 1) + m by omega,
      Finset.sum_range_add]
    have hmid1 : 7 * y / (216 * (m : ℝ) ^ 4) ≤
        ∑ k ∈ Finset.range (m + 1), deltaTerm m (m + k) y := by
      have hsum := Finset.sum_le_sum (f := fun k ↦
          y / (9 * (m : ℝ)) * (1 / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ))))
        (g := fun k ↦ deltaTerm m (m + k) y) fun k hk ↦ by
        have hstep := deltaTerm_ge_on_mid (by omega : 2 ≤ m) (by omega : m ≤ m + k)
          (by have hk' : k < m + 1 := Finset.mem_range.mp hk; omega) hy0 hy1
        rwa [show ((m + k : ℕ) : ℝ) + 1 = ((m + k + 1 : ℕ) : ℝ) by push_cast; ring] at hstep
      rw [← Finset.mul_sum] at hsum
      have htele : ∑ k ∈ Finset.range (m + 1),
          (1 / ((m + k : ℕ) : ℝ) ^ 3 - 1 / ((m + k + 1 : ℕ) : ℝ) ^ 3) =
          1 / (m : ℝ) ^ 3 - 1 / ((2 * m + 1 : ℕ) : ℝ) ^ 3 := by
        simpa only [Nat.add_zero, show m + (m + 1) = 2 * m + 1 by omega,
          show ∀ k : ℕ, m + (k + 1) = m + k + 1 by intro k; omega] using
          Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((m + k : ℕ) : ℝ) ^ 3) (m + 1)
      have hsub := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (m + 1)) ↦ by
        have hstep := sub_le_inv_cube_mul_succ (m + k) (by omega)
        rwa [show ((m + k : ℕ) : ℝ) + 1 = ((m + k + 1 : ℕ) : ℝ) by push_cast; ring] at hstep
      rw [← Finset.mul_sum, htele] at hsub
      have h2m : (2 * (m : ℝ)) ^ 3 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 3 := by
        gcongr; exact_mod_cast (by omega : 2 * m ≤ 2 * m + 1)
      have hinv : 1 / ((2 * m + 1 : ℕ) : ℝ) ^ 3 ≤ 1 / (8 * (m : ℝ) ^ 3) :=
        (one_div_le_one_div_of_le (by positivity) h2m).trans_eq (by ring)
      have hge : 7 / (24 * (m : ℝ) ^ 3) ≤
          ∑ k ∈ Finset.range (m + 1), 1 / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ)) := by
        linarith [show (1 / 3 : ℝ) * (1 / (m : ℝ) ^ 3 - 1 / (8 * (m : ℝ) ^ 3)) =
          7 / (24 * (m : ℝ) ^ 3) by ring]
      calc 7 * y / (216 * (m : ℝ) ^ 4) = y / (9 * (m : ℝ)) * (7 / (24 * (m : ℝ) ^ 3)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hge (by positivity)).trans hsum
    have hmid2 : 0 ≤ ∑ k ∈ Finset.range m, deltaTerm m (m + (k + (m + 1))) y :=
      Finset.sum_nonneg fun k hk ↦ deltaTerm_nonneg_of_le_three_mul (by omega) (by omega)
        (by have := Finset.mem_range.mp hk; omega) hy0
    have htail : -(y / (81 * (m : ℝ) ^ 4)) ≤
        ∑' k : ℕ, deltaTerm m (m + (k + (m + 1 + m))) y := by
      have hs_t := (Summable.mul_left (y / (m : ℝ))
        (summable_inv_cube_mul_succ (a := 3 * m + 1) (by omega))).neg
      have htsum := hs_t.tsum_le_tsum (fun k ↦ by
        have hstep := deltaTerm_ge_neg_tail (m := m) (i := 3 * m + 1 + k) (by omega) (by omega) hy0
        simpa only [show m + (k + (m + 1 + m)) = 3 * m + 1 + k by omega, neg_mul, mul_assoc,
          show ((3 * m + 1 + k : ℕ) : ℝ) + 1 = ((3 * m + 1 + k + 1 : ℕ) : ℝ) by
            push_cast; ring] using hstep) ((summable_nat_add_iff (m + 1 + m)).mpr hs_delta)
      rw [tsum_neg, tsum_mul_left] at htsum
      have h81 : ∑' k : ℕ, 1 / (((3 * m + 1 + k : ℕ) : ℝ) ^ 3 * ((3 * m + 1 + k + 1 : ℕ) : ℝ)) ≤
          1 / (81 * (m : ℝ) ^ 3) := by
        refine (tsum_inv_cube_mul_succ_tail_le (a := 3 * m + 1) (by omega)).trans_eq ?_
        rw [show 3 * m + 1 - 1 = 3 * m by omega, Nat.cast_mul, Nat.cast_ofNat]; ring
      have hmul81 := mul_le_mul_of_nonneg_left h81 (show 0 ≤ y / (m : ℝ) by positivity)
      rw [show y / (m : ℝ) * (1 / (81 * (m : ℝ) ^ 3)) = y / (81 * (m : ℝ) ^ 4) by ring] at hmul81
      linarith
    have hdiff : 0 ≤ 7 * y / (216 * (m : ℝ) ^ 4) - y / (81 * (m : ℝ) ^ 4) := by
      rw [show 7 * y / (216 * (m : ℝ) ^ 4) - y / (81 * (m : ℝ) ^ 4) =
        13 * y / (648 * (m : ℝ) ^ 4) by ring]; positivity
    have hmid2' : ∑ k ∈ Finset.range m, deltaTerm m (m + (m + 1 + k)) y =
        ∑ k ∈ Finset.range m, deltaTerm m (m + (k + (m + 1))) y :=
      Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k (m + 1)]
    change 0 ≤ ∑ k ∈ Finset.range (m + 1), deltaTerm m (m + k) y +
      ∑ k ∈ Finset.range m, deltaTerm m (m + (m + 1 + k)) y +
      ∑' k : ℕ, deltaTerm m (m + (k + (m + 1 + m))) y
    rw [hmid2']; linarith

end TransferWeightBound

/-! ### 2. Abel Summation and $C^2$ Contraction (Lemma 4.2a) -/

section RuelleContraction

private noncomputable def abelWeight (m i : ℕ) (x : ℝ) : ℝ :=
  ((thetaParam m) ^ 2 * (i : ℝ) - 1) / (x + thetaParam m * (i : ℝ)) ^ 2

private lemma abelWeight_base {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : abelWeight m m x = 0 := by
  rw [abelWeight, mul_comm ((thetaParam m) ^ 2) (m : ℝ), natCast_mul_thetaParam_sq hm, sub_self,
    zero_div]

private lemma abel_partial_sum {a b : ℕ → ℝ} (ha0 : a 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (a k - a (k + 1)) * b k =
      (∑ k ∈ Finset.range N, a (k + 1) * (b (k + 1) - b k)) - a (N + 1) * b N := by
  induction N with
  | zero => simp [ha0]
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private lemma abelWeight_diff_split (y θ d : ℝ) (h1 : y + θ * d ≠ 0)
    (h2 : y + θ * (d + 1) ≠ 0) :
    (θ ^ 2 * d - 1) / (y + θ * d) ^ 2 - (θ ^ 2 * (d + 1) - 1) / (y + θ * (d + 1)) ^ 2 =
      (θ ^ 2 * d - 1) * (θ * (1 / (y + θ * d) + 1 / (y + θ * (d + 1))) *
        (1 / ((y + θ * d) * (y + θ * (d + 1))))) - θ ^ 2 / (y + θ * (d + 1)) ^ 2 := by
  field_simp [h1, h2]; ring

private lemma summable_inv_succ_sq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    Nat.succ_injective
  simpa only [Function.comp_def, Nat.succ_eq_add_one] using hs

private lemma abs_thetaTransferWeight_deriv_le {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : y ∈ Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m)) (k : ℕ) :
    |(thetaParam m)⁻¹ * (abelWeight m (m + k) y - abelWeight m (m + k + 1) y)| ≤
      (4 * (thetaParam m)⁻¹ +
        ((thetaParam m) ^ 2 * (m : ℝ) + 1) * (thetaParam m)⁻¹ * (16 / (thetaParam m) ^ 2)) *
        (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hθ := thetaParam_pos hm
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hlow1 := (inv_shift_bounds hm hy k).1
  have hd1 : ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have hlow2 : thetaParam m / 2 * ((k + 1 : ℕ) : ℝ) ≤ y + thetaParam m * ((m + k + 1 : ℕ) : ℝ) :=
    hlow1.trans (by rw [hd1, mul_add, mul_one]; linarith)
  have hden1 : 0 < y + thetaParam m * ((m + k : ℕ) : ℝ) := by
    linarith [hlow1, mul_pos (half_pos hθ) hk_pos]
  have hden2 : 0 < y + thetaParam m * ((m + k + 1 : ℕ) : ℝ) := by
    rw [hd1, mul_add, mul_one]; linarith [hden1, hθ]
  have hsplit : abelWeight m (m + k) y - abelWeight m (m + k + 1) y =
      ((thetaParam m) ^ 2 * ((m + k : ℕ) : ℝ) - 1) *
        (thetaParam m * (1 / (y + thetaParam m * ((m + k : ℕ) : ℝ)) +
          1 / (y + thetaParam m * (((m + k : ℕ) : ℝ) + 1))) *
          (1 / ((y + thetaParam m * ((m + k : ℕ) : ℝ)) *
            (y + thetaParam m * (((m + k : ℕ) : ℝ) + 1))))) -
        (thetaParam m) ^ 2 / (y + thetaParam m * (((m + k : ℕ) : ℝ) + 1)) ^ 2 := by
    simpa only [abelWeight, hd1] using
      abelWeight_diff_split y (thetaParam m) ((m + k : ℕ) : ℝ) hden1.ne' (hd1 ▸ hden2.ne')
  have hlow2' : thetaParam m / 2 * ((k + 1 : ℕ) : ℝ) ≤ y + thetaParam m * (((m + k : ℕ) : ℝ) + 1) :=
    hd1 ▸ hlow2
  have hden2' : 0 < y + thetaParam m * (((m + k : ℕ) : ℝ) + 1) := hd1 ▸ hden2
  have hsum_bd : |1 / (y + thetaParam m * ((m + k : ℕ) : ℝ)) +
      1 / (y + thetaParam m * (((m + k : ℕ) : ℝ) + 1))| ≤
      4 / thetaParam m * (1 / ((k + 1 : ℕ) : ℝ)) := by
    have hi1 := (one_div_le_one_div_of_le (by positivity) hlow1).trans_eq
      (by ring : 1 / (thetaParam m / 2 * ((k + 1 : ℕ) : ℝ)) =
        2 / thetaParam m * (1 / ((k + 1 : ℕ) : ℝ)))
    have hi2 := (one_div_le_one_div_of_le (by positivity) hlow2').trans_eq
      (by ring : 1 / (thetaParam m / 2 * ((k + 1 : ℕ) : ℝ)) =
        2 / thetaParam m * (1 / ((k + 1 : ℕ) : ℝ)))
    rw [abs_of_nonneg (by positivity)]
    have h4 : 2 / thetaParam m * (1 / ((k + 1 : ℕ) : ℝ)) +
        2 / thetaParam m * (1 / ((k + 1 : ℕ) : ℝ)) =
        4 / thetaParam m * (1 / ((k + 1 : ℕ) : ℝ)) := by ring
    linarith
  have hprod_bd : |1 / ((y + thetaParam m * ((m + k : ℕ) : ℝ)) *
      (y + thetaParam m * (((m + k : ℕ) : ℝ) + 1)))| ≤
      (2 / thetaParam m) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hlow1 hlow2' (by positivity) (by positivity))).trans_eq (by ring)
  have hnum_bd : |(thetaParam m) ^ 2 * ((m + k : ℕ) : ℝ) - 1| ≤
      ((thetaParam m) ^ 2 * (m : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) := by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hmk : ((m + k : ℕ) : ℝ) ≤ (m : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm, Nat.cast_nonneg (α := ℝ) k]
    calc |(thetaParam m) ^ 2 * ((m + k : ℕ) : ℝ) - 1|
        ≤ |(thetaParam m) ^ 2 * ((m + k : ℕ) : ℝ)| + |1| := abs_sub _ _
      _ = (thetaParam m) ^ 2 * ((m + k : ℕ) : ℝ) + 1 := by
          rw [abs_of_nonneg (by positivity), abs_one]
      _ ≤ (thetaParam m) ^ 2 * ((m : ℝ) * ((k + 1 : ℕ) : ℝ)) + 1 * ((k + 1 : ℕ) : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hmk (sq_nonneg _)) (by linarith)
      _ = _ := by ring
  have ht2 : |(thetaParam m) ^ 2 / (y + thetaParam m * (((m + k : ℕ) : ℝ) + 1)) ^ 2| ≤
      4 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_sq, div_eq_mul_one_div]
    have hinv := (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) hlow2' 2)).trans_eq
      (by ring : 1 / (thetaParam m / 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 =
        (4 / (thetaParam m) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2))
    exact (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)).trans_eq (by field_simp [hθ.ne'])
  have ht1 : |((thetaParam m) ^ 2 * ((m + k : ℕ) : ℝ) - 1) *
      (thetaParam m * (1 / (y + thetaParam m * ((m + k : ℕ) : ℝ)) +
        1 / (y + thetaParam m * (((m + k : ℕ) : ℝ) + 1))) *
        (1 / ((y + thetaParam m * ((m + k : ℕ) : ℝ)) *
          (y + thetaParam m * (((m + k : ℕ) : ℝ) + 1)))))| ≤
      ((thetaParam m) ^ 2 * (m : ℝ) + 1) * (16 / (thetaParam m) ^ 2) *
        (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hθ]
    calc _ ≤ (((thetaParam m) ^ 2 * (m : ℝ) + 1) * ((k + 1 : ℕ) : ℝ)) *
          (thetaParam m * (4 / thetaParam m * (1 / ((k + 1 : ℕ) : ℝ))) *
            ((2 / thetaParam m) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2))) :=
          mul_le_mul hnum_bd (mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd hθ.le) hprod_bd
            (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by field_simp [hθ.ne', hk_pos.ne']; ring
  rw [abs_mul, abs_of_pos (inv_pos.mpr hθ), hsplit]
  calc (thetaParam m)⁻¹ * |_ - _|
      ≤ (thetaParam m)⁻¹ * (|_ * _| + |thetaParam m ^ 2 / _|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hθ.le)
    _ ≤ (thetaParam m)⁻¹ * (((thetaParam m) ^ 2 * (m : ℝ) + 1) * (16 / (thetaParam m) ^ 2) *
          (1 / ((k + 1 : ℕ) : ℝ) ^ 2) + 4 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (inv_nonneg.mpr hθ.le)
    _ = _ := by ring

private lemma abs_thetaTransferWeight_div_sq_le {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : y ∈ Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m)) (k : ℕ) :
    |thetaTransferWeight m (m + k) y / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2| ≤
      (2 * thetaParam m ^ 2 + 1) * (2 / thetaParam m) ^ 4 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hθ := thetaParam_pos hm
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hlow1 := (inv_shift_bounds hm hy k).1
  have hd1 : ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have hlow2 : thetaParam m / 2 * ((k + 1 : ℕ) : ℝ) ≤ y + thetaParam m * ((m + k + 1 : ℕ) : ℝ) :=
    hlow1.trans (by rw [hd1, mul_add, mul_one]; linarith)
  have hden1 : 0 < y + thetaParam m * ((m + k : ℕ) : ℝ) := by
    linarith [hlow1, mul_pos (half_pos hθ) hk_pos]
  have hden2 : 0 < y + thetaParam m * ((m + k + 1 : ℕ) : ℝ) := by
    rw [hd1, mul_add, mul_one]; linarith [hden1, hθ]
  have hden_ge : (thetaParam m / 2 * ((k + 1 : ℕ) : ℝ)) ^ 4 ≤
      (y + thetaParam m * ((m + k : ℕ) : ℝ)) * (y + thetaParam m * ((m + k + 1 : ℕ) : ℝ)) *
        (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hlow1 3
    calc (thetaParam m / 2 * ((k + 1 : ℕ) : ℝ)) ^ 4
        = (thetaParam m / 2 * ((k + 1 : ℕ) : ℝ)) ^ 3 *
            (thetaParam m / 2 * ((k + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 3 *
            (y + thetaParam m * ((m + k + 1 : ℕ) : ℝ)) :=
          mul_le_mul h1 hlow2 (by positivity) (by positivity)
      _ = _ := by ring
  have htx : |thetaParam m * y + 1| ≤ 2 * thetaParam m ^ 2 + 1 := by
    have hy_abs : |y| ≤ 2 * thetaParam m := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
    have := abs_add_le (thetaParam m * y) 1
    rw [abs_mul, abs_of_pos hθ, abs_one] at this
    nlinarith [mul_le_mul_of_nonneg_left hy_abs hθ.le]
  have h42 : 1 / ((k + 1 : ℕ) : ℝ) ^ 4 ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk1 (by norm_num : 2 ≤ 4))
  rw [thetaTransferWeight_def, div_div, abs_div,
    abs_of_pos (mul_pos (mul_pos hden1 hden2) (pow_pos hden1 2))]
  calc _ ≤ (2 * thetaParam m ^ 2 + 1) / (thetaParam m / 2 * ((k + 1 : ℕ) : ℝ)) ^ 4 :=
        div_le_div₀ (by positivity) htx (by positivity) hden_ge
    _ = (2 * thetaParam m ^ 2 + 1) * (2 / thetaParam m) ^ 4 * (1 / ((k + 1 : ℕ) : ℝ) ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h42 (by positivity)

private lemma derivWithin_thetaRuelleAux_thetaRuelleOp_eq {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 (thetaParam m))) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (thetaParam m)) :
    derivWithin (thetaRuelleAux m (thetaRuelleOp m f)) (Set.Icc 0 (thetaParam m)) x =
      (∑' k : ℕ, (thetaParam m)⁻¹ * (abelWeight m (m + k) x - abelWeight m (m + k + 1) x) *
          thetaRuelleAux m f (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)))) -
        ∑' k : ℕ, (thetaTransferWeight m (m + k) x /
            (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) *
          derivWithin (thetaRuelleAux m f) (Set.Icc 0 (thetaParam m))
            (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))) := by
  have hθ := thetaParam_pos hm
  obtain ⟨F, hF, _, hF_deriv⟩ := exists_contDiff_two_extension hθ hf
  let G : ℝ → ℝ := fun y ↦ (thetaParam m * y + 1) * deriv F y
  have hG_cd : ContDiff ℝ 1 G :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).mul (contDiff_succ_iff_deriv.mp hF).2.2
  have hG_diff : Differentiable ℝ G := hG_cd.differentiable (by decide)
  have hG_eq : Set.EqOn G (thetaRuelleAux m f) (Set.Icc 0 (thetaParam m)) := fun y hy ↦ by
    simp only [G, thetaRuelleAux_def, hF_deriv y hy]
  have hG_deriv_eq : ∀ y ∈ Set.Icc 0 (thetaParam m),
      deriv G y = derivWithin (thetaRuelleAux m f) (Set.Icc 0 (thetaParam m)) y := fun y hy ↦
    (((hG_diff y).hasDerivAt.hasDerivWithinAt.congr (fun _ hz ↦ (hG_eq hz).symm)
      (hG_eq hy).symm).derivWithin (uniqueDiffOn_Icc hθ y hy)).symm
  let s : Set ℝ := Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m)
  have h0_mem : (0 : ℝ) ∈ s := ⟨by linarith, by linarith⟩
  have hx_s : x ∈ s := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let u : ℕ → ℝ → ℝ := fun k y ↦ 1 / (y + thetaParam m * ((m + k : ℕ) : ℝ))
  let W : ℕ → ℝ → ℝ := fun k y ↦ thetaTransferWeight m (m + k) y * G (u k y)
  let W' : ℕ → ℝ → ℝ := fun k y ↦
    (thetaParam m)⁻¹ * (abelWeight m (m + k) y - abelWeight m (m + k + 1) y) * G (u k y) -
      (thetaTransferWeight m (m + k) y / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) *
        deriv G (u k y)
  have hd2_pos : (0 : ℝ) < 2 / thetaParam m := by positivity
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 / thetaParam m)).bddAbove_image
    hG_diff.continuous.continuousOn.abs
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 / thetaParam m)).bddAbove_image
    ((contDiff_succ_iff_deriv (n := 0)).mp hG_cd).2.2.continuous.continuousOn.abs
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg (G 0)).trans (hB₁ ⟨0, ⟨le_rfl, hd2_pos.le⟩, rfl⟩)
  have hB₂_nn : 0 ≤ B₂ :=
    (abs_nonneg (deriv G 0)).trans (hB₂ ⟨0, ⟨le_rfl, hd2_pos.le⟩, rfl⟩)
  let K₀ : ℝ :=
    4 * (thetaParam m)⁻¹ + ((thetaParam m) ^ 2 * (m : ℝ) + 1) * (thetaParam m)⁻¹ *
      (16 / (thetaParam m) ^ 2)
  let K₂ : ℝ := (2 * thetaParam m ^ 2 + 1) * (2 / thetaParam m) ^ 4
  have hW_d : ∀ k : ℕ, ∀ y ∈ s, HasDerivAt (W k) (W' k y) y := fun k y hy ↦ by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hden1 : 0 < y + thetaParam m * ((m + k : ℕ) : ℝ) := by
      linarith [(inv_shift_bounds hm hy k).1, mul_pos (half_pos hθ) hk_pos]
    have hd1 : ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have hden2 : 0 < y + thetaParam m * ((m + k + 1 : ℕ) : ℝ) := by
      rw [hd1, mul_add, mul_one]; linarith [hden1, hθ]
    have hP_d : HasDerivAt (thetaTransferWeight m (m + k))
        ((thetaParam m)⁻¹ * (abelWeight m (m + k) y - abelWeight m (m + k + 1) y)) y := by
      have h1 := (HasDerivAt.inv ((hasDerivAt_id' y).add_const (thetaParam m * ((m + k : ℕ) : ℝ)))
        hden1.ne').const_mul (1 - (thetaParam m) ^ 2 * ((m + k : ℕ) : ℝ))
      have h2 := (HasDerivAt.inv ((hasDerivAt_id' y).add_const
        (thetaParam m * ((m + k + 1 : ℕ) : ℝ))) hden2.ne').const_mul
        (1 - (thetaParam m) ^ 2 * ((m + k + 1 : ℕ) : ℝ))
      have hcont_add : ∀ c : ℝ, Continuous (fun z : ℝ ↦ z + c) := fun _ ↦
        continuous_id.add continuous_const
      have heq_fn : thetaTransferWeight m (m + k) =ᶠ[𝓝 y] fun z ↦
          (thetaParam m)⁻¹ *
            ((1 - (thetaParam m) ^ 2 * ((m + k : ℕ) : ℝ)) / (z + thetaParam m * ((m + k : ℕ) : ℝ)) -
              (1 - (thetaParam m) ^ 2 * ((m + k + 1 : ℕ) : ℝ)) /
                (z + thetaParam m * ((m + k + 1 : ℕ) : ℝ))) := by
        filter_upwards [(isOpen_ne.preimage (hcont_add _)).mem_nhds hden1.ne',
          (isOpen_ne.preimage (hcont_add _)).mem_nhds hden2.ne'] with z hz1 hz2
        exact thetaTransferWeight_eq_sub hm hz1 hz2
      refine (((h1.sub h2).const_mul (thetaParam m)⁻¹).congr_of_eventuallyEq heq_fn).congr_deriv ?_
      dsimp only [abelWeight]; rw [hd1]; field_simp [hden1.ne', (hd1 ▸ hden2).ne']; ring
    refine (hP_d.mul ((hG_diff (u k y)).hasDerivAt.comp y (branch_hasDerivAt hm hy k))).congr_deriv
      ?_
    dsimp only [W', Function.comp_def]; ring
  have h1_bd : ∀ k : ℕ, ∀ y ∈ s,
      |(thetaParam m)⁻¹ * (abelWeight m (m + k) y - abelWeight m (m + k + 1) y) * G (u k y)| ≤
        B₁ * K₀ * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := fun k y hy ↦ by
    obtain ⟨_, hu_pos, hu_le⟩ := inv_shift_bounds hm hy k
    rw [abs_mul]
    exact (mul_le_mul (abs_thetaTransferWeight_deriv_le hm hy k)
      (hB₁ ⟨u k y, ⟨hu_pos.le, hu_le⟩, rfl⟩) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2_bd : ∀ k : ℕ, ∀ y ∈ s,
      |(thetaTransferWeight m (m + k) y / (y + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) *
          deriv G (u k y)| ≤ B₂ * K₂ * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := fun k y hy ↦ by
    obtain ⟨_, hu_pos, hu_le⟩ := inv_shift_bounds hm hy k
    rw [abs_mul]
    exact (mul_le_mul (abs_thetaTransferWeight_div_sq_le hm hy k)
      (hB₂ ⟨u k y, ⟨hu_pos.le, hu_le⟩, rfl⟩) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hW'_bdd : ∀ k : ℕ, ∀ y ∈ s, ‖W' k y‖ ≤ (B₁ * K₀ + B₂ * K₂) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    fun k y hy ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add (h1_bd k y hy) (h2_bd k y hy)).trans_eq (by ring))
  have hW0 : Summable (fun k : ℕ ↦ W k 0) := by
    refine Summable.of_norm_bounded (Summable.mul_left (B₁ * (4 / (thetaParam m) ^ 2))
      summable_inv_succ_sq) fun k ↦ ?_
    obtain ⟨hlow, hu_pos, hu_le⟩ := inv_shift_bounds hm h0_mem k
    have hP0_le : thetaTransferWeight m (m + k) 0 ≤
        4 / (thetaParam m) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [thetaTransferWeight_def, mul_zero, zero_add, zero_add, zero_add]
      have hd1 : ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
      have hlow' : thetaParam m / 2 * ((k + 1 : ℕ) : ℝ) ≤ thetaParam m * ((m + k : ℕ) : ℝ) := by
        simpa only [zero_add] using hlow
      have hlow2 : thetaParam m / 2 * ((k + 1 : ℕ) : ℝ) ≤
          thetaParam m * ((m + k + 1 : ℕ) : ℝ) :=
        hlow'.trans (by rw [hd1, mul_add, mul_one]; linarith)
      have hprod := mul_le_mul hlow' hlow2 (by positivity) (by positivity)
      refine (one_div_le_one_div_of_le (by positivity) hprod).trans_eq ?_
      have hθ0 := thetaParam_ne_zero hm
      have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [one_div]; field_simp [hθ0, hk0]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (thetaTransferWeight_pos hm (by omega) le_rfl)]
    exact (mul_le_mul hP0_le (hB₁ ⟨u k 0, ⟨hu_pos.le, hu_le⟩, rfl⟩) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hhas_sum := hasDerivAt_tsum_of_isPreconnected
    (Summable.mul_left _ summable_inv_succ_sq) isOpen_Ioo isPreconnected_Ioo hW_d hW'_bdd
    h0_mem hW0 hx_s
  have hsum_eq : Set.EqOn (fun y ↦ ∑' k : ℕ, W k y)
      (thetaRuelleAux m (thetaRuelleOp m f)) (Set.Icc 0 (thetaParam m)) := fun y hy ↦ by
    dsimp only [W]; rw [thetaRuelleAux_thetaRuelleOp hm hf hy]; congr 1; ext k
    rw [hG_eq (branchPoint_mem_Icc hm hy k)]
  have hhasW : HasDerivWithinAt (thetaRuelleAux m (thetaRuelleOp m f)) (∑' n : ℕ, W' n x)
      (Set.Icc 0 (thetaParam m)) x :=
    hhas_sum.hasDerivWithinAt.congr (fun _ hy ↦ (hsum_eq hy).symm) (hsum_eq hx).symm
  rw [hhasW.derivWithin (uniqueDiffOn_Icc hθ x hx)]
  have hs1 : Summable (fun k : ℕ ↦ (thetaParam m)⁻¹ *
      (abelWeight m (m + k) x - abelWeight m (m + k + 1) x) * G (u k x)) :=
    Summable.of_norm_bounded (Summable.mul_left (B₁ * K₀) summable_inv_succ_sq)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using (h1_bd k x hx_s).trans_eq (by ring))
  have hs2 : Summable (fun k : ℕ ↦ (thetaTransferWeight m (m + k) x /
      (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) * deriv G (u k x)) :=
    Summable.of_norm_bounded (Summable.mul_left (B₂ * K₂) summable_inv_succ_sq)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using (h2_bd k x hx_s).trans_eq (by ring))
  rw [hs1.tsum_sub hs2]; congr 1
  · congr 1; ext k; rw [hG_eq (branchPoint_mem_Icc hm hx k)]
  · congr 1; ext k; rw [hG_deriv_eq _ (branchPoint_mem_Icc hm hx k)]

private lemma abel_tsum_eq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc 0 (thetaParam m))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 (thetaParam m)))
    (hs1 : Summable (fun k : ℕ ↦
      (abelWeight m (m + k) x - abelWeight m (m + k + 1) x) *
        g (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)))))
    (hs2 : Summable (fun k : ℕ ↦
      abelWeight m (m + k + 1) x *
        (g (1 / (x + thetaParam m * ((m + (k + 1) : ℕ) : ℝ))) -
          g (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)))))) :
    (∑' k : ℕ, (abelWeight m (m + k) x - abelWeight m (m + k + 1) x) *
        g (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)))) =
      ∑' k : ℕ, abelWeight m (m + k + 1) x *
        (g (1 / (x + thetaParam m * ((m + (k + 1) : ℕ) : ℝ))) -
          g (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)))) := by
  have hθ := thetaParam_pos hm
  let a : ℕ → ℝ := fun k ↦ abelWeight m (m + k) x
  let b : ℕ → ℝ := fun k ↦ g (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ)))
  have ha0 : a 0 = 0 := by simpa only [a, Nat.add_zero] using abelWeight_base hm x
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hg.abs
  have ha_bd : ∀ k : ℕ, |a (k + 1)| ≤ 1 / ((m + k + 1 : ℕ) : ℝ) := fun k ↦ by
    dsimp only [a]
    rw [abelWeight, abs_div, abs_sq]
    have h1 : (m : ℝ) ≤ ((m + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + (k + 1))
    have h2 : (thetaParam m) ^ 2 * (m : ℝ) ≤ (thetaParam m) ^ 2 * ((m + (k + 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    rw [mul_comm ((thetaParam m) ^ 2) (m : ℝ), natCast_mul_thetaParam_sq hm] at h2
    have hnum_nn : 0 ≤ (thetaParam m) ^ 2 * ((m + (k + 1) : ℕ) : ℝ) - 1 := by linarith
    have hden_ge : (thetaParam m * ((m + k + 1 : ℕ) : ℝ)) ^ 2 ≤
        (x + thetaParam m * ((m + (k + 1) : ℕ) : ℝ)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      push_cast; nlinarith [hx.1]
    have hpos : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [abs_of_nonneg hnum_nn]
    calc ((thetaParam m) ^ 2 * ((m + (k + 1) : ℕ) : ℝ) - 1) /
          (x + thetaParam m * ((m + (k + 1) : ℕ) : ℝ)) ^ 2
        ≤ ((thetaParam m) ^ 2 * ((m + (k + 1) : ℕ) : ℝ)) /
            (thetaParam m * ((m + k + 1 : ℕ) : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) (by push_cast; linarith) (by positivity) hden_ge
      _ = 1 / ((m + k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hθ.ne', hpos.ne']; ring
  have hrem_lim : Tendsto (fun N : ℕ ↦ a (N + 1) * b N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ ↦ 1 / ((m + N + 1 : ℕ) : ℝ) * B) (fun N ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ha_bd N) (hB ⟨_, branchPoint_mem_Icc hm hx N, rfl⟩) (abs_nonneg _)
        (by positivity)
    · have hadd : Tendsto (fun N : ℕ ↦ m + N + 1) atTop atTop :=
        (tendsto_add_atTop_nat (m + 1)).congr fun N ↦ by omega
      simpa [one_div, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hadd)).mul_const B
  have hLHS_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (a k - a (k + 1)) * b k)
      atTop (𝓝 (∑' k : ℕ, (a k - a (k + 1)) * b k)) :=
    hs1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hRHS_lim : Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range N, a (k + 1) * (b (k + 1) - b k)) - a (N + 1) * b N)
      atTop (𝓝 (∑' k : ℕ, a (k + 1) * (b (k + 1) - b k))) := by
    simpa only [a, b, sub_zero, Nat.add_assoc] using hs2.hasSum.tendsto_sum_nat.sub hrem_lim
  have hfun_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (a k - a (k + 1)) * b k) =
      fun N : ℕ ↦ (∑ k ∈ Finset.range N, a (k + 1) * (b (k + 1) - b k)) - a (N + 1) * b N :=
    funext (abel_partial_sum ha0)
  dsimp only [a, b] at hLHS_lim hRHS_lim hfun_eq
  rw [hfun_eq] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

private lemma inv_diff_eq (x θ d : ℝ) (h1 : x + θ * d ≠ 0) (h2 : x + θ * (d + 1) ≠ 0) :
    1 / (x + θ * d) - 1 / (x + θ * (d + 1)) = θ / ((x + θ * d) * (x + θ * (d + 1))) := by
  field_simp [h1, h2]; ring

private lemma abs_abel_diff_term_le {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg_cd : ContDiffOn ℝ 1 g (Set.Icc 0 (thetaParam m))) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (thetaParam m)) (M : ℝ) (hM_nn : 0 ≤ M)
    (hg'_le : ∀ y ∈ Set.Icc 0 (thetaParam m),
      |derivWithin g (Set.Icc 0 (thetaParam m)) y| ≤ M) (k : ℕ) :
    |(thetaParam m)⁻¹ * abelWeight m (m + k + 1) x *
        (g (1 / (x + thetaParam m * ((m + (k + 1) : ℕ) : ℝ))) -
          g (1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))))| ≤
      M * ((m : ℝ) * (((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3))) := by
  have hθ := thetaParam_pos hm
  let u : ℕ → ℝ := fun j ↦ 1 / (x + thetaParam m * ((m + j : ℕ) : ℝ))
  have hden_pos : ∀ j : ℕ, 0 < x + thetaParam m * ((m + j : ℕ) : ℝ) := fun j ↦ by
    have hj : (0 : ℝ) < ((m + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [hx.1, mul_pos hθ hj]
  have h1 := hden_pos k; have h2 := hden_pos (k + 1)
  have h2_pos : 0 < x + thetaParam m * ((m + k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.add_assoc] using h2
  have hd1 : ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have hmk_succ : ((m + (k + 1) : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have hu_diff : u k - u (k + 1) = thetaParam m /
      ((x + thetaParam m * ((m + k : ℕ) : ℝ)) * (x + thetaParam m * ((m + k + 1 : ℕ) : ℝ))) := by
    have hinv := inv_diff_eq x (thetaParam m) ((m + k : ℕ) : ℝ) h1.ne' (hd1 ▸ h2_pos.ne')
    simpa only [u, hmk_succ, hd1] using hinv
  have hnum_nn : 0 ≤ (thetaParam m) ^ 2 * ((m + k + 1 : ℕ) : ℝ) - 1 := by
    have hle : (m : ℝ) ≤ ((m + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + k + 1)
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg (thetaParam m))
    rw [mul_comm ((thetaParam m) ^ 2) (m : ℝ), natCast_mul_thetaParam_sq hm] at hmul; linarith
  have haw_nn : 0 ≤ abelWeight m (m + k + 1) x := div_nonneg hnum_nn (sq_nonneg _)
  have hmvt := (convex_Icc 0 (thetaParam m)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ (hg_cd.differentiableOn (by decide : (1 : WithTop ℕ∞) ≠ 0) y hy).hasDerivWithinAt)
    hg'_le (branchPoint_mem_Icc hm hx k) (branchPoint_mem_Icc hm hx (k + 1))
  have hsub : ‖u (k + 1) - u k‖ = u k - u (k + 1) := by
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by rw [hu_diff]; positivity)]
  rw [hsub] at hmvt
  have haw_val : (thetaParam m)⁻¹ * abelWeight m (m + k + 1) x * (u k - u (k + 1)) =
      ((thetaParam m) ^ 2 * ((m + k + 1 : ℕ) : ℝ) - 1) /
        ((x + thetaParam m * ((m + k : ℕ) : ℝ)) *
          (x + thetaParam m * ((m + k + 1 : ℕ) : ℝ)) ^ 3) := by
    rw [abelWeight, hu_diff, hd1]
    have h2' : x + thetaParam m * (((m + k : ℕ) : ℝ) + 1) ≠ 0 := hd1 ▸ h2_pos.ne'
    field_simp [hθ.ne', h1.ne', h2']
  have hden_ge : (thetaParam m * ((m + k : ℕ) : ℝ)) * (thetaParam m * ((m + k + 1 : ℕ) : ℝ)) ^ 3 ≤
      (x + thetaParam m * ((m + k : ℕ) : ℝ)) * (x + thetaParam m * ((m + k + 1 : ℕ) : ℝ)) ^ 3 :=
    mul_le_mul (by linarith [hx.1]) (pow_le_pow_left₀ (by positivity) (by linarith [hx.1]) 3)
      (by positivity) (by positivity)
  have hθ4 : (thetaParam m) ^ 4 = 1 / (m : ℝ) ^ 2 := by
    calc (thetaParam m) ^ 4 = ((thetaParam m) ^ 2) ^ 2 := by ring
      _ = 1 / (m : ℝ) ^ 2 := by rw [thetaParam_sq m]; ring
  have heq_alg : ((thetaParam m) ^ 2 * ((m + k + 1 : ℕ) : ℝ) - 1) /
        ((thetaParam m * ((m + k : ℕ) : ℝ)) * (thetaParam m * ((m + k + 1 : ℕ) : ℝ)) ^ 3) =
      (m : ℝ) * (((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3)) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmk1 : ((m + k : ℕ) : ℝ) ≠ 0 := by positivity
    have hmk2 : (m : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show (thetaParam m * ((m + k : ℕ) : ℝ)) * (thetaParam m * ((m + k + 1 : ℕ) : ℝ)) ^ 3 =
      (thetaParam m) ^ 4 * (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3) by ring,
      hθ4, thetaParam_sq m]; push_cast; field_simp [hm0, hmk1, hmk2]; ring
  change |(thetaParam m)⁻¹ * abelWeight m (m + k + 1) x * (g (u (k + 1)) - g (u k))| ≤ _
  rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hθ.le) haw_nn)]
  calc (thetaParam m)⁻¹ * abelWeight m (m + k + 1) x * |g (u (k + 1)) - g (u k)|
      ≤ (thetaParam m)⁻¹ * abelWeight m (m + k + 1) x * (M * (u k - u (k + 1))) :=
        mul_le_mul_of_nonneg_left hmvt (mul_nonneg (inv_nonneg.mpr hθ.le) haw_nn)
    _ = M * ((thetaParam m)⁻¹ * abelWeight m (m + k + 1) x * (u k - u (k + 1))) := by ring
    _ ≤ M * (((thetaParam m) ^ 2 * ((m + k + 1 : ℕ) : ℝ) - 1) /
          ((thetaParam m * ((m + k : ℕ) : ℝ)) * (thetaParam m * ((m + k + 1 : ℕ) : ℝ)) ^ 3)) := by
        rw [haw_val]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge)
          hM_nn
    _ = _ := by rw [heq_alg]

/-- Single-step pointwise contraction for `thetaRuelleAux m (thetaRuelleOp m f)`: for `1 ≤ m` and
`ContDiffOn ℝ 2 f (Icc 0 (thetaParam m))`,
`|derivWithin (thetaRuelleAux m (thetaRuelleOp m f)) (Icc 0 (thetaParam m)) x| ≤
thetaRuelleRate m * sSup ((fun y ↦ |derivWithin (thetaRuelleAux m f) (Icc 0 (thetaParam m)) y|) ''
Icc 0 (thetaParam m))` for every `x ∈ [0, thetaParam m]`. -/
theorem thetaRuelleAux_thetaRuelleOp_derivWithin_le {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 (thetaParam m))) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (thetaParam m)) :
    |derivWithin (thetaRuelleAux m (thetaRuelleOp m f)) (Set.Icc 0 (thetaParam m)) x| ≤
      thetaRuelleRate m *
        sSup ((fun y ↦ |derivWithin (thetaRuelleAux m f) (Set.Icc 0 (thetaParam m)) y|) ''
          Set.Icc 0 (thetaParam m)) := by
  have hθ := thetaParam_pos hm
  let g : ℝ → ℝ := thetaRuelleAux m f
  let g' : ℝ → ℝ := derivWithin g (Set.Icc 0 (thetaParam m))
  have hg_cd := contDiffOn_thetaRuelleAux hm hf
  have hg'_cont := hg_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hθ) le_rfl
  let M : ℝ := sSup ((fun y ↦ |g' y|) '' Set.Icc 0 (thetaParam m))
  have hg'_le : ∀ y ∈ Set.Icc 0 (thetaParam m), |g' y| ≤ M := fun y hy ↦
    le_csSup (isCompact_Icc.bddAbove_image hg'_cont.abs) ⟨y, hy, rfl⟩
  have hM_nn : 0 ≤ M := (abs_nonneg (g' 0)).trans (hg'_le 0 ⟨le_rfl, hθ.le⟩)
  let u : ℕ → ℝ := fun k ↦ 1 / (x + thetaParam m * ((m + k : ℕ) : ℝ))
  have hu_mem : ∀ k : ℕ, u k ∈ Set.Icc 0 (thetaParam m) := branchPoint_mem_Icc hm hx
  have hterm1_le := abs_abel_diff_term_le hm hg_cd hx M hM_nn hg'_le
  have ⟨hs_r1, hs_r2⟩ := summable_thetaRuelleRate_terms hm
  have hs_abel1 : Summable (fun k : ℕ ↦
      (abelWeight m (m + k) x - abelWeight m (m + k + 1) x) * g (u k)) := by
    have hx_s : x ∈ Set.Ioo (-(thetaParam m / 2)) (2 * thetaParam m) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hg_cd.continuousOn.abs
    have hs_scaled := Summable.of_norm_bounded (Summable.mul_left
      (B * (4 * (thetaParam m)⁻¹ + ((thetaParam m) ^ 2 * (m : ℝ) + 1) * (thetaParam m)⁻¹ *
        (16 / (thetaParam m) ^ 2))) summable_inv_succ_sq) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_thetaTransferWeight_deriv_le hm hx_s k)
        (hB ⟨u k, hu_mem k, rfl⟩) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    refine (Summable.mul_left (thetaParam m) hs_scaled).congr fun k ↦ ?_
    dsimp only [g]; simp only [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
  have hs_term1 : Summable (fun k : ℕ ↦
      (thetaParam m)⁻¹ * abelWeight m (m + k + 1) x * (g (u (k + 1)) - g (u k))) :=
    Summable.of_norm_bounded (Summable.mul_left M (Summable.mul_left (m : ℝ) hs_r2)) fun k ↦ by
      simpa only [Real.norm_eq_abs, mul_assoc] using hterm1_le k
  have hs_abel2 : Summable (fun k : ℕ ↦ abelWeight m (m + k + 1) x * (g (u (k + 1)) - g (u k))) :=
    (Summable.mul_left (thetaParam m) hs_term1).congr fun k ↦ by
      simp only [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
  have hsum1_eq : (∑' k : ℕ, (thetaParam m)⁻¹ *
      (abelWeight m (m + k) x - abelWeight m (m + k + 1) x) * g (u k)) =
      ∑' k : ℕ, (thetaParam m)⁻¹ * abelWeight m (m + k + 1) x * (g (u (k + 1)) - g (u k)) := by
    have heq := congrArg ((thetaParam m)⁻¹ * ·)
      (abel_tsum_eq hm hx hg_cd.continuousOn hs_abel1 hs_abel2)
    simpa only [← tsum_mul_left, ← mul_assoc] using heq
  have hs_term2 : Summable (fun k : ℕ ↦
      (thetaTransferWeight m (m + k) x / (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) *
        g' (u k)) :=
    Summable.of_norm_bounded (Summable.mul_left M (summable_thetaTransferWeight_div_sq hm hx.1))
      fun k ↦ by
        have hP := thetaTransferWeight_pos hm (by omega : 1 ≤ m + k) hx.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hP.le (sq_nonneg _)), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hg'_le _ (hu_mem k)) (div_nonneg hP.le (sq_nonneg _))
  have hS1_le : |∑' k : ℕ, (thetaParam m)⁻¹ * abelWeight m (m + k + 1) x *
      (g (u (k + 1)) - g (u k))| ≤
      M * ((m : ℝ) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3)) := by
    rw [← Real.norm_eq_abs]
    have h1 := (norm_tsum_le_tsum_norm hs_term1.norm).trans
      (hs_term1.norm.tsum_le_tsum hterm1_le (Summable.mul_left M (Summable.mul_left (m : ℝ) hs_r2)))
    simpa only [tsum_mul_left] using h1
  have hS2_le : |∑' k : ℕ, (thetaTransferWeight m (m + k) x /
      (x + thetaParam m * ((m + k : ℕ) : ℝ)) ^ 2) * g' (u k)| ≤
      M * ((m : ℝ) ^ 2 * ∑' k : ℕ, 1 / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ))) := by
    rw [← Real.norm_eq_abs]
    have h1 := (norm_tsum_le_tsum_norm hs_term2.norm).trans
      (hs_term2.norm.tsum_le_tsum (fun k ↦ by
        have hP := thetaTransferWeight_pos hm (by omega : 1 ≤ m + k) hx.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hP.le (sq_nonneg _)), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hg'_le _ (hu_mem k)) (div_nonneg hP.le (sq_nonneg _)))
        (Summable.mul_left M (summable_thetaTransferWeight_div_sq hm hx.1)))
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (tsum_thetaTransferWeight_div_sq_le hm hx) hM_nn)
  rw [derivWithin_thetaRuelleAux_thetaRuelleOp_eq hm hf hx, hsum1_eq]
  have hrate_eq : thetaRuelleRate m * M =
      M * ((m : ℝ) ^ 2 * ∑' k : ℕ, 1 / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ))) +
        M * ((m : ℝ) *
          ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (((m + k : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ) ^ 3)) := by
    have hmul1 : (∑' k : ℕ, (m : ℝ) / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ))) =
        (m : ℝ) * ∑' k : ℕ, 1 / (((m + k : ℕ) : ℝ) ^ 3 * ((m + k + 1 : ℕ) : ℝ)) := by
      rw [← tsum_mul_left]; congr 1; ext k; ring
    rw [thetaRuelleRate_def, hs_r1.tsum_add hs_r2, hmul1]; ring
  exact (abs_sub _ _).trans ((add_le_add hS1_le hS2_le).trans_eq (by linarith))

/-- Single-step supremum-norm contraction for `thetaRuelleAux m (thetaRuelleOp m f)`. -/
theorem sSup_abs_derivWithin_thetaRuelleAux_thetaRuelleOp_le {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 (thetaParam m))) :
    sSup ((fun x ↦ |derivWithin (thetaRuelleAux m (thetaRuelleOp m f))
        (Set.Icc 0 (thetaParam m)) x|) '' Set.Icc 0 (thetaParam m)) ≤
      thetaRuelleRate m *
        sSup ((fun x ↦ |derivWithin (thetaRuelleAux m f) (Set.Icc 0 (thetaParam m)) x|) ''
          Set.Icc 0 (thetaParam m)) := by
  have hθ := thetaParam_pos hm
  refine csSup_le ⟨|derivWithin (thetaRuelleAux m (thetaRuelleOp m f))
    (Set.Icc 0 (thetaParam m)) 0|, 0, ⟨le_rfl, hθ.le⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact thetaRuelleAux_thetaRuelleOp_derivWithin_le hm hf hx

/-- Lemma 4.2a (`lema4.2a`, `(4.01)`), boundary-free supremum-norm contraction:
`‖gSeq' n‖_∞ ≤ q_\theta^n ‖gSeq' 0‖_∞` on `[0, thetaParam m]`. -/
theorem thetaRuelle_contraction {m : ℕ} (hm : 1 ≤ m) {f0 : ℝ → ℝ}
    (hf0 : ContDiffOn ℝ 2 f0 (Set.Icc 0 (thetaParam m))) (n : ℕ) :
    let fSeq : ℕ → ℝ → ℝ := fun k ↦ (thetaRuelleOp m)^[k] f0
    let gSeq : ℕ → ℝ → ℝ := fun k ↦ thetaRuelleAux m (fSeq k)
    sSup ((fun x ↦ |derivWithin (gSeq n) (Set.Icc 0 (thetaParam m)) x|) ''
        Set.Icc 0 (thetaParam m)) ≤
      thetaRuelleRate m ^ n *
        sSup ((fun x ↦ |derivWithin (gSeq 0) (Set.Icc 0 (thetaParam m)) x|) ''
          Set.Icc 0 (thetaParam m)) := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := sSup_abs_derivWithin_thetaRuelleAux_thetaRuelleOp_le hm
      (contDiffOn_iterate_thetaRuelleOp hm hf0 n)
    rw [← Function.iterate_succ_apply' (thetaRuelleOp m) n f0] at hstep
    calc _ ≤ thetaRuelleRate m *
          sSup ((fun x ↦ |derivWithin (thetaRuelleAux m ((thetaRuelleOp m)^[n] f0))
            (Set.Icc 0 (thetaParam m)) x|) '' Set.Icc 0 (thetaParam m)) := hstep
      _ ≤ thetaRuelleRate m * (thetaRuelleRate m ^ n * _) :=
          mul_le_mul_of_nonneg_left ih (thetaRuelleRate_nonneg m)
      _ = thetaRuelleRate m ^ (n + 1) * _ := by rw [pow_succ']; ring

/-- Pointwise variant of `thetaRuelle_contraction` for all `x ∈ [0, thetaParam m]`. -/
theorem thetaRuelle_contraction_apply {m : ℕ} (hm : 1 ≤ m) {f0 : ℝ → ℝ}
    (hf0 : ContDiffOn ℝ 2 f0 (Set.Icc 0 (thetaParam m))) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (thetaParam m)) :
    let fSeq : ℕ → ℝ → ℝ := fun k ↦ (thetaRuelleOp m)^[k] f0
    let gSeq : ℕ → ℝ → ℝ := fun k ↦ thetaRuelleAux m (fSeq k)
    |derivWithin (gSeq n) (Set.Icc 0 (thetaParam m)) x| ≤
      thetaRuelleRate m ^ n *
        sSup ((fun y ↦ |derivWithin (gSeq 0) (Set.Icc 0 (thetaParam m)) y|) ''
          Set.Icc 0 (thetaParam m)) := by
  have hθ := thetaParam_pos hm
  have hg_cd := contDiffOn_thetaRuelleAux hm (contDiffOn_iterate_thetaRuelleOp hm hf0 n)
  have hbdd := isCompact_Icc.bddAbove_image
    (hg_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hθ) le_rfl).abs
  exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans (thetaRuelle_contraction hm hf0 n)

/-- Lemma 4.2a (`lema4.2a`, `(4.01)`) with boundary conditions `f0 0 = 0` and
`f0 (thetaParam m) = 1`. -/
theorem thetaRuelle_contraction_of_boundary {m : ℕ} (hm : 1 ≤ m) {f0 : ℝ → ℝ}
    (hf0 : ContDiffOn ℝ 2 f0 (Set.Icc 0 (thetaParam m)))
    (h0 : f0 0 = 0) (hθ : f0 (thetaParam m) = 1) (n : ℕ) :
    let fSeq : ℕ → ℝ → ℝ := fun k ↦ (thetaRuelleOp m)^[k] f0
    let gSeq : ℕ → ℝ → ℝ := fun k ↦ thetaRuelleAux m (fSeq k)
    ContDiffOn ℝ 2 (fSeq n) (Set.Icc 0 (thetaParam m)) ∧
      fSeq n 0 = 0 ∧ fSeq n (thetaParam m) = 1 ∧
      sSup ((fun x ↦ |derivWithin (gSeq n) (Set.Icc 0 (thetaParam m)) x|) ''
          Set.Icc 0 (thetaParam m)) ≤
        thetaRuelleRate m ^ n *
          sSup ((fun x ↦ |derivWithin (gSeq 0) (Set.Icc 0 (thetaParam m)) x|) ''
            Set.Icc 0 (thetaParam m)) :=
  ⟨contDiffOn_iterate_thetaRuelleOp hm hf0 n, iterate_thetaRuelleOp_zero h0 n,
    iterate_thetaRuelleOp_thetaParam hm hf0 h0 hθ n, thetaRuelle_contraction hm hf0 n⟩

/-- Non-vacuity witness for Lemma 4.2a on `[0, thetaParam m]`: `f0 x = x / thetaParam m` satisfies
all hypotheses with `‖g'_0‖_∞ = 1 > 0` and strict contraction `q_θ < 1`. -/
theorem exists_thetaRuelle_contraction_witness {m : ℕ} (hm : 1 ≤ m) :
    ∃ f0 : ℝ → ℝ, ContDiffOn ℝ 2 f0 (Set.Icc 0 (thetaParam m)) ∧
      f0 0 = 0 ∧ f0 (thetaParam m) = 1 ∧
      0 < sSup ((fun x ↦ |derivWithin (thetaRuelleAux m f0) (Set.Icc 0 (thetaParam m)) x|) ''
        Set.Icc 0 (thetaParam m)) ∧
      0 < thetaRuelleRate m ∧ thetaRuelleRate m < 1 := by
  have hθ := thetaParam_pos hm
  let f0 : ℝ → ℝ := fun x ↦ x / thetaParam m
  have hf0 : ContDiffOn ℝ 2 f0 (Set.Icc 0 (thetaParam m)) := contDiffOn_id.div_const (thetaParam m)
  have hf0_deriv : ∀ x ∈ Set.Icc 0 (thetaParam m),
      derivWithin f0 (Set.Icc 0 (thetaParam m)) x = (thetaParam m)⁻¹ := fun x hx ↦ by
    have hd : HasDerivWithinAt f0 (thetaParam m)⁻¹ (Set.Icc 0 (thetaParam m)) x := by
      simpa [f0, one_div] using ((hasDerivAt_id x).div_const (thetaParam m)).hasDerivWithinAt
    exact hd.derivWithin (uniqueDiffOn_Icc hθ x hx)
  have hg0_eq : Set.EqOn (thetaRuelleAux m f0) (fun x ↦ x + (thetaParam m)⁻¹)
      (Set.Icc 0 (thetaParam m)) := fun x hx ↦ by
    rw [thetaRuelleAux_def, hf0_deriv x hx]; field_simp [hθ.ne']
  have hg0_deriv : derivWithin (thetaRuelleAux m f0) (Set.Icc 0 (thetaParam m)) 0 = 1 := by
    have hd : HasDerivWithinAt (thetaRuelleAux m f0) 1 (Set.Icc 0 (thetaParam m)) 0 :=
      (((hasDerivAt_id 0).add_const (thetaParam m)⁻¹).hasDerivWithinAt).congr
        (fun _ hy ↦ hg0_eq hy) (hg0_eq ⟨le_rfl, hθ.le⟩)
    exact hd.derivWithin (uniqueDiffOn_Icc hθ 0 ⟨le_rfl, hθ.le⟩)
  have hbdd := isCompact_Icc.bddAbove_image
    ((contDiffOn_thetaRuelleAux hm hf0).continuousOn_derivWithin (uniqueDiffOn_Icc hθ) le_rfl).abs
  have hpos : 0 < sSup ((fun x ↦
      |derivWithin (thetaRuelleAux m f0) (Set.Icc 0 (thetaParam m)) x|) ''
      Set.Icc 0 (thetaParam m)) := by
    have h1 := le_csSup hbdd ⟨0, ⟨le_rfl, hθ.le⟩, rfl⟩
    dsimp only at h1; rw [hg0_deriv, abs_one] at h1; linarith
  exact ⟨f0, hf0, by simp [f0], div_self hθ.ne', hpos, thetaRuelleRate_pos hm,
    thetaRuelleRate_lt_one hm⟩

end RuelleContraction

end Papers.arxiv_2309_12654.ThetaExpansion
