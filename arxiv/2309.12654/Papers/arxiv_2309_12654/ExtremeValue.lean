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

public import Papers.arxiv_2309_12654.ExtremeValueBase

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Extreme Value Law and Rate of Convergence for $\theta$-Expansion Maxima

Formalization of Section 4 (`Th.4.4` and `Th.4.5`) of Sebe, Lascu, and Selmi
(`arXiv:2309.12654`) on top of `Papers.«arxiv-2309.12654».ExtremeValueBase`:

1. **Uniform Fr\'echet rate of convergence (Theorem 4.5, equation `(4.11)`)**: via block
   decomposition with $O(\log N)$ separation gaps, constant-order Bonferroni inclusion--exclusion,
   and monotonicity for small $y > 0$, proves that for every `δ ∈ (0, 1)` there exists `C > 0`
   depending exclusively on `δ` such that for all `1 ≤ m`, `1 ≤ N`, and `y > 0`,
   `|(thetaGaussMeasure m).real {x ∈ Ω | L_N(x) < N * y / log(1 + θ^2)} - exp(-1 / y)| ≤
     C * (exp(-log N)) ^ δ`,
   together with the `C * exp(-((log N) ^ δ))` and `Asymptotics.IsBigO` formulations on
   `thetaIrrationalSet m`, `paperIrrationalSet m`, and `Set.univ`.
2. **Fr\'echet limit law (Theorem 4.4, equation `(4.2)`)**: derives
   `lim_{N → ∞} γ_θ(L_N < N * y / log(1 + θ^2)) = exp(-1 / y)` for every `1 ≤ m` and `y > 0`.
3. **Non-vacuity witnesses**: verifies the uniform rate and Fr\'echet limit on `m = 1` and `m = 2`.

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_le`,
  `thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_sub_exp_le`,
  `thetaGaussMeasure_real_univ_thetaMaxDigit_lt_sub_exp_le`,
  `thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_rpow_le`,
  `thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_sub_exp_rpow_le`,
  `thetaGaussMeasure_real_univ_thetaMaxDigit_lt_sub_exp_rpow_le`,
  `thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_isBigO`,
  `thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_rpow_isBigO`,
  `thetaGaussMeasure_real_thetaMaxDigit_lt_sub_rpow_half_le`.
- `thetaGaussMeasure_real_thetaMaxDigit_lt_tendsto`,
  `thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_tendsto`,
  `thetaGaussMeasure_real_univ_thetaMaxDigit_lt_tendsto`,
  `thetaGaussMeasure_thetaMaxDigit_lt_tendsto`.
- `extremeValue_witness_one`,
  `extremeValue_witness_two`.

## Source correspondence

- `main.tex` (Section 4, lines 615--837):
  - Theorem `Th.4.4` (`(4.2)`):
    `thetaGaussMeasure_real_thetaMaxDigit_lt_tendsto`,
    `thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_tendsto`,
    `thetaGaussMeasure_real_univ_thetaMaxDigit_lt_tendsto`,
    `thetaGaussMeasure_thetaMaxDigit_lt_tendsto`.
  - Theorem `Th.4.5` (`(4.11)`):
    `thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_le`,
    `thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_sub_exp_le`,
    `thetaGaussMeasure_real_univ_thetaMaxDigit_lt_sub_exp_le`,
    `thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_rpow_le`.

## Formalization notes

Note that the source preprint writes `\exp(-(\log N))^\delta` in `(4.11)` and proves the
bound for `y ≥ (\log N)^{-\delta}` via a growing truncation `Z = ⌊\log N / \log\log N⌋`; our
proof establishes the stronger uniform bound `O((exp(-log N))^\delta) = O(N^{-\delta})` for all
`y > 0`, `N ≥ 1`, and `1 ≤ m`, which also implies `O(exp(-(\log N)^\delta))`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. Local Analytic Helpers and Block-Product Error Assembly -/

section Helpers

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
    linarith [Real.add_one_le_exp (-(b - a))]
  have h2 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hnonneg : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))
  have hle_exp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hsub_le : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith
  rw [abs_sub_comm a b, abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hab), h2]
  exact (mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos (-a)).le).trans
    ((mul_le_mul_of_nonneg_right hle_exp (sub_nonneg.mpr hab)).trans_eq (one_mul _))

private lemma rpow_le_delta_mul_add_one {u δ : ℝ} (hu : 0 ≤ u) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    u ^ δ ≤ δ * u + 1 := by
  have h := Real.geom_mean_le_arith_mean2_weighted hδ0.le (sub_nonneg.mpr hδ1.le) hu zero_le_one
    (add_sub_cancel δ 1)
  rw [Real.one_rpow, mul_one, mul_one] at h; linarith

private lemma one_add_pow_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) {k : ℕ} (hkx : (k : ℝ) * x ≤ 1) :
    (1 + x) ^ k - 1 ≤ 2 * (k : ℝ) * x := by
  have hu_nn : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx0
  have hexp : (1 + x) ^ k ≤ Real.exp ((k : ℝ) * x) := by
    calc (1 + x) ^ k ≤ (Real.exp x) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
      _ = Real.exp ((k : ℝ) * x) := by rw [← Real.exp_nat_mul]
  have h := Real.exp_bound (x := (k : ℝ) * x) (n := 1)
    (by rw [abs_of_nonneg hu_nn]; exact hkx) one_pos
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one, mul_one] at h
  rw [abs_of_nonneg hu_nn] at h
  have h2 := (abs_le.mp h).2
  norm_num at h2
  linarith

private lemma thetaMaxDigit_tailProb_sub_inv_le {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hlogN_pos : 0 < Real.log (N : ℝ)) {y : ℝ} (hy : 1 / (2 * Real.log (N : ℝ)) ≤ y) :
    let T := (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)
    let w := Nat.ceil T
    let p := thetaDigitTailProb m w
    p ≤ 2 * Real.log (N : ℝ) / (N : ℝ) ∧
      |(N : ℝ) * p - 1 / y| ≤ 6 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hlogθ_pos : 0 < Real.log (1 + (thetaParam m) ^ 2) := log_one_add_thetaParam_sq_pos hm
  have hlogθ_le1 : Real.log (1 + (thetaParam m) ^ 2) ≤ 1 := log_one_add_thetaParam_sq_le_one hm
  set T : ℝ := (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)
  have hT_pos : 0 < T := by positivity
  set w : ℕ := Nat.ceil T
  have hw_pos : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hT_pos).ne'
  set p := thetaDigitTailProb m w
  have hp_le_invT : p ≤ 1 / (N : ℝ) / y := by
    have h1 := thetaDigitTailProb_le hm hw_pos
    have h2 : T * Real.log (1 + (thetaParam m) ^ 2) ≤
        (w : ℝ) * Real.log (1 + (thetaParam m) ^ 2) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil T) hlogθ_pos.le
    have h3 : (N : ℝ) * y ≤ (w : ℝ) * Real.log (1 + (thetaParam m) ^ 2) := by
      simpa [T, div_mul_cancel₀ _ hlogθ_pos.ne'] using h2
    calc p ≤ ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ := h1
      _ ≤ ((N : ℝ) * y)⁻¹ := inv_anti₀ (by positivity) h3
      _ = 1 / (N : ℝ) / y := by rw [mul_inv, div_eq_mul_inv, one_div]
  have hinv_y : 1 / y ≤ 2 * Real.log (N : ℝ) := by
    rw [div_le_iff₀ hy_pos]
    calc (1 : ℝ) = 2 * Real.log (N : ℝ) * (1 / (2 * Real.log (N : ℝ))) := by
          field_simp [hlogN_pos.ne']
      _ ≤ 2 * Real.log (N : ℝ) * y := mul_le_mul_of_nonneg_left hy (by positivity)
  have hp_le_log : p ≤ 2 * Real.log (N : ℝ) / (N : ℝ) := by
    calc p ≤ 1 / (N : ℝ) / y := hp_le_invT
      _ = (1 / y) / (N : ℝ) := by ring
      _ ≤ 2 * Real.log (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hinv_y hN_pos.le
  refine ⟨hp_le_log, ?_⟩
  have h_upper : (N : ℝ) * p ≤ 1 / y := by
    calc (N : ℝ) * p ≤ (N : ℝ) * (1 / (N : ℝ) / y) :=
          mul_le_mul_of_nonneg_left hp_le_invT hN_pos.le
      _ = 1 / y := by field_simp [hN_pos.ne', hy_pos.ne']
  have hw_lt : (w : ℝ) < T + 1 := Nat.ceil_lt_add_one hT_pos.le
  have hwlog_lt : (w : ℝ) * Real.log (1 + (thetaParam m) ^ 2) < (N : ℝ) * y + 1 := by
    calc (w : ℝ) * Real.log (1 + (thetaParam m) ^ 2)
        < (T + 1) * Real.log (1 + (thetaParam m) ^ 2) :=
          mul_lt_mul_of_pos_right hw_lt hlogθ_pos
      _ = (N : ℝ) * y + Real.log (1 + (thetaParam m) ^ 2) := by
          rw [add_mul, one_mul]; dsimp only [T]; field_simp [hlogθ_pos.ne']
      _ ≤ (N : ℝ) * y + 1 := add_le_add le_rfl hlogθ_le1
  have hw_ge_Ny : (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ (w : ℝ) := by
    calc (N : ℝ) / (2 * Real.log (N : ℝ))
        = (N : ℝ) * (1 / (2 * Real.log (N : ℝ))) := by ring
      _ ≤ (N : ℝ) * y := mul_le_mul_of_nonneg_left hy hN_pos.le
      _ ≤ (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2) :=
          le_div_self (by positivity) hlogθ_pos hlogθ_le1
      _ ≤ (w : ℝ) := Nat.le_ceil T
  have hinv2w : 1 / (2 * (w : ℝ)) ≤ Real.log (N : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    calc 1 * (N : ℝ) = (N : ℝ) := one_mul _
      _ ≤ 2 * Real.log (N : ℝ) * (w : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hw_ge_Ny
            (by positivity : 0 ≤ 2 * Real.log (N : ℝ))
          rwa [mul_div_cancel₀ _ (by positivity)] at hmul
      _ = Real.log (N : ℝ) * (2 * (w : ℝ)) := by ring
  have hN_div_w : 1 / y - 4 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
      (N : ℝ) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2)) := by
    have h_1 : (N : ℝ) / ((N : ℝ) * y + 1) ≤
        (N : ℝ) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2)) :=
      div_le_div_of_nonneg_left hN_pos.le (by positivity) hwlog_lt.le
    have h_2 : 1 / y - 1 / ((N : ℝ) * y ^ 2) ≤ (N : ℝ) / ((N : ℝ) * y + 1) := by
      rw [sub_le_iff_le_add]
      have hd : 1 / y - (N : ℝ) / ((N : ℝ) * y + 1) = 1 / (y * ((N : ℝ) * y + 1)) := by
        field_simp [hy_pos.ne']; ring
      have h_le : 1 / (y * ((N : ℝ) * y + 1)) ≤ 1 / ((N : ℝ) * y ^ 2) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (N : ℝ) * y ^ 2 ≤ (N : ℝ) * y ^ 2 + y := le_add_of_nonneg_right hy_pos.le
        linarith
      linarith
    have h_3 : 1 / ((N : ℝ) * y ^ 2) ≤ 4 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
      have hy2 : 1 / (4 * (Real.log (N : ℝ)) ^ 2) ≤ y ^ 2 := by
        calc 1 / (4 * (Real.log (N : ℝ)) ^ 2) = (1 / (2 * Real.log (N : ℝ))) ^ 2 := by ring
          _ ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
      have hy2' : 1 ≤ 4 * (Real.log (N : ℝ)) ^ 2 * y ^ 2 := by
        rw [← div_le_iff₀' (by positivity)]; exact hy2
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      nlinarith
    linarith
  have hp_lo := one_sub_inv_two_mul_div_le_thetaDigitTailProb hm hw_pos
  have hNp_lo : (N : ℝ) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2)) -
      (1 / (2 * (w : ℝ))) * ((N : ℝ) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2))) ≤
      (N : ℝ) * p := by
    have hmul := mul_le_mul_of_nonneg_left hp_lo hN_pos.le
    refine le_of_eq_of_le ?_ hmul; ring
  have h_upper_frac : (N : ℝ) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2)) ≤ 1 / y := by
    have h1 : (N : ℝ) * y ≤ (w : ℝ) * Real.log (1 + (thetaParam m) ^ 2) := by
      simpa [T, div_mul_cancel₀ _ hlogθ_pos.ne'] using
        mul_le_mul_of_nonneg_right (Nat.le_ceil T) hlogθ_pos.le
    rw [div_le_div_iff₀ (by positivity) hy_pos]; linarith
  have h_err_2 : 1 / (2 * (w : ℝ)) * ((N : ℝ) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2))) ≤
      2 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
    calc 1 / (2 * (w : ℝ)) * ((N : ℝ) / ((w : ℝ) * Real.log (1 + (thetaParam m) ^ 2)))
        ≤ (Real.log (N : ℝ) / (N : ℝ)) * (1 / y) :=
          mul_le_mul hinv2w h_upper_frac (by positivity) (by positivity)
      _ ≤ (Real.log (N : ℝ) / (N : ℝ)) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_y (by positivity)
      _ = 2 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by ring
  have h6 : 4 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) + 2 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) =
      6 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by ring
  have h_log_nn : 0 ≤ 6 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by positivity
  rw [abs_sub_le_iff]; constructor <;> linarith

private lemma block_prod_sub_exp_prod_le {m w B t r L : ℕ} (hm : 1 ≤ m) (hw : m ≤ w)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (I : ℕ → Finset ℕ)
    (hI_props : ∀ j ∈ Finset.range L, 1 ≤ (I j).card ∧ (I j).card ≤ B ∧ ∀ n ∈ I j, 1 ≤ n)
    (hBp : (B : ℝ) * thetaDigitTailProb m w ≤ 1)
    (hre : (2 * r : ℝ) * (28 * thetaPsiRateMax ^ t) ≤ 1) :
    let p := thetaDigitTailProb m w
    let ε := 28 * thetaPsiRateMax ^ t
    let E : ℕ → Set ℝ := fun j ↦ ⋂ n ∈ I j, {x : ℝ | thetaDigit m x n < w}
    let C_poly : ℝ := ∑ k ∈ Finset.Icc 2 (2 * r), ((k : ℝ) ^ 2 + (k : ℝ) + (k : ℝ) * 29 ^ k)
    |∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j) -
        ∏ j ∈ Finset.range L, Real.exp (-(((I j).card : ℝ) * p))| ≤
      (L : ℝ) * (4 * (r : ℝ) * ε) +
        C_poly * (t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2 +
        (29 ^ (2 * r + 1) + 1) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p *
          ((B : ℝ) * p) ^ (2 * r) := by
  dsimp only
  set p := thetaDigitTailProb m w
  set ε := 28 * thetaPsiRateMax ^ t
  let E : ℕ → Set ℝ := fun j ↦ ⋂ n ∈ I j, {x : ℝ | thetaDigit m x n < w}
  set C_poly : ℝ := ∑ k ∈ Finset.Icc 2 (2 * r), ((k : ℝ) ^ 2 + (k : ℝ) + (k : ℝ) * 29 ^ k)
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hp_nn : 0 ≤ p := thetaDigitTailProb_nonneg m w
  have hε_nn : 0 ≤ ε := mul_nonneg (by norm_num) (pow_nonneg thetaPsiRateMax_pos.le _)
  have ha1 : ∀ j ∈ Finset.range L, |(thetaGaussMeasure m).real (E j)| ≤ 1 := fun _ _ ↦ by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hb1 : ∀ j ∈ Finset.range L, |Real.exp (-(((I j).card : ℝ) * p))| ≤ 1 := fun j _ ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hp_nn)
  have htel := TauCeti.abs_prod_sub_prod_le_sum_abs_sub (Finset.range L) ha1 hb1
  have hsingle : ∀ j ∈ Finset.range L,
      |(thetaGaussMeasure m).real (E j) - Real.exp (-(((I j).card : ℝ) * p))| ≤
        (4 * (r : ℝ) * ε) +
        (C_poly * (t : ℝ) * ((I j).card : ℝ) * p ^ 2) +
        ((29 ^ (2 * r + 1) + 1) * (((I j).card : ℝ) * p) * ((B : ℝ) * p) ^ (2 * r)) := by
    intro j hj
    have hIj := hI_props j hj
    have hbp_j : ((I j).card : ℝ) * p ≤ 1 := by
      have hb_le : ((I j).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hIj.2.1
      exact (mul_le_mul_of_nonneg_right hb_le hp_nn).trans hBp
    have hsb := single_block_prob_sub_exp_le hm hw hr ht hIj.2.2 hre (I := I j)
    dsimp only at hsb
    have h1 : ∑ k ∈ Finset.Icc 2 (2 * r),
        2 * (k : ℝ) / (k ! : ℝ) * ε * (((I j).card : ℝ) * p) ^ k ≤ 4 * (r : ℝ) * ε := by
      have hterm1 : ∀ k ∈ Finset.Icc 2 (2 * r),
          2 * (k : ℝ) / (k ! : ℝ) * ε * (((I j).card : ℝ) * p) ^ k ≤ 2 * ε := by
        intro k _
        have hk_le_fac : (k : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.self_le_factorial k
        have hdiv_le1 : (k : ℝ) / (k ! : ℝ) ≤ 1 := div_le_one_of_le₀ hk_le_fac (by positivity)
        have hpow_le1 : (((I j).card : ℝ) * p) ^ k ≤ 1 := pow_le_one₀ (by positivity) hbp_j
        calc 2 * (k : ℝ) / (k ! : ℝ) * ε * (((I j).card : ℝ) * p) ^ k
            = 2 * ((k : ℝ) / (k ! : ℝ)) * ε * (((I j).card : ℝ) * p) ^ k := by ring
          _ ≤ 2 * 1 * ε * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiv_le1 (by norm_num)) hε_nn)
                hpow_le1 (by positivity) (by positivity)
          _ = 2 * ε := by ring
      calc ∑ k ∈ Finset.Icc 2 (2 * r),
            2 * (k : ℝ) / (k ! : ℝ) * ε * (((I j).card : ℝ) * p) ^ k
          ≤ ∑ _k ∈ Finset.Icc 2 (2 * r), (2 * ε) := Finset.sum_le_sum hterm1
        _ ≤ (2 * r : ℝ) * (2 * ε) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (by omega : 2 * r + 1 - 2 ≤ 2 * r)) (by positivity)
        _ = 4 * (r : ℝ) * ε := by ring
    have h2 : ∑ k ∈ Finset.Icc 2 (2 * r),
        ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) * 29 ^ k) *
          ((I j).card : ℝ) ^ (k - 1) * p ^ k ≤
        C_poly * (t : ℝ) * ((I j).card : ℝ) * p ^ 2 := by
      have hterm2 : ∀ k ∈ Finset.Icc 2 (2 * r),
          ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) * 29 ^ k) *
            ((I j).card : ℝ) ^ (k - 1) * p ^ k ≤
          ((k : ℝ) ^ 2 + (k : ℝ) + (k : ℝ) * 29 ^ k) * (t : ℝ) * ((I j).card : ℝ) * p ^ 2 := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have ht_real1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have hc_le : (k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) * 29 ^ k ≤
            ((k : ℝ) ^ 2 + (k : ℝ) + (k : ℝ) * 29 ^ k) * (t : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 by positivity]
        have hpow_le : ((I j).card : ℝ) ^ (k - 1) * p ^ k ≤ ((I j).card : ℝ) * p ^ 2 := by
          have hid : ((I j).card : ℝ) ^ (k - 1) * p ^ k =
              (((I j).card : ℝ) * p ^ 2) * (((I j).card : ℝ) * p) ^ (k - 2) := by
            have hk1 : ((I j).card : ℝ) ^ (k - 1) =
                ((I j).card : ℝ) * ((I j).card : ℝ) ^ (k - 2) := by
              rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
            have hk2' : p ^ k = p ^ 2 * p ^ (k - 2) := by
              rw [← pow_add, show 2 + (k - 2) = k by omega]
            rw [hk1, hk2', mul_pow]; ring
          rw [hid]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hbp_j)
        calc ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) * 29 ^ k) *
              ((I j).card : ℝ) ^ (k - 1) * p ^ k
            = ((k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) + (k : ℝ) * (t : ℝ) * 29 ^ k) *
                (((I j).card : ℝ) ^ (k - 1) * p ^ k) := by ring
          _ ≤ (((k : ℝ) ^ 2 + (k : ℝ) + (k : ℝ) * 29 ^ k) * (t : ℝ)) *
                (((I j).card : ℝ) * p ^ 2) :=
              mul_le_mul hc_le hpow_le (by positivity) (by positivity)
          _ = ((k : ℝ) ^ 2 + (k : ℝ) + (k : ℝ) * 29 ^ k) *
                (t : ℝ) * ((I j).card : ℝ) * p ^ 2 := by ring
      calc ∑ k ∈ Finset.Icc 2 (2 * r), _
          ≤ ∑ k ∈ Finset.Icc 2 (2 * r),
              ((k : ℝ) ^ 2 + (k : ℝ) + (k : ℝ) * 29 ^ k) * (t : ℝ) * ((I j).card : ℝ) * p ^ 2 :=
            Finset.sum_le_sum hterm2
        _ = C_poly * (t : ℝ) * ((I j).card : ℝ) * p ^ 2 := by
            simp only [C_poly, Finset.sum_mul]
    have h3 : (29 ^ (2 * r + 1) + 1) * (((I j).card : ℝ) * p) ^ (2 * r + 1) ≤
        (29 ^ (2 * r + 1) + 1) * (((I j).card : ℝ) * p) * ((B : ℝ) * p) ^ (2 * r) := by
      have hb_le : ((I j).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hIj.2.1
      have hpow_le : (((I j).card : ℝ) * p) ^ (2 * r) ≤ ((B : ℝ) * p) ^ (2 * r) :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb_le hp_nn) _
      conv_lhs => rhs; rw [pow_succ']
      calc (29 ^ (2 * r + 1) + 1) * ((((I j).card : ℝ) * p) * (((I j).card : ℝ) * p) ^ (2 * r))
          = (29 ^ (2 * r + 1) + 1) * (((I j).card : ℝ) * p) *
              (((I j).card : ℝ) * p) ^ (2 * r) := by ring
        _ ≤ (29 ^ (2 * r + 1) + 1) * (((I j).card : ℝ) * p) * ((B : ℝ) * p) ^ (2 * r) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact hsb.trans (add_le_add (add_le_add h1 h2) h3)
  have hs1 : ∑ j ∈ Finset.range L, C_poly * (t : ℝ) * ((I j).card : ℝ) * p ^ 2 =
      C_poly * (t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2 := by
    have heq : ∑ j ∈ Finset.range L, C_poly * (t : ℝ) * ((I j).card : ℝ) * p ^ 2 =
        (∑ j ∈ Finset.range L, (C_poly * (t : ℝ)) * ((I j).card : ℝ)) * p ^ 2 :=
      (Finset.sum_mul _ _ _).symm
    rw [heq, ← Finset.mul_sum]
  have hs2 : ∑ j ∈ Finset.range L,
      (29 ^ (2 * r + 1) + 1) * (((I j).card : ℝ) * p) * ((B : ℝ) * p) ^ (2 * r) =
      (29 ^ (2 * r + 1) + 1) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p *
        ((B : ℝ) * p) ^ (2 * r) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  calc |∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j) -
          ∏ j ∈ Finset.range L, Real.exp (-(((I j).card : ℝ) * p))|
      ≤ ∑ j ∈ Finset.range L,
          |(thetaGaussMeasure m).real (E j) - Real.exp (-(((I j).card : ℝ) * p))| := htel
    _ ≤ ∑ j ∈ Finset.range L, (4 * (r : ℝ) * ε +
          C_poly * (t : ℝ) * ((I j).card : ℝ) * p ^ 2 +
          (29 ^ (2 * r + 1) + 1) * (((I j).card : ℝ) * p) * ((B : ℝ) * p) ^ (2 * r)) :=
        Finset.sum_le_sum hsingle
    _ = (L : ℝ) * (4 * (r : ℝ) * ε) +
          C_poly * (t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2 +
          (29 ^ (2 * r + 1) + 1) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p *
            ((B : ℝ) * p) ^ (2 * r) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, hs1, hs2]

end Helpers

/-! ### 2. Theorem 4.5 (Uniform Rate) and Theorem 4.4 (Fr\'echet Limit) -/

section MainTheorems

private lemma thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_large {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ), N₀ ≤ N →
      ∀ {y : ℝ}, 1 / (2 * Real.log (N : ℝ)) ≤ y →
        |(thetaGaussMeasure m).real
            {x : ℝ | (thetaMaxDigit m N x : ℝ) <
              (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
          Real.exp (-1 / y)| ≤
        C * (N : ℝ) ^ (-δ) := by
  let β : ℝ := (1 + δ) / 2
  have hδβ : δ < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 := by dsimp only [β]; linarith
  have hβ_pos : 0 < β := lt_trans hδ0 hδβ
  let r : ℕ := Nat.ceil (2 / (1 - δ)) + 1
  have hr1 : 1 ≤ r := by omega
  have h2r_exp : 2 ≤ (2 * (r : ℝ)) * (1 - β) := by
    have hr_ge : 2 / (1 - δ) ≤ (r : ℝ) :=
      (Nat.le_ceil (2 / (1 - δ))).trans (by exact_mod_cast Nat.le_succ _)
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hmul := (div_le_iff₀ h1δ_pos).mp hr_ge
    have h1β : 1 - β = (1 - δ) / 2 := by dsimp only [β]; ring
    rw [h1β]; linarith
  have hq_neg_pos : 0 < -Real.log thetaPsiRateMax :=
    neg_pos.mpr (Real.log_neg thetaPsiRateMax_pos thetaPsiRateMax_lt_one)
  have hq_ne : Real.log thetaPsiRateMax ≠ 0 :=
    (Real.log_neg thetaPsiRateMax_pos thetaPsiRateMax_lt_one).ne
  let c_t : ℝ := 7 / (-Real.log thetaPsiRateMax)
  have hct_pos : 0 < c_t := by positivity
  let C_poly : ℝ := ∑ k ∈ Finset.Icc 2 (2 * r),
    ((k : ℝ) ^ 2 + (k : ℝ) + (k : ℝ) * 29 ^ k)
  have hCpoly_nn : 0 ≤ C_poly := Finset.sum_nonneg fun _ _ ↦ by positivity
  let C_trunc : ℝ := (29 ^ (2 * r + 1) + 1) * 2 ^ (2 * r + 1)
  let C_gap : ℝ := 2 * (c_t + 2) * 3
  have h_N₀_rpow : ∀ᶠ N : ℕ in atTop,
      2 ≤ (N : ℝ) ^ β ∧
      2 * (N : ℝ) ^ (β - 1) * Real.log (N : ℝ) ≤ 1 ∧
      (2 * r : ℝ) * (28 * (N : ℝ) ^ (-(7 : ℝ))) ≤ 1 ∧
      (c_t + 2) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (β - δ) ≤ 1 ∧
      (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 - δ) ≤ 1 ∧
      (Real.log (N : ℝ)) ^ (2 * r + 1) / (N : ℝ) ^ (2 * (r : ℝ) * (1 - β) - δ) ≤ 1 ∧
      28 * (N : ℝ) ^ (-(6 : ℝ)) ≤ 1 ∧
      1 < Real.log (N : ℝ) ∧
      3 ≤ N := by
    have ht_nat : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ β :=
      ((tendsto_rpow_atTop hβ_pos).comp ht_nat).eventually_ge_atTop 2
    have h2 : ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) ^ (β - 1) * Real.log (N : ℝ) ≤ 1 := by
      have hlo := ((_root_.isLittleO_log_rpow_atTop (by linarith : 0 < 1 - β)).comp_tendsto
        ht_nat).tendsto_div_nhds_zero
      have hm2 : Tendsto (fun N : ℕ ↦ 2 * (Real.log (N : ℝ) / (N : ℝ) ^ (1 - β))) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using hlo.const_mul 2
      filter_upwards [hm2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        eventually_ge_atTop 1] with N hlt hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      calc 2 * (N : ℝ) ^ (β - 1) * Real.log (N : ℝ)
          = 2 * (Real.log (N : ℝ) / (N : ℝ) ^ (1 - β)) := by
            rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hN_pos.le]; ring
        _ ≤ 1 := hlt.le
    have h3 : ∀ᶠ N : ℕ in atTop, (2 * r : ℝ) * (28 * (N : ℝ) ^ (-(7 : ℝ))) ≤ 1 := by
      have ht0 : Tendsto (fun N : ℕ ↦ (2 * r : ℝ) * (28 * (N : ℝ) ^ (-(7 : ℝ))))
          atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_assoc, mul_zero] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7)).comp ht_nat).const_mul
            (2 * r * 28 : ℝ)
      exact (ht0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    have h4 : ∀ᶠ N : ℕ in atTop,
        (c_t + 2) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (β - δ) ≤ 1 := by
      have hlo := ((_root_.isLittleO_log_rpow_rpow_atTop (2 : ℝ)
        (by linarith : 0 < β - δ)).comp_tendsto ht_nat).tendsto_div_nhds_zero
      have hmc : Tendsto (fun N : ℕ ↦
          (c_t + 2) * (Real.log (N : ℝ) ^ 2 / (N : ℝ) ^ (β - δ))) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, Real.rpow_two, mul_zero] using hlo.const_mul (c_t + 2)
      filter_upwards [hmc.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        eventually_ge_atTop 2] with N hlt _
      simpa only [mul_div_assoc] using hlt.le
    have h5 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 - δ) ≤ 1 := by
      have hlo := ((_root_.isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ)
        (by linarith : 0 < 1 - δ)).comp_tendsto ht_nat).tendsto_div_nhds_zero
      filter_upwards [hlo.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        eventually_ge_atTop 2] with N hlt _
      simpa only [Function.comp_apply, Real.rpow_natCast] using hlt.le
    have h6 : ∀ᶠ N : ℕ in atTop,
        (Real.log (N : ℝ)) ^ (2 * r + 1) / (N : ℝ) ^ (2 * (r : ℝ) * (1 - β) - δ) ≤ 1 := by
      have hpos : 0 < 2 * (r : ℝ) * (1 - β) - δ := by linarith
      have hlo := ((_root_.isLittleO_log_rpow_rpow_atTop ((2 * r + 1 : ℕ) : ℝ)
        hpos).comp_tendsto ht_nat).tendsto_div_nhds_zero
      filter_upwards [hlo.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        eventually_ge_atTop 2] with N hlt _
      simpa only [Function.comp_apply, Real.rpow_natCast] using hlt.le
    have h7 : ∀ᶠ N : ℕ in atTop, 28 * (N : ℝ) ^ (-(6 : ℝ)) ≤ 1 := by
      have ht0 : Tendsto (fun N : ℕ ↦ 28 * (N : ℝ) ^ (-(6 : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6)).comp ht_nat).const_mul 28
      exact (ht0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    have h8 : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) := by
      have hexp3 : Real.exp 1 < 3 := by
        have hb := Real.exp_bound (x := (1 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
        norm_num [Nat.factorial] at hb
        linarith [(abs_le.mp hb).2]
      filter_upwards [eventually_ge_atTop 3] with N hN3
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp3 (by exact_mod_cast hN3))
    exact h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and
      (eventually_ge_atTop 3))))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_N₀_rpow
  refine ⟨max N₀ 3, le_max_right _ _,
    C_gap + 56 + 112 * (r : ℝ) + 4 * C_poly * (c_t + 2) + C_trunc + C_gap + 6, by positivity, ?_⟩
  intro m hm N hN y hy
  obtain ⟨hB2, hBp_le, hre_le, hlog2_le, hlog3_le, hlog2r_le, h28_le, hlog_gt1, hN3⟩ :=
    hN₀ N (le_trans (le_max_left _ _) hN)
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hlogθ_pos : 0 < Real.log (1 + (thetaParam m) ^ 2) := log_one_add_thetaParam_sq_pos hm
  let T : ℝ := (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)
  have hT_pos : 0 < T := by positivity
  let w : ℕ := Nat.ceil T
  have hw_pos : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hT_pos).ne'
  have hset_eq : {x : ℝ | (thetaMaxDigit m N x : ℝ) < T} =
      {x : ℝ | thetaMaxDigit m N x < w} := by
    ext x; simp only [Set.mem_ofPred_eq, w]; exact Nat.lt_ceil.symm
  by_cases hwm : w < m
  · have h_empty : (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m |
        (thetaMaxDigit m N x : ℝ) < T} = 0 := by
      have hsub : {x ∈ thetaIrrationalSet m | (thetaMaxDigit m N x : ℝ) < T} = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, iff_false, not_and]
        intro hx hlt
        have hlt_w : thetaMaxDigit m N x < w := Nat.lt_ceil.mpr hlt
        have hm1 : m ≤ thetaDigit m x 1 :=
          (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx 1 le_rfl
        have h1L : thetaDigit m x 1 ≤ thetaMaxDigit m N x :=
          thetaDigit_le_thetaMaxDigit x le_rfl (by omega)
        omega
      rw [hsub, measureReal_empty]
    rw [← thetaGaussMeasure_real_inter_thetaIrrationalSet_eq hm _, h_empty, zero_sub, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    have hT_lt_m : T ≤ (m : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast hwm.le)
    have hy_inv_ge : (N : ℝ) ≤ 1 / y := by
      have hm_log_le : (m : ℝ) * Real.log (1 + (thetaParam m) ^ 2) ≤ 1 :=
        natCast_mul_log_one_add_thetaParam_sq_le_one hm
      have h1 : (N : ℝ) * y ≤ (m : ℝ) * Real.log (1 + (thetaParam m) ^ 2) := by
        simpa [T] using (div_le_iff₀ hlogθ_pos).mp hT_lt_m
      exact (le_div_iff₀ hy_pos).mpr (h1.trans hm_log_le)
    have hN_ge_log : δ * Real.log (N : ℝ) ≤ (N : ℝ) := by
      have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) :=
        Real.log_le_sub_one_of_pos hN_pos |>.trans (by linarith)
      nlinarith
    calc Real.exp (-1 / y)
        ≤ Real.exp (-(N : ℝ)) := by rw [neg_div]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-δ * Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (N : ℝ) ^ (-δ) := by
          rw [Real.rpow_def_of_pos hN_pos, mul_comm]
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hN_pos.le _) (by
          have : 0 ≤ C_gap + 56 + 112 * (r : ℝ) + 4 * C_poly * (c_t + 2) + C_trunc + C_gap := by
            positivity
          linarith)
  · push Not at hwm
    let p := thetaDigitTailProb m w
    have hp_pos : 0 < p := thetaDigitTailProb_pos hm hw_pos
    obtain ⟨hp_le_log, hNp_sub_invy⟩ :=
      thetaMaxDigit_tailProb_sub_inv_le hm (by omega : 1 ≤ N) hlogN_pos hy
    let B : ℕ := Nat.floor ((N : ℝ) ^ β)
    have hB_le_rpow : (B : ℝ) ≤ (N : ℝ) ^ β := Nat.floor_le (by positivity)
    have hB_ge_half : (N : ℝ) ^ β / 2 ≤ (B : ℝ) := by
      have hlt : (N : ℝ) ^ β < (B : ℝ) + 1 := Nat.lt_floor_add_one _
      have hB_pos : 0 < B := Nat.floor_pos.mpr (by linarith)
      have h1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
      linarith
    have hB1 : 1 ≤ B := Nat.floor_pos.mpr (by linarith)
    let t : ℕ := Nat.ceil (c_t * Real.log (N : ℝ)) + 1
    have ht1 : 1 ≤ t := by omega
    have ht_le : (t : ℝ) ≤ (c_t + 2) * Real.log (N : ℝ) := by
      have hceil : (Nat.ceil (c_t * Real.log (N : ℝ)) : ℝ) < c_t * Real.log (N : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have ht_cast : (t : ℝ) = (Nat.ceil (c_t * Real.log (N : ℝ)) : ℝ) + 1 := by simp [t]
      linarith [hlog_gt1]
    have hε_le_N7 : 28 * thetaPsiRateMax ^ t ≤ 28 * (N : ℝ) ^ (-(7 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hlog_q_le : c_t * Real.log (N : ℝ) ≤ (t : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (c_t * Real.log (N : ℝ)) ≤ t))
      have h1 : Real.log thetaPsiRateMax * (t : ℝ) ≤
          Real.log thetaPsiRateMax * (c_t * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonpos_left hlog_q_le (Real.log_nonpos thetaPsiRateMax_pos.le
          thetaPsiRateMax_lt_one.le)
      have h2 : Real.log thetaPsiRateMax * (c_t * Real.log (N : ℝ)) = -7 * Real.log (N : ℝ) := by
        dsimp only [c_t]; field_simp [hq_ne]
      rw [← Real.rpow_natCast thetaPsiRateMax t, Real.rpow_def_of_pos thetaPsiRateMax_pos,
        Real.rpow_def_of_pos hN_pos, mul_comm (Real.log thetaPsiRateMax)]
      exact Real.exp_le_exp.mpr (by linarith)
    let P := B + t
    let L := (N + P - 1) / P
    let I : ℕ → Finset ℕ := fun j ↦ Finset.Icc (j * P + 1) (min (j * P + B) N)
    obtain ⟨hL1, hL_ub, hI_props, h_gap_card, h_disj, h_bi_sub⟩ :=
      block_partition_props (by omega : 1 ≤ N) hB1 ht1
    let E : ℕ → Set ℝ := fun j ↦ ⋂ n ∈ I j, {x : ℝ | thetaDigit m x n < w}
    have hBN_inter : {x : ℝ | thetaMaxDigit m N x < w} ⊆ ⋂ j ∈ Finset.range L, E j := by
      intro x hx; simp only [Set.mem_iInter, Set.mem_ofPred_eq, E]
      intro j hj n hn
      have hn' := (hI_props j hj).2.2 n hn
      exact lt_of_le_of_lt (thetaDigit_le_thetaMaxDigit x hn'.1 hn'.2) hx
    have h_diff_sub : (⋂ j ∈ Finset.range L, E j) \ {x : ℝ | thetaMaxDigit m N x < w} ⊆
        ⋃ n ∈ Finset.Icc 1 N \ (Finset.range L).biUnion I, {x : ℝ | w ≤ thetaDigit m x n} := by
      intro x ⟨hxE, hnot⟩
      have hex : ∃ n, 1 ≤ n ∧ n ≤ N ∧ w ≤ thetaDigit m x n := by
        by_contra hall; push Not at hall
        exact hnot ((thetaMaxDigit_lt_iff x hw_pos).mpr hall)
      obtain ⟨n, hn1, hnN, hwn⟩ := hex
      have hnot_bi : n ∉ (Finset.range L).biUnion I := fun hmem ↦ by
        obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hmem
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, E] at hxE
        linarith [hxE j hj n hnj]
      exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩,
        hnot_bi⟩, hwn⟩
    have hgap_mul_p : ((Finset.Icc 1 N \ (Finset.range L).biUnion I).card : ℝ) * p ≤
        C_gap * (N : ℝ) ^ (-δ) := by
      have hL_real : (L : ℝ) ≤ (N : ℝ) / (B : ℝ) + 1 := by
        have h1 : (L : ℝ) ≤ ((N / B + 1 : ℕ) : ℝ) := by exact_mod_cast hL_ub
        have h2 : ((N / B : ℕ) : ℝ) ≤ (N : ℝ) / (B : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
          exact_mod_cast Nat.div_mul_le_self N B
        push_cast at h1; linarith
      have hgap_real :
          ((Finset.Icc 1 N \ (Finset.range L).biUnion I).card : ℝ) ≤ (L : ℝ) * (t : ℝ) := by
        exact_mod_cast h_gap_card
      have h_N_div_B : (N : ℝ) / (B : ℝ) + 1 ≤ 3 * (N : ℝ) ^ (1 - β) := by
        have hN_div_le : (N : ℝ) / (B : ℝ) ≤ 2 * (N : ℝ) ^ (1 - β) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
          calc (N : ℝ) = (N : ℝ) ^ (1 - β) * (N : ℝ) ^ β := by
                rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
            _ = 2 * (N : ℝ) ^ (1 - β) * ((N : ℝ) ^ β / 2) := by ring
            _ ≤ 2 * (N : ℝ) ^ (1 - β) * (B : ℝ) :=
                mul_le_mul_of_nonneg_left hB_ge_half (by positivity)
        have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (1 - β) := Real.one_le_rpow hN_ge1 (by linarith)
        linarith
      calc ((Finset.Icc 1 N \ (Finset.range L).biUnion I).card : ℝ) * p
          ≤ (L : ℝ) * (t : ℝ) * p := mul_le_mul_of_nonneg_right hgap_real hp_pos.le
        _ ≤ (3 * (N : ℝ) ^ (1 - β)) * ((c_t + 2) * Real.log (N : ℝ)) *
              (2 * Real.log (N : ℝ) / (N : ℝ)) :=
            mul_le_mul (mul_le_mul (hL_real.trans h_N_div_B) ht_le (by positivity) (by positivity))
              hp_le_log hp_pos.le (by positivity)
        _ = 2 * 3 * ((c_t + 2) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (β - δ)) * (N : ℝ) ^ (-δ) := by
            rw [Real.rpow_sub hN_pos, Real.rpow_one, Real.rpow_sub hN_pos, Real.rpow_neg hN_pos.le]
            field_simp [hN_pos.ne']
        _ ≤ C_gap * (N : ℝ) ^ (-δ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
            have := mul_le_mul_of_nonneg_left hlog2_le (by norm_num : (0 : ℝ) ≤ 2 * 3)
            dsimp only [C_gap]; linarith
    have h_gap_err : |(thetaGaussMeasure m).real {x : ℝ | thetaMaxDigit m N x < w} -
        (thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j)| ≤ C_gap * (N : ℝ) ^ (-δ) := by
      have h_le : (thetaGaussMeasure m).real {x : ℝ | thetaMaxDigit m N x < w} ≤
          (thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) :=
        measureReal_mono hBN_inter
      have h_diff_le : (thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) -
          (thetaGaussMeasure m).real {x : ℝ | thetaMaxDigit m N x < w} ≤
          ((Finset.Icc 1 N \ (Finset.range L).biUnion I).card : ℝ) * p := by
        have h1 : (thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) ≤
            (thetaGaussMeasure m).real {x : ℝ | thetaMaxDigit m N x < w} +
              (thetaGaussMeasure m).real
                ((⋂ j ∈ Finset.range L, E j) \ {x : ℝ | thetaMaxDigit m N x < w}) := by
          have hsub : (⋂ j ∈ Finset.range L, E j) ⊆
              {x : ℝ | thetaMaxDigit m N x < w} ∪
                ((⋂ j ∈ Finset.range L, E j) \ {x : ℝ | thetaMaxDigit m N x < w}) :=
            fun x hx ↦ by
              by_cases h : x ∈ {x : ℝ | thetaMaxDigit m N x < w}
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩
          exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
        have h2 : (thetaGaussMeasure m).real
            ((⋂ j ∈ Finset.range L, E j) \ {x : ℝ | thetaMaxDigit m N x < w}) ≤
            ∑ n ∈ Finset.Icc 1 N \ (Finset.range L).biUnion I,
              (thetaGaussMeasure m).real {x : ℝ | w ≤ thetaDigit m x n} :=
          (measureReal_mono h_diff_sub (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le _ _)
        have h3 : (∑ n ∈ Finset.Icc 1 N \ (Finset.range L).biUnion I,
              (thetaGaussMeasure m).real {x : ℝ | w ≤ thetaDigit m x n}) =
            ((Finset.Icc 1 N \ (Finset.range L).biUnion I).card : ℝ) * p := by
          have : ∀ n ∈ Finset.Icc 1 N \ (Finset.range L).biUnion I,
              (thetaGaussMeasure m).real {x : ℝ | w ≤ thetaDigit m x n} = p := fun n hn ↦
            thetaGaussMeasure_real_thetaDigit_ge_univ hm
              (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1 hwm
          rw [Finset.sum_congr rfl this]; simp
        linarith
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_le)]
      exact h_diff_le.trans hgap_mul_p
    let ε := 28 * thetaPsiRateMax ^ t
    have hε_nn : 0 ≤ ε := mul_nonneg (by norm_num) (pow_nonneg thetaPsiRateMax_pos.le _)
    have hL_real_N : (L : ℝ) ≤ (N : ℝ) := by
      have hP_pos : 0 < P := by omega
      have hNP : N ≤ N * P := Nat.le_mul_of_pos_right N hP_pos
      have : L ≤ N := by
        calc L = (N + P - 1) / P := rfl
          _ ≤ (N * P + (P - 1)) / P := Nat.div_le_div_right (by omega)
          _ = N := by
              rw [mul_comm N P, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt (by omega), add_zero]
      exact_mod_cast this
    have h_inter_err : |(thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j) -
        ∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j)| ≤ 56 * (N : ℝ) ^ (-δ) := by
      have h1 := block_inter_prob_sub_prod_le hm hB1 ht1 (B := B) (L := L) (N := N) (w := w)
      have hLε : (L : ℝ) * ε ≤ 1 := by
        calc (L : ℝ) * ε
            ≤ (N : ℝ) * (28 * (N : ℝ) ^ (-(7 : ℝ))) :=
              mul_le_mul hL_real_N hε_le_N7 hε_nn hN_pos.le
          _ = 28 * (N : ℝ) ^ (-(6 : ℝ)) := by
              rw [show (-(7 : ℝ)) = -1 + (-(6 : ℝ)) by norm_num, Real.rpow_add hN_pos,
                Real.rpow_neg_one]; field_simp [hN_pos.ne']
          _ ≤ 1 := h28_le
      have h_pow_le := one_add_pow_sub_one_le hε_nn hLε
      have h_rpow_le : (N : ℝ) ^ (-(6 : ℝ)) ≤ (N : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      calc _ ≤ (1 + ε) ^ L - 1 := h1
        _ ≤ 2 * (L : ℝ) * ε := h_pow_le
        _ ≤ 2 * (N : ℝ) * (28 * (N : ℝ) ^ (-(7 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_real_N (by norm_num)) hε_le_N7 hε_nn
              (by positivity)
        _ = 56 * (N : ℝ) ^ (-(6 : ℝ)) := by
            rw [show (-(7 : ℝ)) = -1 + (-(6 : ℝ)) by norm_num, Real.rpow_add hN_pos,
              Real.rpow_neg_one]; field_simp [hN_pos.ne']; norm_num
        _ ≤ 56 * (N : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_left h_rpow_le (by norm_num)
    have hBp_prod_le : (B : ℝ) * p ≤ 1 := by
      calc (B : ℝ) * p ≤ (N : ℝ) ^ β * (2 * Real.log (N : ℝ) / (N : ℝ)) :=
            mul_le_mul hB_le_rpow hp_le_log hp_pos.le (by positivity)
        _ = 2 * (N : ℝ) ^ (β - 1) * Real.log (N : ℝ) := by
            rw [Real.rpow_sub hN_pos, Real.rpow_one]; ring
        _ ≤ 1 := hBp_le
    have hre_blk : (2 * r : ℝ) * ε ≤ 1 :=
      (mul_le_mul_of_nonneg_left hε_le_N7 (by positivity)).trans hre_le
    have h_block_sum_card : ∑ j ∈ Finset.range L, (I j).card =
        ((Finset.range L).biUnion I).card := (Finset.card_biUnion h_disj).symm
    have h_sum_b_le_N : ∑ j ∈ Finset.range L, ((I j).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast h_block_sum_card ▸ (Finset.card_le_card h_bi_sub).trans (by simp)
    have h_prod_raw := block_prod_sub_exp_prod_le hm hwm hr1 ht1 I
      (fun j hj ↦ ⟨(hI_props j hj).1, (hI_props j hj).2.1, fun n hn ↦
        ((hI_props j hj).2.2 n hn).1⟩) hBp_prod_le hre_blk
    dsimp only at h_prod_raw
    have ht1_bd : (L : ℝ) * (4 * (r : ℝ) * ε) ≤ 112 * (r : ℝ) * (N : ℝ) ^ (-δ) := by
      have h_rpow : (N : ℝ) ^ (-(6 : ℝ)) ≤ (N : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      calc (L : ℝ) * (4 * (r : ℝ) * ε)
          ≤ (N : ℝ) * (4 * (r : ℝ) * (28 * (N : ℝ) ^ (-(7 : ℝ)))) :=
            mul_le_mul hL_real_N (mul_le_mul_of_nonneg_left hε_le_N7 (by positivity))
              (by positivity) hN_pos.le
        _ = 112 * (r : ℝ) * (N : ℝ) ^ (-(6 : ℝ)) := by
            rw [show (-(7 : ℝ)) = -1 + (-(6 : ℝ)) by norm_num, Real.rpow_add hN_pos,
              Real.rpow_neg_one]; field_simp [hN_pos.ne']; ring
        _ ≤ 112 * (r : ℝ) * (N : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_left h_rpow (by positivity)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range L, ((I j).card : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have ht2_bd : C_poly * (t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2 ≤
        4 * C_poly * (c_t + 2) * (N : ℝ) ^ (-δ) := by
      have hp2 : p ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ 2 := by
        have hsq : (2 * Real.log (N : ℝ) / (N : ℝ)) ^ 2 =
            4 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ 2 := by ring
        exact (pow_le_pow_left₀ hp_pos.le hp_le_log 2).trans_eq hsq
      have ht_rhs_nn : 0 ≤ (c_t + 2) * Real.log (N : ℝ) := mul_nonneg (by linarith) hlogN_pos.le
      have h_inner : (t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2 ≤
          4 * (c_t + 2) * (N : ℝ) ^ (-δ) := by
        calc (t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2
            ≤ ((c_t + 2) * Real.log (N : ℝ)) * (N : ℝ) *
                (4 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ 2) :=
              mul_le_mul (mul_le_mul ht_le h_sum_b_le_N hsum_nn ht_rhs_nn) hp2
                (sq_nonneg p) (mul_nonneg ht_rhs_nn hN_pos.le)
          _ = 4 * (c_t + 2) * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 - δ)) *
                (N : ℝ) ^ (-δ) := by
              rw [Real.rpow_sub hN_pos, Real.rpow_one, Real.rpow_neg hN_pos.le]
              field_simp [hN_pos.ne']
          _ ≤ 4 * (c_t + 2) * 1 * (N : ℝ) ^ (-δ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog3_le (mul_nonneg (by norm_num) (by linarith)))
                (Real.rpow_nonneg hN_pos.le _)
          _ = 4 * (c_t + 2) * (N : ℝ) ^ (-δ) := by rw [mul_one]
      have h_assoc : C_poly * (t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2 =
          C_poly * ((t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2) := by
        rw [mul_assoc C_poly (t : ℝ), mul_assoc C_poly ((t : ℝ) * _)]
      calc C_poly * (t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2
          = C_poly * ((t : ℝ) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p ^ 2) := h_assoc
        _ ≤ C_poly * (4 * (c_t + 2) * (N : ℝ) ^ (-δ)) :=
            mul_le_mul_of_nonneg_left h_inner hCpoly_nn
        _ = 4 * C_poly * (c_t + 2) * (N : ℝ) ^ (-δ) := by
            rw [← mul_assoc, mul_left_comm C_poly 4, ← mul_assoc 4 C_poly]
    have ht3_bd : (29 ^ (2 * r + 1) + 1) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p *
          ((B : ℝ) * p) ^ (2 * r) ≤ C_trunc * (N : ℝ) ^ (-δ) := by
      have h29_nn : (0 : ℝ) ≤ 29 ^ (2 * r + 1) + 1 :=
        add_nonneg (pow_nonneg (by norm_num) _) zero_le_one
      have hBp_rpow : ((B : ℝ) * p) ^ (2 * r) ≤
          (2 * (N : ℝ) ^ (β - 1) * Real.log (N : ℝ)) ^ (2 * r) := by
        refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg B) hp_pos.le) ?_ _
        calc (B : ℝ) * p ≤ (N : ℝ) ^ β * (2 * Real.log (N : ℝ) / (N : ℝ)) :=
              mul_le_mul hB_le_rpow hp_le_log hp_pos.le (Real.rpow_nonneg hN_pos.le _)
          _ = 2 * (N : ℝ) ^ (β - 1) * Real.log (N : ℝ) := by
              rw [Real.rpow_sub hN_pos, Real.rpow_one]; ring
      have h_inner : (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p * ((B : ℝ) * p) ^ (2 * r) ≤
          2 ^ (2 * r + 1) * (N : ℝ) ^ (-δ) := by
        have hrhs_nn : 0 ≤ (N : ℝ) * (2 * Real.log (N : ℝ) / (N : ℝ)) :=
          mul_nonneg hN_pos.le (div_nonneg (mul_nonneg (by norm_num) hlogN_pos.le) hN_pos.le)
        calc (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p * ((B : ℝ) * p) ^ (2 * r)
            ≤ (N : ℝ) * (2 * Real.log (N : ℝ) / (N : ℝ)) *
                (2 * (N : ℝ) ^ (β - 1) * Real.log (N : ℝ)) ^ (2 * r) :=
              mul_le_mul (mul_le_mul h_sum_b_le_N hp_le_log hp_pos.le hN_pos.le) hBp_rpow
                (pow_nonneg (mul_nonneg (Nat.cast_nonneg B) hp_pos.le) _) hrhs_nn
          _ = (2 : ℝ) ^ (2 * r + 1) * ((Real.log (N : ℝ)) ^ (2 * r + 1) /
                (N : ℝ) ^ (2 * (r : ℝ) * (1 - β) - δ)) * (N : ℝ) ^ (-δ) := by
              have hrp : ((N : ℝ) ^ (β - 1)) ^ (2 * r) =
                  ((N : ℝ) ^ (2 * (r : ℝ) * (1 - β)))⁻¹ := by
                rw [← Real.rpow_natCast ((N : ℝ) ^ (β - 1)) (2 * r),
                  ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
                congr 1; push_cast; ring
              rw [mul_pow, mul_pow, hrp, Real.rpow_sub hN_pos,
                Real.rpow_neg hN_pos.le, pow_succ]
              field_simp [hN_pos.ne']; ring
          _ ≤ (2 : ℝ) ^ (2 * r + 1) * 1 * (N : ℝ) ^ (-δ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog2r_le (pow_nonneg (by norm_num) _))
                (Real.rpow_nonneg hN_pos.le _)
          _ = (2 : ℝ) ^ (2 * r + 1) * (N : ℝ) ^ (-δ) := by rw [mul_one]
      have h_assoc3 : (29 ^ (2 * r + 1) + 1) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p *
              ((B : ℝ) * p) ^ (2 * r) =
          (29 ^ (2 * r + 1) + 1) *
            ((∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p * ((B : ℝ) * p) ^ (2 * r)) := by
        rw [mul_assoc (29 ^ (2 * r + 1) + 1) (∑ j ∈ Finset.range L, ((I j).card : ℝ)),
          mul_assoc (29 ^ (2 * r + 1) + 1) ((∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p)]
      calc (29 ^ (2 * r + 1) + 1) * (∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p *
              ((B : ℝ) * p) ^ (2 * r)
          = (29 ^ (2 * r + 1) + 1) *
              ((∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p * ((B : ℝ) * p) ^ (2 * r)) := h_assoc3
        _ ≤ (29 ^ (2 * r + 1) + 1) * ((2 : ℝ) ^ (2 * r + 1) * (N : ℝ) ^ (-δ)) :=
            mul_le_mul_of_nonneg_left h_inner h29_nn
        _ = C_trunc * (N : ℝ) ^ (-δ) := by
            dsimp only [C_trunc]; rw [← mul_assoc]
    have h_prod_err : |∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j) -
        ∏ j ∈ Finset.range L, Real.exp (-(((I j).card : ℝ) * p))| ≤
        (112 * (r : ℝ) + 4 * C_poly * (c_t + 2) + C_trunc) * (N : ℝ) ^ (-δ) := by
      linarith only [h_prod_raw, ht1_bd, ht2_bd, ht3_bd]
    have h_exp_err : |∏ j ∈ Finset.range L, Real.exp (-(((I j).card : ℝ) * p)) -
        Real.exp (-1 / y)| ≤ (C_gap + 6) * (N : ℝ) ^ (-δ) := by
      have hprod_exp : ∏ j ∈ Finset.range L, Real.exp (-(((I j).card : ℝ) * p)) =
          Real.exp (-(∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.sum_neg_distrib, neg_mul, Finset.sum_mul]
      rw [hprod_exp, show -(∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p =
        -((∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p) by ring,
        show (-1 / y : ℝ) = -(1 / y) by ring]
      have h_sub_le : |(∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p - 1 / y| ≤
          (C_gap + 6) * (N : ℝ) ^ (-δ) := by
        have h_diff_cards : (N : ℝ) - ∑ j ∈ Finset.range L, ((I j).card : ℝ) =
            ((Finset.Icc 1 N \ (Finset.range L).biUnion I).card : ℝ) := by
          have hcard_sdiff : (Finset.Icc 1 N \ (Finset.range L).biUnion I).card +
              ((Finset.range L).biUnion I).card = (Finset.Icc 1 N).card :=
            Finset.card_sdiff_add_card_eq_card h_bi_sub
          have hcast : (((Finset.Icc 1 N \ (Finset.range L).biUnion I).card : ℝ) +
              (((Finset.range L).biUnion I).card : ℝ)) = ((Finset.Icc 1 N).card : ℝ) := by
            exact_mod_cast hcard_sdiff
          have hN_card : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by simp [Nat.card_Icc]
          have hsum_cast : (∑ j ∈ Finset.range L, ((I j).card : ℝ)) =
              (((Finset.range L).biUnion I).card : ℝ) := by
            rw [← h_block_sum_card]; push_cast; rfl
          linarith only [hcast, hN_card, hsum_cast]
        have htri : |(∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p - 1 / y| ≤
            |(∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p - (N : ℝ) * p| +
              |(N : ℝ) * p - 1 / y| := abs_sub_le _ _ _
        have hpart1 : |(∑ j ∈ Finset.range L, ((I j).card : ℝ)) * p - (N : ℝ) * p| ≤
            C_gap * (N : ℝ) ^ (-δ) := by
          rw [abs_sub_comm, ← sub_mul, h_diff_cards,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp_pos.le)]
          exact hgap_mul_p
        have hpart2 : |(N : ℝ) * p - 1 / y| ≤ 6 * (N : ℝ) ^ (-δ) := by
          have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 3 := by
            have hsq_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
            calc (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 2 * 1 := (mul_one _).symm
              _ ≤ (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) :=
                  mul_le_mul_of_nonneg_left hlog_gt1.le hsq_nn
              _ = (Real.log (N : ℝ)) ^ 3 := by ring
          have h6log_le : 6 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
              6 * (Real.log (N : ℝ)) ^ 3 / (N : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_sq_le (by norm_num)) hN_pos.le
          have hpow_split : 6 * (Real.log (N : ℝ)) ^ 3 / (N : ℝ) =
              6 * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 - δ)) * (N : ℝ) ^ (-δ) := by
            rw [Real.rpow_sub hN_pos, Real.rpow_one, Real.rpow_neg hN_pos.le]
            field_simp [hN_pos.ne']
          have h6_bound : 6 * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 - δ)) * (N : ℝ) ^ (-δ) ≤
              6 * (N : ℝ) ^ (-δ) := by
            calc 6 * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 - δ)) * (N : ℝ) ^ (-δ)
                ≤ 6 * 1 * (N : ℝ) ^ (-δ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hlog3_le (by norm_num))
                    (Real.rpow_nonneg hN_pos.le _)
              _ = 6 * (N : ℝ) ^ (-δ) := by ring
          exact hNp_sub_invy.trans (h6log_le.trans (hpow_split.le.trans h6_bound))
        linarith only [htri, hpart1, hpart2, add_mul C_gap 6 ((N : ℝ) ^ (-δ))]
      exact (abs_exp_neg_sub_exp_neg_le (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        hp_pos.le) (by positivity)).trans h_sub_le
    rw [show {x : ℝ | (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} =
        {x : ℝ | thetaMaxDigit m N x < w} from hset_eq]
    have htri1 := abs_sub_le
      ((thetaGaussMeasure m).real {x : ℝ | thetaMaxDigit m N x < w})
      ((thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j)) (Real.exp (-1 / y))
    have htri2 := abs_sub_le
      ((thetaGaussMeasure m).real (⋂ j ∈ Finset.range L, E j))
      (∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j)) (Real.exp (-1 / y))
    have htri3 := abs_sub_le
      (∏ j ∈ Finset.range L, (thetaGaussMeasure m).real (E j))
      (∏ j ∈ Finset.range L, Real.exp (-(((I j).card : ℝ) * p))) (Real.exp (-1 / y))
    linarith only [htri1, htri2, htri3, h_gap_err, h_inter_err, h_prod_err, h_exp_err]

/-- **Theorem 4.5 (`Th.4.5`, `(4.11)`, exact `\exp(-(\log N))^\delta` form)**:
for every `0 < δ < 1`, there exists a constant `C > 0` depending exclusively on `δ` such that for
all `1 ≤ m`, `1 ≤ N`, and `y > 0`,
`|(thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m | L_N(x) < N * y / log(1 + θ_m^2)} -
  exp(-1 / y)| ≤ C * (Real.exp (-Real.log N)) ^ δ`. -/
theorem thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      |(thetaGaussMeasure m).real
          {x ∈ thetaIrrationalSet m |
            (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
        Real.exp (-1 / y)| ≤
      C * (Real.exp (-Real.log (N : ℝ))) ^ δ := by
  obtain ⟨N₀, hN₀3, C₀, hC₀_pos, h_large⟩ :=
    thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_large hδ0 hδ1
  let C : ℝ := max (C₀ + 1) ((N₀ : ℝ) ^ δ)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {m} hm N hN {y} hy ↦ ?_⟩
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow_eq : (Real.exp (-Real.log (N : ℝ))) ^ δ = (N : ℝ) ^ (-δ) := by
    rw [Real.exp_neg, Real.exp_log hN_pos, Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le]
  rw [hpow_eq, thetaGaussMeasure_real_inter_thetaIrrationalSet_eq hm _]
  by_cases hN_ge : N₀ ≤ N
  · have hN3 : 3 ≤ N := hN₀3.trans hN_ge
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    by_cases hy_ge : 1 / (2 * Real.log (N : ℝ)) ≤ y
    · exact (h_large hm N hN_ge hy_ge).trans (mul_le_mul_of_nonneg_right
        ((by linarith : C₀ ≤ C₀ + 1).trans (le_max_left _ _)) (Real.rpow_nonneg hN_pos.le _))
    · push Not at hy_ge
      let y₀ : ℝ := 1 / (2 * Real.log (N : ℝ))
      have hy₀_pos : 0 < y₀ := by positivity
      have hlogθ_pos : 0 < Real.log (1 + (thetaParam m) ^ 2) := log_one_add_thetaParam_sq_pos hm
      have hsub : {x : ℝ | (thetaMaxDigit m N x : ℝ) <
            (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} ⊆
          {x : ℝ | (thetaMaxDigit m N x : ℝ) <
            (N : ℝ) * y₀ / Real.log (1 + (thetaParam m) ^ 2)} := fun x hx ↦
        hx.trans (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hy_ge hN_pos) hlogθ_pos)
      have h_gam_le : (thetaGaussMeasure m).real {x : ℝ | (thetaMaxDigit m N x : ℝ) <
            (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} ≤
          (thetaGaussMeasure m).real {x : ℝ | (thetaMaxDigit m N x : ℝ) <
            (N : ℝ) * y₀ / Real.log (1 + (thetaParam m) ^ 2)} :=
        measureReal_mono hsub
      have h_large_y₀ := h_large hm N hN_ge (le_refl y₀)
      have hexp_y₀ : Real.exp (-1 / y₀) ≤ (N : ℝ) ^ (-δ) := by
        have h1 : -1 / y₀ = -2 * Real.log (N : ℝ) := by dsimp only [y₀]; field_simp
        rw [h1, Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)) (-δ)]
        exact Real.exp_le_exp.mpr (by nlinarith [hlogN_pos])
      have h_gam_bd : (thetaGaussMeasure m).real {x : ℝ | (thetaMaxDigit m N x : ℝ) <
            (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} ≤ (C₀ + 1) * (N : ℝ) ^ (-δ) := by
        have := (abs_le.mp h_large_y₀).2
        linarith
      have h_exp_bd : Real.exp (-1 / y) ≤ (C₀ + 1) * (N : ℝ) ^ (-δ) := by
        have h1 : Real.exp (-1 / y) ≤ Real.exp (-1 / y₀) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div, neg_div, neg_le_neg_iff]
          refine one_div_le_one_div_of_le hy hy_ge.le
        calc Real.exp (-1 / y) ≤ Real.exp (-1 / y₀) := h1
          _ ≤ (N : ℝ) ^ (-δ) := hexp_y₀
          _ ≤ (C₀ + 1) * (N : ℝ) ^ (-δ) :=
              le_mul_of_one_le_left (Real.rpow_nonneg hN_pos.le _) (by linarith)
      have h_nn1 : 0 ≤ (thetaGaussMeasure m).real {x : ℝ | (thetaMaxDigit m N x : ℝ) <
          (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} := measureReal_nonneg
      have h_nn2 : 0 ≤ Real.exp (-1 / y) := (Real.exp_pos _).le
      have h_abs : |(thetaGaussMeasure m).real {x : ℝ | (thetaMaxDigit m N x : ℝ) <
            (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} - Real.exp (-1 / y)| ≤
          (C₀ + 1) * (N : ℝ) ^ (-δ) := by
        rw [abs_sub_le_iff]; constructor <;> linarith
      exact h_abs.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _))
  · push Not at hN_ge
    have h_abs1 : |(thetaGaussMeasure m).real {x : ℝ | (thetaMaxDigit m N x : ℝ) <
          (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} - Real.exp (-1 / y)| ≤ 1 := by
      have h1 : (thetaGaussMeasure m).real {x : ℝ | (thetaMaxDigit m N x : ℝ) <
          (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} ≤ 1 := measureReal_le_one
      have h2 : Real.exp (-1 / y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hy.le)
      rw [abs_sub_le_iff]
      constructor <;> linarith [measureReal_nonneg (μ := thetaGaussMeasure m)
        (s := {x : ℝ | (thetaMaxDigit m N x : ℝ) <
          (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)}), (Real.exp_pos (-1 / y)).le]
    have h1_le : (1 : ℝ) ≤ (N₀ : ℝ) ^ δ * (N : ℝ) ^ (-δ) := by
      have h_le : (N : ℝ) ^ δ ≤ (N₀ : ℝ) ^ δ :=
        Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hN_ge.le) hδ0.le
      calc (1 : ℝ) = (N : ℝ) ^ δ * (N : ℝ) ^ (-δ) := by
            rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (N₀ : ℝ) ^ δ * (N : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right h_le (Real.rpow_nonneg hN_pos.le _)
    exact h_abs1.trans (h1_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hN_pos.le _)))

/-- `paperIrrationalSet m` ($\Omega = (0, \theta) \setminus \mathbb{Q}$) form of Theorem 4.5
(`(4.11)`). -/
theorem thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_sub_exp_le {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      |(thetaGaussMeasure m).real
          {x ∈ paperIrrationalSet m |
            (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
        Real.exp (-1 / y)| ≤
      C * (Real.exp (-Real.log (N : ℝ))) ^ δ := by
  obtain ⟨C, hC_pos, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_le hδ0 hδ1
  refine ⟨C, hC_pos, fun {m} hm N hN {y} hy ↦ ?_⟩
  let P : ℝ → Prop := fun x ↦
    (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)
  have h_eq : (thetaGaussMeasure m).real {x ∈ paperIrrationalSet m | P x} =
      (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m | P x} := by
    rw [thetaGaussMeasure_real_inter_paperIrrationalSet_eq hm P,
      thetaGaussMeasure_real_inter_thetaIrrationalSet_eq hm P]
  simpa only [P, h_eq] using hC hm N hN hy

/-- Full-space form of Theorem 4.5 (`(4.11)`). -/
theorem thetaGaussMeasure_real_univ_thetaMaxDigit_lt_sub_exp_le {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      |(thetaGaussMeasure m).real
          {x : ℝ |
            (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
        Real.exp (-1 / y)| ≤
      C * (Real.exp (-Real.log (N : ℝ))) ^ δ := by
  obtain ⟨C, hC_pos, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_le hδ0 hδ1
  refine ⟨C, hC_pos, fun {m} hm N hN {y} hy ↦ ?_⟩
  let P : ℝ → Prop := fun x ↦
    (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)
  have h_eq : (thetaGaussMeasure m).real {x : ℝ | P x} =
      (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m | P x} :=
    (thetaGaussMeasure_real_inter_thetaIrrationalSet_eq hm P).symm
  simpa only [P, h_eq] using hC hm N hN hy

/-- **Theorem 4.5 (`Th.4.5`, `(4.11)`, `\exp(-(\log N)^\delta)` form)**: for every `0 < δ < 1`,
there exists a constant `C > 0` depending exclusively on `δ` such that for all `1 ≤ m`, `1 ≤ N`,
and `y > 0`,
`|(thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m | L_N(x) < N * y / log(1 + θ_m^2)} -
  exp(-1 / y)| ≤ C * Real.exp (-((Real.log N) ^ δ))`. -/
theorem thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_rpow_le {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      |(thetaGaussMeasure m).real
          {x ∈ thetaIrrationalSet m |
            (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
        Real.exp (-1 / y)| ≤
      C * Real.exp (-((Real.log (N : ℝ)) ^ δ)) := by
  obtain ⟨C, hC_pos, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_le hδ0 hδ1
  refine ⟨C * Real.exp 1, by positivity, fun {m} hm N hN {y} hy ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hrpow := rpow_le_delta_mul_add_one hlog_nn hδ0 hδ1
  have hexp_le : (Real.exp (-Real.log (N : ℝ))) ^ δ ≤
      Real.exp 1 * Real.exp (-((Real.log (N : ℝ)) ^ δ)) := by
    rw [Real.exp_neg, Real.exp_log hN_pos, Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le,
      Real.rpow_def_of_pos hN_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ C * (Real.exp (-Real.log (N : ℝ))) ^ δ := hC hm N hN hy
    _ ≤ C * (Real.exp 1 * Real.exp (-((Real.log (N : ℝ)) ^ δ))) :=
        mul_le_mul_of_nonneg_left hexp_le hC_pos.le
    _ = (C * Real.exp 1) * Real.exp (-((Real.log (N : ℝ)) ^ δ)) := by ring

/-- `paperIrrationalSet m` ($\Omega = (0, \theta) \setminus \mathbb{Q}$) `\exp(-(\log N)^\delta)`
form of Theorem 4.5 (`(4.11)`). -/
theorem thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_sub_exp_rpow_le {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      |(thetaGaussMeasure m).real
          {x ∈ paperIrrationalSet m |
            (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
        Real.exp (-1 / y)| ≤
      C * Real.exp (-((Real.log (N : ℝ)) ^ δ)) := by
  obtain ⟨C, hC_pos, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_rpow_le hδ0 hδ1
  refine ⟨C, hC_pos, fun {m} hm N hN {y} hy ↦ ?_⟩
  let P : ℝ → Prop := fun x ↦
    (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)
  have h_eq : (thetaGaussMeasure m).real {x ∈ paperIrrationalSet m | P x} =
      (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m | P x} := by
    rw [thetaGaussMeasure_real_inter_paperIrrationalSet_eq hm P,
      thetaGaussMeasure_real_inter_thetaIrrationalSet_eq hm P]
  simpa only [P, h_eq] using hC hm N hN hy

/-- Full-space `\exp(-(\log N)^\delta)` form of Theorem 4.5 (`(4.11)`). -/
theorem thetaGaussMeasure_real_univ_thetaMaxDigit_lt_sub_exp_rpow_le {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      |(thetaGaussMeasure m).real
          {x : ℝ |
            (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
        Real.exp (-1 / y)| ≤
      C * Real.exp (-((Real.log (N : ℝ)) ^ δ)) := by
  obtain ⟨C, hC_pos, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_rpow_le hδ0 hδ1
  refine ⟨C, hC_pos, fun {m} hm N hN {y} hy ↦ ?_⟩
  let P : ℝ → Prop := fun x ↦
    (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)
  have h_eq : (thetaGaussMeasure m).real {x : ℝ | P x} =
      (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m | P x} :=
    (thetaGaussMeasure_real_inter_thetaIrrationalSet_eq hm P).symm
  simpa only [P, h_eq] using hC hm N hN hy

/-- `Asymptotics.IsBigO` formulation of Theorem 4.5 (`(4.11)`) with
`(Real.exp (-Real.log N)) ^ δ`. -/
theorem thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_isBigO {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {y : ℝ} (hy : 0 < y) :
    (fun N : ℕ ↦ (thetaGaussMeasure m).real
        {x ∈ thetaIrrationalSet m |
          (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
        Real.exp (-1 / y)) =O[atTop]
      fun N : ℕ ↦ (Real.exp (-Real.log (N : ℝ))) ^ δ := by
  obtain ⟨C, _, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_le hδ0 hδ1
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)]
  exact hC hm N hN hy

/-- `Asymptotics.IsBigO` formulation of Theorem 4.5 (`(4.11)`) with
`Real.exp (-((Real.log N) ^ δ))`. -/
theorem thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_rpow_isBigO {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {y : ℝ} (hy : 0 < y) :
    (fun N : ℕ ↦ (thetaGaussMeasure m).real
        {x ∈ thetaIrrationalSet m |
          (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
        Real.exp (-1 / y)) =O[atTop]
      fun N : ℕ ↦ Real.exp (-((Real.log (N : ℝ)) ^ δ)) := by
  obtain ⟨C, _, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_rpow_le hδ0 hδ1
  refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hC hm N hN hy

/-- Uniform `(N : ℝ) ^ (-(1 / 2 : ℝ))` specialization of Theorem 4.5 (`δ = 1 / 2`). -/
theorem thetaGaussMeasure_real_thetaMaxDigit_lt_sub_rpow_half_le :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (N : ℕ), 1 ≤ N → ∀ {y : ℝ}, 0 < y →
      |(thetaGaussMeasure m).real
          {x ∈ thetaIrrationalSet m |
            (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} -
        Real.exp (-1 / y)| ≤
      C * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_le (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC_pos, fun {m} hm N hN {y} hy ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have heq : (Real.exp (-Real.log (N : ℝ))) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log hN_pos, Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le]
  exact (hC hm N hN hy).trans_eq (by rw [heq])

/-- **Theorem 4.4 (`Th.4.4`, `(4.2)`)**: for every `1 ≤ m` and `y > 0`,
`lim_{N → ∞} (thetaGaussMeasure m).real
  {x ∈ thetaIrrationalSet m | L_N(x) < N * y / log(1 + θ_m^2)} = exp(-1 / y)`. -/
theorem thetaGaussMeasure_real_thetaMaxDigit_lt_tendsto {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : 0 < y) :
    Tendsto
      (fun N : ℕ ↦ (thetaGaussMeasure m).real
        {x ∈ thetaIrrationalSet m |
          (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)})
      atTop (𝓝 (Real.exp (-1 / y))) := by
  obtain ⟨C, _, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_rpow_half_le
  have h_tend0 : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_tend0
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs]
  exact hC hm N hN hy

/-- `paperIrrationalSet m` ($\Omega = (0, \theta) \setminus \mathbb{Q}$) form of Theorem 4.4
(`(4.2)`). -/
theorem thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_tendsto {m : ℕ} (hm : 1 ≤ m)
    {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun N : ℕ ↦ (thetaGaussMeasure m).real
        {x ∈ paperIrrationalSet m |
          (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)})
      atTop (𝓝 (Real.exp (-1 / y))) := by
  have h_eq : (fun N : ℕ ↦ (thetaGaussMeasure m).real {x ∈ paperIrrationalSet m |
        (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)}) =
      fun N : ℕ ↦ (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m |
        (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} :=
    funext fun N ↦ by
      rw [thetaGaussMeasure_real_inter_paperIrrationalSet_eq hm _,
        thetaGaussMeasure_real_inter_thetaIrrationalSet_eq hm _]
  rw [h_eq]
  exact thetaGaussMeasure_real_thetaMaxDigit_lt_tendsto hm hy

/-- Full-space form of Theorem 4.4 (`(4.2)`). -/
theorem thetaGaussMeasure_real_univ_thetaMaxDigit_lt_tendsto {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : 0 < y) :
    Tendsto
      (fun N : ℕ ↦ (thetaGaussMeasure m).real
        {x : ℝ |
          (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)})
      atTop (𝓝 (Real.exp (-1 / y))) := by
  have h_eq : (fun N : ℕ ↦ (thetaGaussMeasure m).real {x : ℝ |
        (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)}) =
      fun N : ℕ ↦ (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m |
        (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} :=
    funext fun N ↦ (thetaGaussMeasure_real_inter_thetaIrrationalSet_eq hm _).symm
  rw [h_eq]
  exact thetaGaussMeasure_real_thetaMaxDigit_lt_tendsto hm hy

/-- `ENNReal`-valued measure version of Theorem 4.4 (`(4.2)`). -/
theorem thetaGaussMeasure_thetaMaxDigit_lt_tendsto {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun N : ℕ ↦ thetaGaussMeasure m
        {x ∈ thetaIrrationalSet m |
          (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-1 / y)))) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have h_eq : ∀ N : ℕ, thetaGaussMeasure m
      {x ∈ thetaIrrationalSet m |
        (thetaMaxDigit m N x : ℝ) < (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)} =
      ENNReal.ofReal ((thetaGaussMeasure m).real
        {x ∈ thetaIrrationalSet m |
          (thetaMaxDigit m N x : ℝ) <
            (N : ℝ) * y / Real.log (1 + (thetaParam m) ^ 2)}) := fun N ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [h_eq]
  exact ENNReal.tendsto_ofReal (thetaGaussMeasure_real_thetaMaxDigit_lt_tendsto hm hy)

end MainTheorems

/-! ### 3. Non-Vacuity Witnesses (`m = 1` and `m = 2`) -/

section Witnesses

/-- Non-vacuity witness at `m = 1` (regular continued fractions, `θ = 1`, `δ = 1 / 2`, `y = 1`):
verifies `thetaGaussMeasure 1` is a probability measure, `thetaRuelleRate 1 ≤ thetaPsiRateMax`,
the uniform rate bound holds at all `1 ≤ N`, and the Fr\'echet limit equals `exp (-1)`. -/
theorem extremeValue_witness_one :
    IsProbabilityMeasure (thetaGaussMeasure 1) ∧
      thetaRuelleRate 1 ≤ thetaPsiRateMax ∧
      (∃ C > 0, ∀ (N : ℕ), 1 ≤ N →
        |(thetaGaussMeasure 1).real
            {x ∈ thetaIrrationalSet 1 |
              (thetaMaxDigit 1 N x : ℝ) < (N : ℝ) / Real.log (1 + (thetaParam 1) ^ 2)} -
          Real.exp (-1)| ≤
        C * (Real.exp (-Real.log (N : ℝ))) ^ (1 / 2 : ℝ)) ∧
      Tendsto
        (fun N : ℕ ↦ (thetaGaussMeasure 1).real
          {x ∈ thetaIrrationalSet 1 |
            (thetaMaxDigit 1 N x : ℝ) < (N : ℝ) / Real.log (1 + (thetaParam 1) ^ 2)})
        atTop (𝓝 (Real.exp (-1))) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    thetaGaussMeasure_real_thetaMaxDigit_lt_sub_exp_le (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨isProbabilityMeasure_thetaGaussMeasure le_rfl,
    thetaRuelleRate_le_thetaPsiRateMax le_rfl, ⟨C, hC_pos, fun N hN ↦ ?_⟩, ?_⟩
  · simpa only [mul_one, neg_div, div_one] using hC (m := 1) le_rfl N hN (y := 1) one_pos
  · simpa only [mul_one, neg_div, div_one] using
      thetaGaussMeasure_real_thetaMaxDigit_lt_tendsto (m := 1) le_rfl (y := 1) one_pos

/-- Non-vacuity witness at `m = 2` (`θ = 1 / √2`, `δ = 3 / 4`, `y = 2`): verifies
`thetaGaussMeasure 2` is a probability measure, `thetaRuelleRate 2 ≤ thetaPsiRateMax`, the
uniform rate bound holds on `paperIrrationalSet 2` at all `1 ≤ N`, and the Fr\'echet limit equals
`exp (-1 / 2)`. -/
theorem extremeValue_witness_two :
    IsProbabilityMeasure (thetaGaussMeasure 2) ∧
      thetaRuelleRate 2 ≤ thetaPsiRateMax ∧
      (∃ C > 0, ∀ (N : ℕ), 1 ≤ N →
        |(thetaGaussMeasure 2).real
            {x ∈ paperIrrationalSet 2 |
              (thetaMaxDigit 2 N x : ℝ) <
                (N : ℝ) * 2 / Real.log (1 + (thetaParam 2) ^ 2)} -
          Real.exp (-(1 / 2 : ℝ))| ≤
        C * (Real.exp (-Real.log (N : ℝ))) ^ (3 / 4 : ℝ)) ∧
      Tendsto
        (fun N : ℕ ↦ (thetaGaussMeasure 2).real
          {x ∈ paperIrrationalSet 2 |
            (thetaMaxDigit 2 N x : ℝ) < (N : ℝ) * 2 / Real.log (1 + (thetaParam 2) ^ 2)})
        atTop (𝓝 (Real.exp (-(1 / 2 : ℝ)))) := by
  have hm2 : (1 : ℕ) ≤ 2 := by norm_num
  obtain ⟨C, hC_pos, hC⟩ :=
    thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_sub_exp_le
      (δ := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨isProbabilityMeasure_thetaGaussMeasure hm2, thetaRuelleRate_le_thetaPsiRateMax hm2,
    ⟨C, hC_pos, fun N hN ↦ ?_⟩, ?_⟩
  · simpa only [neg_div] using hC hm2 N hN (y := 2) (by norm_num)
  · simpa only [neg_div] using
      thetaGaussMeasure_real_paperIrrationalSet_thetaMaxDigit_lt_tendsto hm2 (y := 2) (by norm_num)

end Witnesses

end Papers.arxiv_2309_12654.ThetaExpansion
