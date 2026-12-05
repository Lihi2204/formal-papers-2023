module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.DenjoyKoksma

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Preparatory Estimates for Asymmetric Logarithmic Singularities

This module establishes the preparatory analytic and Diophantine estimates for centered circle
Birkhoff sums of observables `x ↦ Real.log (Int.fract (x - q))` with an asymmetric logarithmic
singularity at a rational point `q`:

- **Grid logarithm sum vs. integral asymptotics**: comparison of
  `∑ j ∈ range q, Real.log ((j + ε j) / q)` against `q * ∫ x in Ico 0 1, Real.log x` up to an
  explicit `O(1)` error (`≤ 3`) uniform in `q ≥ 1` and `0 < ε j < 1`.
- **Inhomogeneous Diophantine clearance from rational shifts**: lower bounds on
  `Real.distInt (N * α - r / s)` and `Real.distInt (N * α - q)` below `convDen α K / s` in terms
  of `Real.distInt (convDen α K * α) / s` and `Real.distInt (convDen α (K + 1) * α) / s`.
- **Truncated Denjoy–Koksma error estimate for a rational shift**: upper bound
  `|S_{N'}(f, α, b * q_{K-1} * α)| ≤ 7 * Real.log q_{K+1} * ∑ l ∈ Icc 1 (K - 1), a_l` whenever
  `N' < q_{K-1}` and `b * q_{K-1} + N' < q_K / q.den`.
- **Alternating main-term lower bound at Ostrowski multiples**: lower bound
  `(1 / 16) * δ * a_K * Real.log q_{K-1} ≤ (-1) ^ K * S_{b * q_{K-1}}(f, α, 0)` when
  `q.den ∣ q_{K-1}` and `δ * a_K ≤ b ≤ a_K / 4`.

## Main declarations

- `abs_sum_log_grid_sub_integral_le`, `abs_sum_log_convDen_grid_sub_integral_le`,
  `exists_abs_sum_log_convDen_grid_sub_integral_le`
- `distInt_convDen_div_lt_distInt_sub`, `distInt_convDen_succ_div_lt_distInt_sub`,
  `distInt_convDen_div_den_lt_distInt_sub`, `distInt_convDen_succ_div_den_lt_distInt_sub`
- `eq_ostrowskiDigit_pred_mul_convDen_add_mod`, `abs_periodicBirkhoffSum_log_fract_sub_le`,
  `abs_periodicBirkhoffSum_log_fract_sub_ostrowskiDigit_le`,
  `exists_abs_periodicBirkhoffSum_log_fract_sub_le`
- `le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub`,
  `le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub_ostrowskiDigit`,
  `exists_le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub`

## Source correspondence

- `main.tex` (`arXiv:2303.15992`, Subsection 4.2):
  - `\label{sum_vs_int_log}` (`\label{sum_vs_int}`): `abs_sum_log_grid_sub_integral_le`,
    `abs_sum_log_convDen_grid_sub_integral_le`, `exists_abs_sum_log_convDen_grid_sub_integral_le`.
  - `\label{PropDistanceNalphaToq}`: `distInt_convDen_div_lt_distInt_sub`,
    `distInt_convDen_succ_div_lt_distInt_sub`, `distInt_convDen_div_den_lt_distInt_sub`,
    `distInt_convDen_succ_div_den_lt_distInt_sub`.
  - `\label{PropErrorEstimateLogSingularityRationalShift}`:
    `abs_periodicBirkhoffSum_log_fract_sub_le`,
    `abs_periodicBirkhoffSum_log_fract_sub_ostrowskiDigit_le`,
    `exists_abs_periodicBirkhoffSum_log_fract_sub_le`.
  - `\label{LemMainTermEstRationalShift}`:
    `le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub`,
    `le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub_ostrowskiDigit`,
    `exists_le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub`.

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset MeasureTheory Set
open PaperLib.Dynamics
open scoped ENNReal

namespace Papers.arxiv_2303_15992

/-! ### Grid Logarithm Sums vs. Integrals -/

section GridLogSum

private lemma setIntegral_Ico_eq_intervalIntegral (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ico a b, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]

private lemma setIntegral_log_Ico_zero_one :
    ∫ x in Set.Ico (0 : ℝ) 1, Real.log x = -1 := by
  rw [setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one, integral_log]
  norm_num

private lemma exp_neg_one_bounds :
    (1 / 4 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 3 / 4 ∧ Real.exp 1 < 4 := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    have := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0); linarith
  have hexp_neg1 : (1 / 4 : ℝ) < Real.exp (-1) := by
    have hsq : Real.exp (-1 / 2) * Real.exp (-1 / 2) = Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hgt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos2 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  exact ⟨hexp_neg1, by nlinarith, by nlinarith⟩

private lemma log_one_add_div_bounds {u : ℝ} {j : ℕ} (hj : 1 ≤ j) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / (j : ℝ) - 1 / (2 * (j : ℝ) ^ 2) ≤ Real.log (1 + u / (j : ℝ)) ∧
      Real.log (1 + u / (j : ℝ)) ≤ u / (j : ℝ) := by
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u / (j : ℝ))]⟩
  have h1 := Real.le_log_one_add_of_nonneg (div_nonneg hu0 hjR.le)
  have hden : 0 < u + 2 * (j : ℝ) := by positivity
  have hrew : 2 * (u / (j : ℝ)) / (u / (j : ℝ) + 2) = 2 * u / (u + 2 * (j : ℝ)) := by
    field_simp [hjR.ne', hden.ne']
  have hlhs : u / (j : ℝ) - 1 / (2 * (j : ℝ) ^ 2) =
      (2 * (j : ℝ) * u - 1) / (2 * (j : ℝ) ^ 2) := by field_simp [hjR.ne']
  have h2 : u / (j : ℝ) - 1 / (2 * (j : ℝ) ^ 2) ≤ 2 * (u / (j : ℝ)) / (u / (j : ℝ) + 2) := by
    rw [hlhs, hrew, div_le_div_iff₀ (by positivity) hden]
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    nlinarith
  exact h2.trans h1

private lemma mul_succ_log_one_add_inv_le {j : ℕ} (hj : 1 ≤ j) :
    ((j : ℝ) + 1) * Real.log (1 + 1 / (j : ℝ)) ≤ 1 + 1 / (2 * (j : ℝ)) := by
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  let x : ℝ := 1 / (2 * (j : ℝ) + 1)
  have h1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hx1 : x < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hdiv : (1 + x) / (1 - x) = 1 + 1 / (j : ℝ) := by
    dsimp only [x]; field_simp [hjR.ne', h1]; ring
  have hbound := Real.log_div_le_sum_range_add (by positivity : 0 ≤ x) hx1 1
  rw [hdiv, Finset.sum_range_one] at hbound
  norm_num at hbound
  have hrem : x + x ^ 3 / (1 - x ^ 2) =
      1 / (2 * (j : ℝ) + 1) + 1 / (4 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)) := by
    dsimp only [x]
    have h3 : 1 - (1 / (2 * (j : ℝ) + 1)) ^ 2 =
        4 * (j : ℝ) * ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) ^ 2 := by field_simp [h1]; ring
    rw [h3]; field_simp [hjR.ne', h1, h2]
  rw [hrem] at hbound
  have hlin : 2 * ((j : ℝ) + 1) *
      (1 / (2 * (j : ℝ) + 1) + 1 / (4 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) =
      1 + 1 / (2 * (j : ℝ)) := by field_simp [hjR.ne', h1, h2]; ring
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1))
  rw [← one_div] at hmul
  have hlhs_mul : 2 * ((j : ℝ) + 1) * (1 / 2 * Real.log (1 + 1 / (j : ℝ))) =
      ((j : ℝ) + 1) * Real.log (1 + 1 / (j : ℝ)) := by ring
  linarith

private lemma mul_succ_log_one_add_inv_ge {j : ℕ} (hj : 1 ≤ j) :
    1 + 1 / (2 * (j : ℝ) + 1) ≤ ((j : ℝ) + 1) * Real.log (1 + 1 / (j : ℝ)) := by
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have h1 := Real.le_log_one_add_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (j : ℝ))
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
  have hden : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hrew : ((j : ℝ) + 1) * (2 * (1 / (j : ℝ)) / (1 / (j : ℝ) + 2)) =
      1 + 1 / (2 * (j : ℝ) + 1) := by field_simp [hjR.ne', hden]; ring
  linarith

private lemma sub_cell_integral_log_zero {q : ℕ} (hq : 1 ≤ q) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Real.log (ε₀ / (q : ℝ)) - (q : ℝ) * (∫ x in (0 : ℝ)..(1 / (q : ℝ)), Real.log x) =
      Real.log ε₀ + 1 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [integral_log, Real.log_div hε₀.ne' hqR.ne', one_div, Real.log_inv]
  field_simp [hqR.ne']; ring

private lemma sub_cell_integral_log_pos {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) {u : ℝ}
    (hu : 0 < u) :
    Real.log (((j : ℝ) + u) / (q : ℝ)) -
        (q : ℝ) * (∫ x in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), Real.log x) =
      Real.log (1 + u / (j : ℝ)) - ((j : ℝ) + 1) * Real.log (1 + 1 / (j : ℝ)) + 1 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  rw [integral_log]
  have hlog1 : Real.log (((j : ℝ) + u) / (q : ℝ)) =
      Real.log ((j : ℝ) / (q : ℝ)) + Real.log (1 + u / (j : ℝ)) := by
    rw [← Real.log_mul (div_pos hjR hqR).ne' (by positivity)]; congr 1
    field_simp [hjR.ne', hqR.ne']
  have hlog2 : Real.log (((j + 1 : ℕ) : ℝ) / (q : ℝ)) =
      Real.log ((j : ℝ) / (q : ℝ)) + Real.log (1 + 1 / (j : ℝ)) := by
    rw [← Real.log_mul (div_pos hjR hqR).ne' (by positivity)]; congr 1
    push_cast; field_simp [hjR.ne', hqR.ne']
  rw [hlog1, hlog2]; push_cast; field_simp [hqR.ne']; ring

private lemma sum_inv_sq_Ico_le (q : ℕ) :
    ∑ j ∈ Finset.Ico 1 q, 1 / (2 * (j : ℝ) ^ 2) ≤ 1 := by
  rcases le_or_gt q 1 with hq1 | hq1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hsplit1 : Finset.Ico 1 q = insert 1 (Finset.Ico 2 q) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp)]
    let φ : ℕ → ℝ := fun k ↦ -(1 / (2 * ((k - 1 : ℕ) : ℝ)))
    have hterm : ∀ j ∈ Finset.Ico 2 q, 1 / (2 * (j : ℝ) ^ 2) ≤ φ (j + 1) - φ j := fun j hj ↦ by
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have h1 : 0 < (j : ℝ) - 1 := by linarith
      have h2 : 0 < (j : ℝ) := by linarith
      have hφ : φ (j + 1) - φ j = 1 / (2 * ((j : ℝ) - 1) * (j : ℝ)) := by
        dsimp only [φ]; rw [Nat.add_sub_cancel, Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [h1.ne', h2.ne']; ring
      rw [hφ]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_Ico_sub φ (by omega)] at hsum_le
    have hφ2 : φ 2 = -(1 / 2) := by dsimp only [φ]; norm_num
    have hφq : -φ q = 1 / (2 * ((q - 1 : ℕ) : ℝ)) := by dsimp only [φ]; ring
    have hnonneg : (0 : ℝ) ≤ 1 / (2 * ((q - 1 : ℕ) : ℝ)) := by positivity
    have h1_val : 1 / (2 * ((1 : ℕ) : ℝ) ^ 2) = 1 / 2 := by norm_num
    rw [h1_val]; linarith

private lemma sum_sub_cell_integral_log_eq {q : ℕ} (hq : 1 ≤ q) (x : ℕ → ℝ) :
    (∑ j ∈ Finset.range q, Real.log (x j)) -
        (q : ℝ) * (∫ t in Set.Ico (0 : ℝ) 1, Real.log t) =
      ∑ j ∈ Finset.range q,
        (Real.log (x j) -
          (q : ℝ) * ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), Real.log t) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hadj : (∑ j ∈ Finset.range q,
        ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), Real.log t) =
      ∫ t in (0 : ℝ)..1, Real.log t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := Real.log)
      (a := fun k : ℕ ↦ (k : ℝ) / (q : ℝ)) (n := q) fun _ _ ↦
        intervalIntegral.intervalIntegrable_log'
    simpa [div_self hqR.ne'] using h
  rw [setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one, ← hadj, Finset.mul_sum,
    Finset.sum_sub_distrib]

private lemma sum_sub_cell_integral_log_split {q : ℕ} (hq : 1 ≤ q) {ε : ℕ → ℝ} (hε0 : 0 < ε 0) :
    (∑ j ∈ Finset.range q, Real.log (((j : ℝ) + ε j) / (q : ℝ))) -
        (q : ℝ) * (∫ x in Set.Ico (0 : ℝ) 1, Real.log x) =
      Real.log (ε 0) + 1 + ∑ j ∈ Finset.Ico 1 q,
        (Real.log (((j : ℝ) + ε j) / (q : ℝ)) -
          (q : ℝ) * ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), Real.log t) := by
  rw [sum_sub_cell_integral_log_eq hq (fun j ↦ ((j : ℝ) + ε j) / (q : ℝ))]
  have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : Real.log (((0 : ℕ) + ε 0) / (q : ℝ)) -
      (q : ℝ) * (∫ t in (((0 : ℕ) : ℝ) / (q : ℝ))..(((0 + 1 : ℕ) : ℝ) / (q : ℝ)), Real.log t) =
      Real.log (ε 0) + 1 := by simpa using sub_cell_integral_log_zero hq hε0
  rw [h0]

/-- For every integer `q ≥ 1` and every perturbation sequence `ε : ℕ → ℝ` with `0 < ε j < 1` for
`j < q`, the grid sum `∑ j ∈ range q, Real.log ((j + ε j) / q)` differs from
`q * ∫ x in Ico 0 1, Real.log x + (∑ j ∈ Ico 1 q, (ε j - 1 / 2) / j) + Real.log (ε 0)` by at most
`3`. -/
theorem abs_sum_log_grid_sub_integral_le {q : ℕ} (hq : 1 ≤ q) {ε : ℕ → ℝ}
    (hε : ∀ j < q, 0 < ε j ∧ ε j < 1) :
    |(∑ j ∈ Finset.range q, Real.log (((j : ℝ) + ε j) / (q : ℝ))) -
        (q : ℝ) * (∫ x in Set.Ico (0 : ℝ) 1, Real.log x) -
        ((∑ j ∈ Finset.Ico 1 q, (ε j - 1 / 2) / (j : ℝ)) + Real.log (ε 0))| ≤ 3 := by
  rw [sum_sub_cell_integral_log_split hq (hε 0 hq).1]
  let cell : ℕ → ℝ := fun j ↦ Real.log (((j : ℝ) + ε j) / (q : ℝ)) -
    (q : ℝ) * ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), Real.log t
  have hrew : (Real.log (ε 0) + 1 + ∑ j ∈ Finset.Ico 1 q, cell j) -
      ((∑ j ∈ Finset.Ico 1 q, (ε j - 1 / 2) / (j : ℝ)) + Real.log (ε 0)) =
      1 + ∑ j ∈ Finset.Ico 1 q, (cell j - (ε j - 1 / 2) / (j : ℝ)) := by
    conv_rhs => rw [Finset.sum_sub_distrib]
    ring
  rw [show (Real.log (ε 0) + 1 + ∑ j ∈ Finset.Ico 1 q, cell j) -
      ((∑ j ∈ Finset.Ico 1 q, (ε j - 1 / 2) / (j : ℝ)) + Real.log (ε 0)) =
      1 + ∑ j ∈ Finset.Ico 1 q, (cell j - (ε j - 1 / 2) / (j : ℝ)) from hrew]
  have hterm_abs : ∀ j ∈ Finset.Ico 1 q,
      |cell j - (ε j - 1 / 2) / (j : ℝ)| ≤ 1 / (2 * (j : ℝ) ^ 2) := fun j hj ↦ by
    obtain ⟨hj1, hjq⟩ := Finset.mem_Ico.mp hj
    obtain ⟨hε0, hε1⟩ := hε j hjq
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    dsimp only [cell]; rw [sub_cell_integral_log_pos hq hj1 hε0]
    obtain ⟨hu_lo, hu_hi⟩ := log_one_add_div_bounds hj1 hε0.le hε1.le
    have hv_hi := mul_succ_log_one_add_inv_le hj1
    have hv_lo : 1 + 1 / (2 * (j : ℝ)) - 1 / (2 * (j : ℝ) ^ 2) ≤
        ((j : ℝ) + 1) * Real.log (1 + 1 / (j : ℝ)) := by
      have hge := mul_succ_log_one_add_inv_ge hj1
      have hden : 0 < 2 * (j : ℝ) + 1 := by positivity
      have hdiff : 1 / (2 * (j : ℝ)) - 1 / (2 * (j : ℝ) + 1) =
          1 / (2 * (j : ℝ) * (2 * (j : ℝ) + 1)) := by field_simp [hjR.ne', hden.ne']; ring
      have hgap : 1 / (2 * (j : ℝ)) - 1 / (2 * (j : ℝ) + 1) ≤ 1 / (2 * (j : ℝ) ^ 2) := by
        rw [hdiff]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    have hlin : (ε j - 1 / 2) / (j : ℝ) = ε j / (j : ℝ) - 1 / (2 * (j : ℝ)) := by
      field_simp [hjR.ne']
    rw [hlin, abs_le]; exact ⟨by linarith, by linarith⟩
  have hsum_le := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_abs)
  have htri := abs_add_le (1 : ℝ) (∑ j ∈ Finset.Ico 1 q, (cell j - (ε j - 1 / 2) / (j : ℝ)))
  rw [abs_one] at htri
  linarith [sum_inv_sq_Ico_le q]

/-- Specialization of the grid logarithm comparison to a continuant denominator `convDen α ℓ` of an
irrational parameter `α : ℝ`: for every `ℓ : ℕ` and every `ε : ℕ → ℝ` with `0 < ε j < 1` for
`j < convDen α ℓ`, the error between `∑ j ∈ range (convDen α ℓ), Real.log ((j + ε j) / convDen α ℓ)`
and `convDen α ℓ * ∫ x in Ico 0 1, Real.log x + (∑ j ∈ Ico 1 (convDen α ℓ), (ε j - 1 / 2) / j) +
Real.log (ε 0)` is at most `3`. -/
theorem abs_sum_log_convDen_grid_sub_integral_le {α : ℝ} (hα : Irrational α) (ℓ : ℕ)
    {ε : ℕ → ℝ} (hε : ∀ j < convDen α ℓ, 0 < ε j ∧ ε j < 1) :
    |(∑ j ∈ Finset.range (convDen α ℓ),
          Real.log (((j : ℝ) + ε j) / (convDen α ℓ : ℝ))) -
        (convDen α ℓ : ℝ) * (∫ x in Set.Ico (0 : ℝ) 1, Real.log x) -
        ((∑ j ∈ Finset.Ico 1 (convDen α ℓ), (ε j - 1 / 2) / (j : ℝ)) + Real.log (ε 0))| ≤ 3 :=
  abs_sum_log_grid_sub_integral_le (one_le_convDen hα ℓ) hε

/-- Uniform `O(1)` formulation of the continuant-grid logarithm asymptotic: there exists an
absolute constant `C > 0` bounding the discrepancy between the continuant-grid logarithm sum and
`convDen α ℓ * ∫ x in Ico 0 1, Real.log x + (∑ j ∈ Ico 1 (convDen α ℓ), (ε j - 1 / 2) / j) +
Real.log (ε 0)` across all irrational `α`, levels `ℓ : ℕ`, and perturbations `0 < ε j < 1`. -/
theorem exists_abs_sum_log_convDen_grid_sub_integral_le :
    ∃ C > (0 : ℝ), ∀ {α : ℝ}, Irrational α → ∀ (ℓ : ℕ) {ε : ℕ → ℝ},
      (∀ j < convDen α ℓ, 0 < ε j ∧ ε j < 1) →
      |(∑ j ∈ Finset.range (convDen α ℓ),
            Real.log (((j : ℝ) + ε j) / (convDen α ℓ : ℝ))) -
          (convDen α ℓ : ℝ) * (∫ x in Set.Ico (0 : ℝ) 1, Real.log x) -
          ((∑ j ∈ Finset.Ico 1 (convDen α ℓ), (ε j - 1 / 2) / (j : ℝ)) + Real.log (ε 0))| ≤ C :=
  ⟨3, by norm_num, fun hα ℓ _ hε ↦ abs_sum_log_convDen_grid_sub_integral_le hα ℓ hε⟩

end GridLogSum

/-! ### Inhomogeneous Diophantine Clearance from Rational Shifts -/

section DistanceToRational

private lemma distInt_nat_mul_le_mul_distInt_sub {s : ℕ} (hs : 1 ≤ s) (N : ℕ) (α : ℝ) (r : ℤ) :
    Real.distInt (((s * N : ℕ) : ℝ) * α) ≤
      (s : ℝ) * Real.distInt ((N : ℝ) * α - (r : ℝ) / (s : ℝ)) := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((N : ℝ) * α - (r : ℝ) / (s : ℝ))
  calc Real.distInt (((s * N : ℕ) : ℝ) * α)
      ≤ |((s * N : ℕ) : ℝ) * α - (((s : ℤ) * m + r : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(s : ℝ) * (((N : ℝ) * α - (r : ℝ) / (s : ℝ)) - (m : ℝ))| := by
        congr 1; push_cast; field_simp [hsR.ne']; ring
    _ = (s : ℝ) * Real.distInt ((N : ℝ) * α - (r : ℝ) / (s : ℝ)) := by
        rw [abs_mul, abs_of_pos hsR, hm]

/-- For irrational `α : ℝ`, any integer `r : ℤ`, any denominator `1 ≤ s`, and any `1 ≤ N` with
`N < convDen α K / s`, the inhomogeneous nearest-integer distance `Real.distInt (N * α - r / s)`
strictly exceeds `Real.distInt (convDen α K * α) / s`. -/
theorem distInt_convDen_div_lt_distInt_sub {α : ℝ} (hα : Irrational α) (r : ℤ) {s : ℕ}
    (hs : 1 ≤ s) {K N : ℕ} (hN1 : 1 ≤ N)
    (hN2 : (N : ℝ) < (convDen α K : ℝ) / (s : ℝ)) :
    Real.distInt ((convDen α K : ℝ) * α) / (s : ℝ) <
      Real.distInt ((N : ℝ) * α - (r : ℝ) / (s : ℝ)) := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hmulR : ((s * N : ℕ) : ℝ) < (convDen α K : ℝ) := by
    push_cast; linarith [(lt_div_iff₀ hsR).mp hN2]
  have hmul : s * N < convDen α K := by exact_mod_cast hmulR
  have hsN1 : 1 ≤ s * N := Nat.mul_pos hs hN1
  have hqK2 : 2 ≤ convDen α K := by omega
  have hK1 : 1 ≤ K := by
    by_contra hK0
    have h0 : K = 0 := by omega
    subst h0; rw [convDen_zero] at hqK2; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK1
  have hlt1 := distInt_convDen_succ_lt hα hqK2
  have hle2 := distInt_convDen_le_of_lt hα m hsN1 hmul
  have hle3 := distInt_nat_mul_le_mul_distInt_sub hs N α r
  exact (div_lt_iff₀ hsR).mpr (by linarith)

/-- For irrational `α : ℝ`, any integer `r : ℤ`, any denominator `1 ≤ s`, and any `1 ≤ N` with
`N < convDen α K / s`, the inhomogeneous nearest-integer distance `Real.distInt (N * α - r / s)`
strictly exceeds `Real.distInt (convDen α (K + 1) * α) / s`. -/
theorem distInt_convDen_succ_div_lt_distInt_sub {α : ℝ} (hα : Irrational α) (r : ℤ) {s : ℕ}
    (hs : 1 ≤ s) {K N : ℕ} (hN1 : 1 ≤ N)
    (hN2 : (N : ℝ) < (convDen α K : ℝ) / (s : ℝ)) :
    Real.distInt ((convDen α (K + 1) : ℝ) * α) / (s : ℝ) <
      Real.distInt ((N : ℝ) * α - (r : ℝ) / (s : ℝ)) := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  exact (div_le_div_of_nonneg_right (distInt_convDen_succ_le hα K) hsR.le).trans_lt
    (distInt_convDen_div_lt_distInt_sub hα r hs hN1 hN2)

/-- Rational-shift clearance at level `K`: for irrational `α : ℝ`, any `q : ℚ`, and any `1 ≤ N`
with `N < convDen α K / q.den`, `Real.distInt (convDen α K * α) / q.den < Real.distInt (N * α - q)`.
-/
theorem distInt_convDen_div_den_lt_distInt_sub {α : ℝ} (hα : Irrational α) (q : ℚ)
    {K N : ℕ} (hN1 : 1 ≤ N)
    (hN2 : (N : ℝ) < (convDen α K : ℝ) / (q.den : ℝ)) :
    Real.distInt ((convDen α K : ℝ) * α) / (q.den : ℝ) <
      Real.distInt ((N : ℝ) * α - (q : ℝ)) := by
  rw [Rat.cast_def]
  exact distInt_convDen_div_lt_distInt_sub hα q.num q.pos hN1 hN2

/-- Rational-shift clearance at level `K + 1`: for irrational `α : ℝ`, any `q : ℚ`, and any
`1 ≤ N` with `N < convDen α K / q.den`,
`Real.distInt (convDen α (K + 1) * α) / q.den < Real.distInt (N * α - q)`. -/
theorem distInt_convDen_succ_div_den_lt_distInt_sub {α : ℝ} (hα : Irrational α) (q : ℚ)
    {K N : ℕ} (hN1 : 1 ≤ N)
    (hN2 : (N : ℝ) < (convDen α K : ℝ) / (q.den : ℝ)) :
    Real.distInt ((convDen α (K + 1) : ℝ) * α) / (q.den : ℝ) <
      Real.distInt ((N : ℝ) * α - (q : ℝ)) := by
  rw [Rat.cast_def]
  exact distInt_convDen_succ_div_lt_distInt_sub hα q.num q.pos hN1 hN2

end DistanceToRational

/-! ### Truncated Denjoy–Koksma Error Estimate for a Rational Shift -/

section ErrorEstimate

private lemma distInt_le_fract (x : ℝ) : Real.distInt x ≤ Int.fract x := by
  have h := Real.distInt_le_abs_sub_int x ⌊x⌋
  rwa [show x - (⌊x⌋ : ℝ) = Int.fract x from rfl, abs_of_nonneg (Int.fract_nonneg x)] at h

private lemma eVariationOn_clampedLog_Ico_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    eVariationOn (fun x : ℝ ↦ Real.log (max (Int.fract x) η)) (Set.Ico (0 : ℝ) 1) ≤
      ENNReal.ofReal (-Real.log η) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (max x η)
  have heq : Set.EqOn (fun x : ℝ ↦ Real.log (max (Int.fract x) η)) g (Set.Ico (0 : ℝ) 1) :=
    fun x hx ↦ by dsimp only [g]; rw [Int.fract_eq_self.mpr hx]
  rw [eVariationOn.congr heq]
  have hg_mono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := fun x _ y _ hxy ↦ by
    dsimp only [g]
    exact Real.log_le_log (lt_of_lt_of_le hη0 (le_max_right x η)) (max_le_max_right η hxy)
  refine iSup_le ?_; rintro ⟨n, u, hu_mono, hu_mem⟩
  have hterm : ∀ i ∈ Finset.range n,
      edist (g (u (i + 1))) (g (u i)) = ENNReal.ofReal (g (u (i + 1)) - g (u i)) := fun i _ ↦ by
    have hle_i := hg_mono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_i)]
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      sub_nonneg.mpr (hg_mono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))),
    Finset.sum_range_sub (fun i ↦ g (u i))]
  have hhi : g (u n) ≤ 0 :=
    Real.log_nonpos (lt_of_lt_of_le hη0 (le_max_right _ _)).le (max_le (hu_mem n).2.le hη1.le)
  have hlo : Real.log η ≤ g (u 0) := Real.log_le_log hη0 (le_max_right _ _)
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma setIntegral_clampedLog_Ico {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∫ x in Set.Ico (0 : ℝ) 1, Real.log (max (Int.fract x) η) = -1 + η := by
  have heq : Set.EqOn (fun x : ℝ ↦ Real.log (max (Int.fract x) η))
      (fun x : ℝ ↦ Real.log (max x η)) (Set.Ico (0 : ℝ) 1) :=
    fun x hx ↦ by dsimp only; rw [Int.fract_eq_self.mpr hx]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq,
    setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one]
  have hcont : Continuous fun x : ℝ ↦ Real.log (max x η) :=
    Continuous.log (continuous_id.max continuous_const) fun x ↦
      (lt_of_lt_of_le hη0 (le_max_right x η)).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := η)
      (hcont.intervalIntegrable 0 η) (hcont.intervalIntegrable η 1)]
  have hint1 : ∫ x in (0 : ℝ)..η, Real.log (max x η) = η * Real.log η := by
    rw [intervalIntegral.integral_congr fun x hx ↦
        congrArg Real.log (max_eq_right ((Set.uIcc_of_le hη0.le ▸ hx).2)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hint2 : ∫ x in η..1, Real.log (max x η) = -η * Real.log η - 1 + η := by
    rw [intervalIntegral.integral_congr fun x hx ↦
        congrArg Real.log (max_eq_left ((Set.uIcc_of_le hη1.le ▸ hx).1)),
      integral_log, Real.log_one]
    ring
  rw [hint1, hint2]; ring

private lemma setIntegral_log_fract_Ico :
    ∫ x in Set.Ico (0 : ℝ) 1, Real.log (Int.fract x) = -1 := by
  have heq : Set.EqOn (fun x : ℝ ↦ Real.log (Int.fract x)) Real.log (Set.Ico (0 : ℝ) 1) :=
    fun x hx ↦ by dsimp only; rw [Int.fract_eq_self.mpr hx]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq, setIntegral_log_Ico_zero_one]

private lemma abs_periodicBirkhoffSum_log_fract_le_of_eta_lt {α : ℝ} (hα : Irrational α)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {M N' : ℕ} (hN' : N' < convDen α M) (phase : ℝ)
    (horb : ∀ n ∈ Finset.Icc 1 N', η < Int.fract ((n : ℝ) * α + phase)) :
    |periodicBirkhoffSum (fun x ↦ Real.log (Int.fract x)) α phase N'| ≤
      2 * (-Real.log η) * (∑ l ∈ Finset.Icc 1 M, (cfPartQuotNat α l : ℝ)) + (N' : ℝ) * η := by
  let f₀ : ℝ → ℝ := fun x ↦ Real.log (Int.fract x)
  let g : ℝ → ℝ := fun x ↦ Real.log (max (Int.fract x) η)
  have hg_per : Function.Periodic g 1 := fun x ↦ by dsimp only [g]; rw [Int.fract_add_one]
  have hg_var_le := eVariationOn_clampedLog_Ico_le hη0 hη1
  have hg_bv : BoundedVariationOn g (Set.Ico (0 : ℝ) 1) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg_var_le
  have hg_toReal : (eVariationOn g (Set.Ico (0 : ℝ) 1)).toReal ≤ -Real.log η := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_var_le
    rwa [ENNReal.toReal_ofReal (by linarith [Real.log_neg hη0 hη1])] at h
  have horb_eq : ∀ n ∈ Finset.Icc 1 N', f₀ ((n : ℝ) * α + phase) = g ((n : ℝ) * α + phase) :=
    fun n hn ↦ by dsimp only [f₀, g]; rw [max_eq_left (horb n hn).le]
  have hdiff : periodicBirkhoffSum f₀ α phase N' =
      periodicBirkhoffSum g α phase N' + (N' : ℝ) * η := by
    rw [periodicBirkhoffSum_def, periodicBirkhoffSum_def, Finset.sum_congr rfl horb_eq,
      setIntegral_log_fract_Ico, setIntegral_clampedLog_Ico hη0 hη1]
    ring
  have hdk := abs_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_cfPartQuotNat
    hg_per hg_bv hα hN' phase
  have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.Icc 1 M, (cfPartQuotNat α l : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hdk' : |periodicBirkhoffSum g α phase N'| ≤
      2 * (-Real.log η) * ∑ l ∈ Finset.Icc 1 M, (cfPartQuotNat α l : ℝ) :=
    hdk.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg_toReal zero_le_two) hsum_nonneg)
  have htri : |periodicBirkhoffSum f₀ α phase N'| ≤
      |periodicBirkhoffSum g α phase N'| + |(N' : ℝ) * η| := hdiff ▸ abs_add_le _ _
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hη0.le)] at htri
  linarith

/-- Top-level Ostrowski division-with-remainder identity: for irrational `α`, `1 ≤ K`, and
`N < convDen α K`, `N = ostrowskiDigit α N (K - 1) * convDen α (K - 1) + N % convDen α (K - 1)`
with `N % convDen α (K - 1) < convDen α (K - 1)`. -/
theorem eq_ostrowskiDigit_pred_mul_convDen_add_mod {α : ℝ} (hα : Irrational α) {K N : ℕ}
    (hK : 1 ≤ K) (hN : N < convDen α K) :
    N = ostrowskiDigit α N (K - 1) * convDen α (K - 1) + N % convDen α (K - 1) ∧
      N % convDen α (K - 1) < convDen α (K - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hm_top : ((m + 1 : ℕ) : ℕ∞) ≤ cfLength α := by
    rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  rw [Nat.add_sub_cancel, ostrowskiDigit_eq_aux hm_top hN m, ostrowskiDigitAux_succ]
  simp only [↓reduceIte, mul_comm]
  exact ⟨(Nat.div_add_mod N (convDen α m)).symm, Nat.mod_lt N (one_le_convDen hα m)⟩

/-- Error-term bound for a rational shift of the asymmetric logarithmic observable: for irrational
`α : ℝ`, any `q : ℚ`, and any `K b N' : ℕ` with `N' < convDen α (K - 1)` and
`b * convDen α (K - 1) + N' < convDen α K / q.den`,
`|S_{N'}(x ↦ Real.log (Int.fract (x - q)), α, b * convDen α (K - 1) * α)| ≤
7 * Real.log (convDen α (K + 1)) * ∑ l ∈ Icc 1 (K - 1), cfPartQuotNat α l`. -/
theorem abs_periodicBirkhoffSum_log_fract_sub_le {α : ℝ} (hα : Irrational α) (q : ℚ)
    {K b N' : ℕ} (hN' : N' < convDen α (K - 1))
    (hN : ((b * convDen α (K - 1) + N' : ℕ) : ℝ) < (convDen α K : ℝ) / (q.den : ℝ)) :
    |periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
        (((b * convDen α (K - 1) : ℕ) : ℝ) * α) N'| ≤
      7 * Real.log (convDen α (K + 1) : ℝ) *
        ∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ) := by
  let f₀ : ℝ → ℝ := fun x ↦ Real.log (Int.fract x)
  have hf₀_per : Function.Periodic f₀ 1 := fun x ↦ by dsimp only [f₀]; rw [Int.fract_add_one]
  have hlog_nonneg : 0 ≤ Real.log (convDen α (K + 1) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast one_le_convDen hα (K + 1))
  have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos N' with rfl | hN'_pos
  · rw [periodicBirkhoffSum_zero, abs_zero]; positivity
  · have hq_km1_ge2 : 2 ≤ convDen α (K - 1) := by omega
    have hK_ge2 : 2 ≤ K := by
      by_contra hlt
      have hle : K - 1 = 0 := by omega
      rw [hle, convDen_zero] at hq_km1_ge2; omega
    have hsum_ge1 : 1 ≤ ∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ) := by
      have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have ha1 : (1 : ℝ) ≤ (cfPartQuotNat α 1 : ℝ) := by
        exact_mod_cast one_le_cfPartQuotNat_succ hα 0
      exact ha1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hmem1)
    have hs_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hs_lt_qK : q.den < convDen α K := by
      have hmulR : ((q.den * (b * convDen α (K - 1) + N') : ℕ) : ℝ) < (convDen α K : ℝ) := by
        rw [Nat.cast_mul, mul_comm]; exact (lt_div_iff₀ hs_pos).mp hN
      have hmul : q.den * (b * convDen α (K - 1) + N') < convDen α K := by exact_mod_cast hmulR
      have hge := Nat.le_mul_of_pos_right q.den (by omega : 0 < b * convDen α (K - 1) + N')
      omega
    have hqK_ge2 : 2 ≤ convDen α K := by have := q.pos; omega
    have hqK1_eq : convDen α (K + 1) =
        cfPartQuotNat α (K + 1) * convDen α K + convDen α (K - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ K); simp [Nat.add_assoc]
    have haK1_ge1 : 1 ≤ cfPartQuotNat α (K + 1) := one_le_cfPartQuotNat_succ hα K
    have hqK1_gt_qK : convDen α K < convDen α (K + 1) := by
      have := Nat.le_mul_of_pos_left (convDen α K) haK1_ge1; omega
    have hqK1_ge4 : 4 ≤ convDen α (K + 1) := by
      have := Nat.mul_le_mul_right (convDen α K) haK1_ge1; omega
    have hlog_ge1 : 1 ≤ Real.log (convDen α (K + 1) : ℝ) := by
      have h4 : (4 : ℝ) ≤ (convDen α (K + 1) : ℝ) := by exact_mod_cast hqK1_ge4
      exact (Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (exp_neg_one_bounds.2.2.le.trans h4))
    let η : ℝ := Real.distInt ((convDen α K : ℝ) * α) / (q.den : ℝ)
    have hdist_pos : 0 < Real.distInt ((convDen α K : ℝ) * α) :=
      PaperLib.Irrational.distInt_pos (hα.natCast_mul (by omega))
    have hη_pos : 0 < η := div_pos hdist_pos hs_pos
    have hη_lt_inv : η < 1 / (convDen α (K + 1) : ℝ) := by
      have hs1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
      exact (div_le_div_of_nonneg_left hdist_pos.le zero_lt_one hs1).trans_lt
        (by simpa using distInt_convDen_lt_one_div hα K)
    have hη_lt1 : η < 1 := by
      have h4 : (4 : ℝ) ≤ (convDen α (K + 1) : ℝ) := by exact_mod_cast hqK1_ge4
      exact hη_lt_inv.trans (by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4; linarith)
    have hneg_log_η : -Real.log η ≤ 3 * Real.log (convDen α (K + 1) : ℝ) := by
      have hdist_lo := one_div_add_le_distInt_convDen hα (by omega : 2 ≤ convDen α (K + 1))
      have hη_lo : 1 / (convDen α (K + 1) : ℝ) ^ 3 ≤ η := by
        dsimp only [η]
        have hle1 : (convDen α K : ℝ) ≤ (convDen α (K + 1) : ℝ) := by exact_mod_cast hqK1_gt_qK.le
        have hle2 : (q.den : ℝ) ≤ (convDen α (K + 1) : ℝ) := by
          exact_mod_cast (hs_lt_qK.trans hqK1_gt_qK).le
        have hle3 : (2 : ℝ) ≤ (convDen α (K + 1) : ℝ) := by exact_mod_cast (by omega : 2 ≤ _)
        have hden_le : ((convDen α (K + 1) : ℝ) + (convDen α K : ℝ)) * (q.den : ℝ) ≤
            (convDen α (K + 1) : ℝ) ^ 3 := by
          calc ((convDen α (K + 1) : ℝ) + (convDen α K : ℝ)) * (q.den : ℝ)
              ≤ (2 * (convDen α (K + 1) : ℝ)) * (convDen α (K + 1) : ℝ) :=
                mul_le_mul (by linarith) hle2 hs_pos.le (by positivity)
            _ = 2 * (convDen α (K + 1) : ℝ) ^ 2 := by ring
            _ ≤ (convDen α (K + 1) : ℝ) * (convDen α (K + 1) : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hle3 (sq_nonneg _)
            _ = (convDen α (K + 1) : ℝ) ^ 3 := by ring
        calc 1 / (convDen α (K + 1) : ℝ) ^ 3
            ≤ 1 / (((convDen α (K + 1) : ℝ) + (convDen α K : ℝ)) * (q.den : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) hden_le
          _ = (1 / ((convDen α (K + 1) : ℝ) + (convDen α K : ℝ))) / (q.den : ℝ) := by rw [div_div]
          _ ≤ Real.distInt ((convDen α K : ℝ) * α) / (q.den : ℝ) :=
              div_le_div_of_nonneg_right hdist_lo hs_pos.le
      have hlog_lo := Real.log_le_log (by positivity) hη_lo
      rw [one_div, Real.log_inv, Real.log_pow] at hlog_lo; push_cast at hlog_lo; linarith
    let phase : ℝ := ((b * convDen α (K - 1) : ℕ) : ℝ) * α + -(q : ℝ)
    have hfun : (fun x : ℝ ↦ Real.log (Int.fract (x - (q : ℝ)))) =
        fun x : ℝ ↦ f₀ (x + -(q : ℝ)) := by ext x; dsimp only [f₀]; rw [sub_eq_add_neg]
    rw [hfun, periodicBirkhoffSum_translate hf₀_per]
    have horb : ∀ n ∈ Finset.Icc 1 N', η < Int.fract ((n : ℝ) * α + phase) := fun n hn ↦ by
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have harg : (n : ℝ) * α + phase =
          ((b * convDen α (K - 1) + n : ℕ) : ℝ) * α - (q : ℝ) := by
        dsimp only [phase]; push_cast; ring
      have hM_lt : ((b * convDen α (K - 1) + n : ℕ) : ℝ) <
          (convDen α K : ℝ) / (q.den : ℝ) :=
        (by exact_mod_cast (by omega) : ((b * convDen α (K - 1) + n : ℕ) : ℝ) ≤
          ((b * convDen α (K - 1) + N' : ℕ) : ℝ)).trans_lt hN
      have hdist := distInt_convDen_div_den_lt_distInt_sub hα q (by omega) hM_lt
      rw [← harg] at hdist
      exact hdist.trans_le (distInt_le_fract _)
    have htrunc := abs_periodicBirkhoffSum_log_fract_le_of_eta_lt hα hη_pos hη_lt1 hN' phase horb
    have hN'η_lt1 : (N' : ℝ) * η < 1 := by
      have hle : convDen α (K - 1) ≤ convDen α K := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ K)
        simpa using convDen_le_succ hα m
      have hN'_lt_qK1 : (N' : ℝ) < (convDen α (K + 1) : ℝ) := by
        exact_mod_cast (hN'.trans_le (hle.trans hqK1_gt_qK.le))
      calc (N' : ℝ) * η
          ≤ (N' : ℝ) * (1 / (convDen α (K + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hη_lt_inv.le (Nat.cast_nonneg _)
        _ < (convDen α (K + 1) : ℝ) * (1 / (convDen α (K + 1) : ℝ)) :=
            mul_lt_mul_of_pos_right hN'_lt_qK1 (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    have h1_le_prod : 1 ≤ Real.log (convDen α (K + 1) : ℝ) *
        ∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ) := by nlinarith
    have h6 : 2 * (-Real.log η) * (∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ)) ≤
        6 * Real.log (convDen α (K + 1) : ℝ) *
          ∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hneg_log_η zero_le_two) hsum_nonneg
      linarith
    linarith

/-- Ostrowski-digit specialization of the rational-shift error bound: for irrational `α : ℝ`,
`q : ℚ`, and `N = ostrowskiDigit α N (K - 1) * convDen α (K - 1) + N'` with `N' < convDen α (K - 1)`
and `N < convDen α K / q.den`,
`|S_{N'}(x ↦ Real.log (Int.fract (x - q)), α, ostrowskiDigit α N (K - 1) * convDen α (K - 1) * α)|
≤ 7 * Real.log (convDen α (K + 1)) * ∑ l ∈ Icc 1 (K - 1), cfPartQuotNat α l`. -/
theorem abs_periodicBirkhoffSum_log_fract_sub_ostrowskiDigit_le {α : ℝ} (hα : Irrational α)
    (q : ℚ) {K N N' : ℕ}
    (hdecomp : N = ostrowskiDigit α N (K - 1) * convDen α (K - 1) + N')
    (hN' : N' < convDen α (K - 1))
    (hN : (N : ℝ) < (convDen α K : ℝ) / (q.den : ℝ)) :
    |periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
        (((ostrowskiDigit α N (K - 1) * convDen α (K - 1) : ℕ) : ℝ) * α) N'| ≤
      7 * Real.log (convDen α (K + 1) : ℝ) *
        ∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ) :=
  abs_periodicBirkhoffSum_log_fract_sub_le hα q hN' (hdecomp ▸ hN)

/-- Existential implied-constant form of the rational-shift error bound: there exists an absolute
constant `D > 0` such that for all irrational `α : ℝ`, `q : ℚ`, and `K b N' : ℕ` with
`N' < convDen α (K - 1)` and `b * convDen α (K - 1) + N' < convDen α K / q.den`,
`|S_{N'}(x ↦ Real.log (Int.fract (x - q)), α, b * convDen α (K - 1) * α)| ≤
D * Real.log (convDen α (K + 1)) * ∑ l ∈ Icc 1 (K - 1), cfPartQuotNat α l`. -/
theorem exists_abs_periodicBirkhoffSum_log_fract_sub_le :
    ∃ D > (0 : ℝ), ∀ {α : ℝ}, Irrational α → ∀ (q : ℚ) {K b N' : ℕ},
      N' < convDen α (K - 1) →
      ((b * convDen α (K - 1) + N' : ℕ) : ℝ) < (convDen α K : ℝ) / (q.den : ℝ) →
      |periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α
          (((b * convDen α (K - 1) : ℕ) : ℝ) * α) N'| ≤
        D * Real.log (convDen α (K + 1) : ℝ) *
          ∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ) :=
  ⟨7, by norm_num, fun hα q _ _ _ hN' hN ↦
    abs_periodicBirkhoffSum_log_fract_sub_le hα q hN' hN⟩

end ErrorEstimate

/-! ### Main-Term Lower Bound for a Rational Shift -/

section MainTermEstimate

private lemma exists_convDen_perm_shifted (α : ℝ) (hα : Irrational α) (k : ℕ) (a : ℤ) :
    ∃ g : ℕ → ℕ,
      (∀ i < convDen α k, g i ∈ Finset.Icc 1 (convDen α k)) ∧
      Set.BijOn g (Finset.range (convDen α k)) (Finset.Icc 1 (convDen α k)) ∧
      ∀ i < convDen α k, ∃ c : ℤ,
        (a : ℝ) + (g i : ℝ) * (convNum α k : ℝ) = (c : ℝ) * (convDen α k : ℝ) + (i : ℝ) := by
  classical
  let m := convDen α k
  let p := convNum α k
  have hm : 1 ≤ m := one_le_convDen hα k
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  let res : ℕ → ℕ := fun n ↦ ((a + (n : ℤ) * p) % (m : ℤ)).toNat
  have hres_cast : ∀ n, (res n : ℤ) = (a + (n : ℤ) * p) % (m : ℤ) := fun n ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hres_lt : ∀ n, res n < m := fun n ↦ by
    have hlt := Int.emod_lt_of_pos (a + (n : ℤ) * p) hmZ
    rw [← hres_cast n] at hlt; exact_mod_cast hlt
  have hinj : Set.InjOn res (Finset.Icc 1 m) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    have hmod : (a + (n₁ : ℤ) * p) % (m : ℤ) = (a + (n₂ : ℤ) * p) % (m : ℤ) := by
      rw [← hres_cast n₁, ← hres_cast n₂, heq]
    have hdvd_p : (m : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) * p := by
      have hsub : (a + (n₁ : ℤ) * p) - (a + (n₂ : ℤ) * p) = ((n₁ : ℤ) - (n₂ : ℤ)) * p := by ring
      rw [← hsub, Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    obtain ⟨d, hd⟩ :=
      (isCoprime_convNum_convDen_of_le_cfLength α k).symm.dvd_of_dvd_mul_right hdvd_p
    have hd0 : d = 0 := by nlinarith
    rw [hd0, mul_zero] at hd; omega
  have himg : (Finset.Icc 1 m).image res = Finset.range m := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_range.mpr (hres_lt n)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hsurj : ∀ i < m, ∃ n ∈ Finset.Icc 1 m, res n = i := fun i hi ↦
    Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr hi)
  let g : ℕ → ℕ := fun i ↦ if hi : i < m then (hsurj i hi).choose else 0
  have hg_mem : ∀ i < m, g i ∈ Finset.Icc 1 m := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.1
  have hg_res : ∀ i < m, res (g i) = i := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.2
  refine ⟨g, hg_mem, ⟨fun i hi ↦ Finset.mem_coe.mpr (hg_mem i (Finset.mem_range.mp hi)),
    fun i₁ hi₁ i₂ hi₂ heq ↦ ?_, fun n hn ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    rw [← hg_res i₁ hi₁, ← hg_res i₂ hi₂, heq]
  · rw [Finset.mem_coe] at hn
    exact ⟨res n, Finset.mem_coe.mpr (Finset.mem_range.mpr (hres_lt n)),
      hinj (hg_mem (res n) (hres_lt n)) hn (hg_res (res n) (hres_lt n))⟩
  · refine ⟨(a + (g i : ℤ) * p) / (m : ℤ), ?_⟩
    have hdiv := (Int.mul_ediv_add_emod (a + (g i : ℤ) * p) (m : ℤ)).symm
    rw [← hres_cast (g i), hg_res i hi, mul_comm (m : ℤ)] at hdiv; exact_mod_cast hdiv

private lemma log_succ_sub_log_le_inv {j : ℕ} (hj : 1 ≤ j) :
    Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ 1 / (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  rw [← Real.log_div (by positivity) hj_pos.ne']
  have hdiv : ((j + 1 : ℕ) : ℝ) / (j : ℝ) = 1 + 1 / (j : ℝ) := by
    push_cast; field_simp [hj_pos.ne']
  rw [hdiv]
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (j : ℝ))]

private lemma one_sixteenth_log_two_le : (1 / 16 : ℝ) * Real.log 2 ≤ 1 / 22 := by
  have hbound := Real.log_div_le_sum_range_add (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) 2
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at hbound
  norm_num [Finset.sum_range_succ] at hbound
  linarith

private lemma sum_Ico_one_sixteenth_log_sub {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ Finset.Ico 1 q, (1 / 16 : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
      (1 / 16 : ℝ) * Real.log (q : ℝ) := by
  rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) hq,
    Nat.cast_one, Real.log_one, sub_zero]

private lemma neg_sum_log_grid_ge_of_lt_quarter {q : ℕ} (hq : 1 ≤ q) {ε : ℕ → ℝ}
    (hε : ∀ j < q, 0 < ε j ∧ ε j < 1 / 4) :
    (1 / 16 : ℝ) * Real.log (q : ℝ) ≤
      -((∑ j ∈ Finset.range q, Real.log (((j : ℝ) + ε j) / (q : ℝ))) -
          (q : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, Real.log x) := by
  rw [sum_sub_cell_integral_log_split hq (hε 0 hq).1, neg_add, ← Finset.sum_neg_distrib]
  have h0_pos : 0 ≤ -(Real.log (ε 0) + 1) := by
    obtain ⟨h0_lo, h0_hi⟩ := hε 0 hq
    have hlt := Real.log_lt_log h0_lo (h0_hi.trans exp_neg_one_bounds.1)
    rw [Real.log_exp] at hlt; linarith
  have hterm : ∀ j ∈ Finset.Ico 1 q,
      (1 / 16 : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) ≤
        -(Real.log (((j : ℝ) + ε j) / (q : ℝ)) -
          (q : ℝ) * ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), Real.log t) :=
    fun j hj ↦ by
      obtain ⟨hj1, hjq⟩ := Finset.mem_Ico.mp hj
      obtain ⟨hε0, hε1⟩ := hε j hjq
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      rw [sub_cell_integral_log_pos hq hj1 hε0]
      have hu_hi : Real.log (1 + ε j / (j : ℝ)) ≤ 1 / (4 * (j : ℝ)) := by
        have h1 := (log_one_add_div_bounds hj1 hε0.le (by linarith)).2
        have h2 := div_le_div_of_nonneg_right hε1.le hj_pos.le
        have h3 : (1 / 4 : ℝ) / (j : ℝ) = 1 / (4 * (j : ℝ)) := by ring
        linarith
      have hv_lo := mul_succ_log_one_add_inv_ge hj1
      have hden : 0 < 2 * (j : ℝ) + 1 := by positivity
      have hrat : (1 : ℝ) / (16 * (j : ℝ)) ≤ 1 / (2 * (j : ℝ) + 1) - 1 / (4 * (j : ℝ)) := by
        have hrew : 1 / (2 * (j : ℝ) + 1) - 1 / (4 * (j : ℝ)) =
            (2 * (j : ℝ) - 1) / (4 * (j : ℝ) * (2 * (j : ℝ) + 1)) := by
          field_simp [hj_pos.ne', hden.ne']; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hlog_step := log_succ_sub_log_le_inv hj1
      have hrew16 : (1 / 16 : ℝ) * (1 / (j : ℝ)) = 1 / (16 * (j : ℝ)) := by ring
      linarith
  linarith [Finset.sum_le_sum hterm, sum_Ico_one_sixteenth_log_sub hq]

private lemma sum_log_grid_ge_of_gt_three_quarters {q : ℕ} (hq : 1 ≤ q) {ε : ℕ → ℝ}
    (hε : ∀ j < q, 3 / 4 < ε j ∧ ε j < 1) :
    (1 / 16 : ℝ) * Real.log (q : ℝ) ≤
      (∑ j ∈ Finset.range q, Real.log (((j : ℝ) + ε j) / (q : ℝ))) -
        (q : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, Real.log x := by
  rw [sum_sub_cell_integral_log_split hq (by linarith [(hε 0 hq).1])]
  have h0_pos : 0 ≤ Real.log (ε 0) + 1 := by
    have hlt := Real.log_lt_log (Real.exp_pos (-1)) (exp_neg_one_bounds.2.1.trans (hε 0 hq).1)
    rw [Real.log_exp] at hlt; linarith
  have hterm : ∀ j ∈ Finset.Ico 1 q,
      (1 / 16 : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) ≤
        Real.log (((j : ℝ) + ε j) / (q : ℝ)) -
          (q : ℝ) * ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), Real.log t :=
    fun j hj ↦ by
      obtain ⟨hj1, hjq⟩ := Finset.mem_Ico.mp hj
      obtain ⟨hε0, _⟩ := hε j hjq
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      rw [sub_cell_integral_log_pos hq hj1 (by linarith)]
      have hden : 8 * (j : ℝ) + 3 ≠ 0 := by positivity
      have hu_lo : 6 / (8 * (j : ℝ) + 3) ≤ Real.log (1 + ε j / (j : ℝ)) := by
        have hmono : Real.log (1 + (3 / 4 : ℝ) / (j : ℝ)) ≤ Real.log (1 + ε j / (j : ℝ)) :=
          Real.log_le_log (by positivity) (by gcongr)
        have hrat :=
          Real.le_log_one_add_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) / (j : ℝ))
        have hrew : 2 * ((3 / 4 : ℝ) / (j : ℝ)) / ((3 / 4 : ℝ) / (j : ℝ) + 2) =
            6 / (8 * (j : ℝ) + 3) := by field_simp [hj_pos.ne', hden]; ring
        linarith
      have hv_hi := mul_succ_log_one_add_inv_le hj1
      have hdiff_eq : 6 / (8 * (j : ℝ) + 3) - 1 / (2 * (j : ℝ)) =
          (4 * (j : ℝ) - 3) / (2 * (j : ℝ) * (8 * (j : ℝ) + 3)) := by
        field_simp [hj_pos.ne', hden]; ring
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · simp only [Nat.cast_one, Nat.reduceAdd, Real.log_one, sub_zero] at *
        have hval : (4 * (1 : ℝ) - 3) / (2 * (1 : ℝ) * (8 * (1 : ℝ) + 3)) = 1 / 22 := by norm_num
        linarith [one_sixteenth_log_two_le]
      · have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        have hrat2 : (1 : ℝ) / (16 * (j : ℝ)) ≤
            (4 * (j : ℝ) - 3) / (2 * (j : ℝ) * (8 * (j : ℝ) + 3)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hlog_step := log_succ_sub_log_le_inv hj1
        have hrew16 : (1 / 16 : ℝ) * (1 / (j : ℝ)) = 1 / (16 * (j : ℝ)) := by ring
        linarith
  linarith [Finset.sum_le_sum hterm, sum_Ico_one_sixteenth_log_sub hq]

private lemma periodicBirkhoffSum_mul_eq_sum_range (f : ℝ → ℝ) (α : ℝ) (b m : ℕ) :
    periodicBirkhoffSum f α 0 (b * m) =
      ∑ b' ∈ Finset.range b, periodicBirkhoffSum f α (((b' * m : ℕ) : ℝ) * α) m := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, periodicBirkhoffSum_add, zero_add, Finset.sum_range_succ, ih]

private lemma setIntegral_log_fract_sub_Ico (c : ℝ) :
    ∫ x in Set.Ico (0 : ℝ) 1, Real.log (Int.fract (x - c)) =
      ∫ x in Set.Ico (0 : ℝ) 1, Real.log x := by
  let f₀ : ℝ → ℝ := fun x ↦ Real.log (Int.fract x)
  have hf₀_per : Function.Periodic f₀ 1 := fun x ↦ by dsimp only [f₀]; rw [Int.fract_add_one]
  rw [setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one]
  have hcongr : ∫ x in (0 : ℝ)..1, Real.log (Int.fract (x - c)) =
      ∫ x in (0 : ℝ)..1, f₀ (x + -c) :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp only [f₀]; rw [sub_eq_add_neg]
  rw [hcongr, intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 (-c),
    hf₀_per.intervalIntegral_add_eq (-c) 0, zero_add,
    ← setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one, setIntegral_log_fract_Ico,
    setIntegral_log_Ico_zero_one]

private lemma sum_log_fract_convDen_block_eq {α q_real ξ : ℝ} (hα : Irrational α)
    (k b' : ℕ) (n' a_shift : ℤ) {θ : ℕ → ℝ}
    (hq_eq : q_real = (n' : ℝ) / (convDen α k : ℝ))
    (hα_eq : α = ((convNum α k : ℝ) + ξ) / (convDen α k : ℝ))
    (hθ_mem : ∀ n ∈ Finset.Icc 1 (convDen α k), 0 < θ n ∧ θ n < 1)
    (hθ_eq : ∀ n ∈ Finset.Icc 1 (convDen α k),
      ((b' * convDen α k + n : ℕ) : ℝ) * ξ - (n' : ℝ) = (a_shift : ℝ) + θ n) :
    ∃ g : ℕ → ℕ, (∀ j < convDen α k, g j ∈ Finset.Icc 1 (convDen α k)) ∧
      (∑ n ∈ Finset.Icc 1 (convDen α k),
          Real.log (Int.fract ((n : ℝ) * α + ((b' * convDen α k : ℕ) : ℝ) * α - q_real))) =
        ∑ j ∈ Finset.range (convDen α k),
          Real.log (((j : ℝ) + θ (g j)) / (convDen α k : ℝ)) := by
  let m : ℕ := convDen α k
  let p : ℤ := convNum α k
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα k)
  obtain ⟨g, hg_mem, hg_bij, hg_div⟩ := exists_convDen_perm_shifted α hα k a_shift
  refine ⟨g, hg_mem, ?_⟩
  rw [← Finset.sum_bij (fun j _ ↦ g j) (fun j hj ↦ hg_bij.mapsTo hj)
    (fun j₁ hj₁ j₂ hj₂ h ↦ hg_bij.injOn hj₁ hj₂ h)
    (fun n hn ↦ let ⟨j, hj, hgj⟩ := hg_bij.surjOn hn; ⟨j, Finset.mem_coe.mpr hj, hgj⟩)
    (fun _ _ ↦ rfl)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := Finset.mem_range.mp hj
  obtain ⟨c, hc⟩ := hg_div j hjm
  have hc' : (a_shift : ℝ) + (g j : ℝ) * (p : ℝ) = (c : ℝ) * (m : ℝ) + (j : ℝ) := hc
  have hgj_mem := hg_mem j hjm
  have hθ_rel := hθ_eq (g j) hgj_mem
  have harg : (g j : ℝ) * α + ((b' * m : ℕ) : ℝ) * α - q_real =
      (((b' : ℤ) * p + c : ℤ) : ℝ) + ((j : ℝ) + θ (g j)) / (m : ℝ) := by
    rw [hα_eq, hq_eq]
    change (g j : ℝ) * (((p : ℝ) + ξ) / (m : ℝ)) + ((b' * m : ℕ) : ℝ) * (((p : ℝ) + ξ) / (m : ℝ)) -
        (n' : ℝ) / (m : ℝ) = (((b' : ℤ) * p + c : ℤ) : ℝ) + ((j : ℝ) + θ (g j)) / (m : ℝ)
    push_cast at hθ_rel ⊢; field_simp [hmR.ne']; linarith
  obtain ⟨hθ0, hθ1⟩ := hθ_mem (g j) hgj_mem
  have hIco : ((j : ℝ) + θ (g j)) / (m : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by positivity) hmR.le, (div_lt_one hmR).mpr ?_⟩
    have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
    linarith
  rw [harg, Int.fract_intCast_add, Int.fract_eq_self.mpr hIco]

private lemma convDen_mul_cfApproxDist_pred_lt {α : ℝ} (hα : Irrational α) {K : ℕ} (hK : 1 ≤ K) :
    (convDen α (K - 1) : ℝ) * cfApproxDist α (K - 1) < 1 / (cfPartQuotNat α K : ℝ) ∧
      α = ((convNum α (K - 1) : ℝ) + (-1 : ℝ) ^ (K - 1) * cfApproxDist α (K - 1)) /
        (convDen α (K - 1) : ℝ) := by
  have hmR : (0 : ℝ) < (convDen α (K - 1) : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα (K - 1))
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
    rw [Nat.add_sub_cancel] at hmR ⊢
    have haK_pos : (0 : ℝ) < (cfPartQuotNat α (k + 1) : ℝ) := by
      exact_mod_cast one_le_cfPartQuotNat_succ hα k
    have hΔ_lt := cfApproxDist_lt_one_div_convDen hα k
    have hqK_ge :
        (cfPartQuotNat α (k + 1) : ℝ) * (convDen α k : ℝ) ≤ (convDen α (k + 1) : ℝ) := by
      exact_mod_cast (by
        rw [convDen_succ_eq]
        exact Nat.le_add_right _ _ : cfPartQuotNat α (k + 1) * convDen α k ≤ convDen α (k + 1))
    calc (convDen α k : ℝ) * cfApproxDist α k
        < (convDen α k : ℝ) * (1 / (convDen α (k + 1) : ℝ)) := mul_lt_mul_of_pos_left hΔ_lt hmR
      _ ≤ (convDen α k : ℝ) * (1 / ((cfPartQuotNat α (k + 1) : ℝ) * (convDen α k : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hqK_ge) hmR.le
      _ = 1 / (cfPartQuotNat α (k + 1) : ℝ) := by field_simp [hmR.ne', haK_pos.ne']
  · have hsign := cfApproxDist_eq_neg_one_pow_mul hα (K - 1)
    have hsq : (-1 : ℝ) ^ (K - 1) * (-1 : ℝ) ^ (K - 1) = 1 := by rw [← mul_pow]; norm_num
    have hmul : (convDen α (K - 1) : ℝ) * α - (convNum α (K - 1) : ℝ) =
        (-1 : ℝ) ^ (K - 1) * cfApproxDist α (K - 1) := by
      rw [hsign, ← mul_assoc, hsq, one_mul]
    field_simp [hmR.ne']; linarith

/-- Main-term lower bound for a rational shift of `x ↦ Real.log (Int.fract (x - q))` along
`b * convDen α (K - 1)` steps: for irrational `α : ℝ`, any `q : ℚ`, `1 ≤ K` with
`q.den ∣ convDen α (K - 1)`, and any `b : ℕ` with `δ * cfPartQuotNat α K ≤ b` and
`b ≤ cfPartQuotNat α K / 4`,
`(1 / 16) * δ * cfPartQuotNat α K * Real.log (convDen α (K - 1)) ≤
(-1) ^ K * periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - q))) α 0 (b * convDen α (K - 1))`.
-/
theorem le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub {α : ℝ} (hα : Irrational α)
    (q : ℚ) {δ : ℝ} {K b : ℕ} (hK : 1 ≤ K) (hdvd : q.den ∣ convDen α (K - 1))
    (hb_lo : δ * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ))
    (hb_hi : (b : ℝ) ≤ (cfPartQuotNat α K : ℝ) / 4) :
    (1 / 16 : ℝ) * δ * (cfPartQuotNat α K : ℝ) * Real.log (convDen α (K - 1) : ℝ) ≤
      (-1 : ℝ) ^ K * periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α 0
        (b * convDen α (K - 1)) := by
  let m : ℕ := convDen α (K - 1)
  have hm : 1 ≤ m := one_le_convDen hα (K - 1)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_m_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  let f : ℝ → ℝ := fun x ↦ Real.log (Int.fract (x - (q : ℝ)))
  rw [periodicBirkhoffSum_mul_eq_sum_range f α b m, Finset.mul_sum]
  obtain ⟨u, hu⟩ := hdvd
  let n' : ℤ := q.num * (u : ℤ)
  have hq_eq : (q : ℝ) = (n' : ℝ) / (m : ℝ) := by
    have hs_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hm_eq : (m : ℝ) = (q.den : ℝ) * (u : ℝ) := by exact_mod_cast hu
    have hu_ne : (u : ℝ) ≠ 0 := fun hu0 ↦ hmR.ne' (by rw [hu0, mul_zero] at hm_eq; exact hm_eq)
    rw [Rat.cast_def, hm_eq]; dsimp only [n']; push_cast; field_simp [hs_pos.ne', hu_ne]
  let Δ : ℝ := cfApproxDist α (K - 1)
  have hΔ_pos : 0 < Δ := cfApproxDist_pos hα (K - 1)
  obtain ⟨hmΔ_lt, hα_eq⟩ := convDen_mul_cfApproxDist_pred_lt hα hK
  have hblock : ∀ b' ∈ Finset.range b,
      (1 / 16 : ℝ) * Real.log (m : ℝ) ≤
        (-1 : ℝ) ^ K * periodicBirkhoffSum f α (((b' * m : ℕ) : ℝ) * α) m := fun b' hb' ↦ by
    have hb'_lt : b' < b := Finset.mem_range.mp hb'
    let η : ℕ → ℝ := fun n ↦ ((b' * m + n : ℕ) : ℝ) * Δ
    have hη_bounds : ∀ n ∈ Finset.Icc 1 m, 0 < η n ∧ η n < 1 / 4 := fun n hn ↦ by
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have hpos : (0 : ℝ) < ((b' * m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < _)
      have hle_bm : b' * m + n ≤ b * m := by
        have := Nat.mul_le_mul_right m (show b' + 1 ≤ b from hb'_lt)
        rw [Nat.succ_mul] at this; omega
      have haK_pos : (0 : ℝ) < (cfPartQuotNat α K : ℝ) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
        exact_mod_cast one_le_cfPartQuotNat_succ hα k
      refine ⟨mul_pos hpos hΔ_pos, ?_⟩
      calc ((b' * m + n : ℕ) : ℝ) * Δ
          ≤ ((b * m : ℕ) : ℝ) * Δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle_bm) hΔ_pos.le
        _ = (b : ℝ) * ((m : ℝ) * Δ) := by push_cast; ring
        _ ≤ ((cfPartQuotNat α K : ℝ) / 4) * ((m : ℝ) * Δ) :=
            mul_le_mul_of_nonneg_right hb_hi (by positivity)
        _ < ((cfPartQuotNat α K : ℝ) / 4) * (1 / (cfPartQuotNat α K : ℝ)) :=
            mul_lt_mul_of_pos_left hmΔ_lt (by positivity)
        _ = 1 / 4 := by field_simp [haK_pos.ne']
    rw [periodicBirkhoffSum_def, setIntegral_log_fract_sub_Ico]
    rcases Nat.even_or_odd K with hKeven | hKodd
    · have hpowKm1 : (-1 : ℝ) ^ (K - 1) = -1 := by
        obtain ⟨r, hr⟩ := hKeven; exact Odd.neg_one_pow ⟨r - 1, by omega⟩
      obtain ⟨g, hg_mem, hsum_eq⟩ := sum_log_fract_convDen_block_eq hα (K - 1) b' n' (-n' - 1)
        (θ := fun n ↦ 1 - η n) hq_eq hα_eq
        (fun n hn ↦ ⟨by linarith [(hη_bounds n hn).2], by linarith [(hη_bounds n hn).1]⟩)
        (fun n _ ↦ by rw [hpowKm1]; dsimp only [η]; push_cast; ring)
      rw [hKeven.neg_one_pow, one_mul, hsum_eq]
      exact sum_log_grid_ge_of_gt_three_quarters hm fun j hj ↦
        ⟨by linarith [(hη_bounds (g j) (hg_mem j hj)).2],
          by linarith [(hη_bounds (g j) (hg_mem j hj)).1]⟩
    · have hpowKm1 : (-1 : ℝ) ^ (K - 1) = 1 := by
        obtain ⟨r, hr⟩ := hKodd; exact Even.neg_one_pow ⟨r, by omega⟩
      obtain ⟨g, hg_mem, hsum_eq⟩ := sum_log_fract_convDen_block_eq hα (K - 1) b' n' (-n')
        (θ := η) hq_eq hα_eq
        (fun n hn ↦ ⟨(hη_bounds n hn).1, by linarith [(hη_bounds n hn).2]⟩)
        (fun n _ ↦ by rw [hpowKm1]; dsimp only [η]; push_cast; ring)
      rw [hKodd.neg_one_pow, neg_one_mul, hsum_eq]
      exact neg_sum_log_grid_ge_of_lt_quarter hm fun j hj ↦ hη_bounds (g j) (hg_mem j hj)
  calc (1 / 16 : ℝ) * δ * (cfPartQuotNat α K : ℝ) * Real.log (m : ℝ)
      = (δ * (cfPartQuotNat α K : ℝ)) * ((1 / 16 : ℝ) * Real.log (m : ℝ)) := by ring
    _ ≤ (b : ℝ) * ((1 / 16 : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hb_lo (by positivity)
    _ = ∑ _ ∈ Finset.range b, (1 / 16 : ℝ) * Real.log (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ b' ∈ Finset.range b,
          (-1 : ℝ) ^ K * periodicBirkhoffSum f α (((b' * m : ℕ) : ℝ) * α) m :=
        Finset.sum_le_sum hblock

/-- Ostrowski-digit specialization of the main-term lower bound for a rational shift: for
irrational `α : ℝ`, `q : ℚ`, `K N : ℕ` with `q.den ∣ convDen α (K - 1)`,
`convDen α (K - 1) ≤ N`, `N < convDen α K`, `δ * cfPartQuotNat α K ≤ ostrowskiDigit α N (K - 1)`,
and `ostrowskiDigit α N (K - 1) ≤ cfPartQuotNat α K / 4`,
`(1 / 16) * δ * cfPartQuotNat α K * Real.log (convDen α (K - 1)) ≤
(-1) ^ K * periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - q))) α 0
(ostrowskiDigit α N (K - 1) * convDen α (K - 1))`. -/
theorem le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub_ostrowskiDigit {α : ℝ}
    (hα : Irrational α) (q : ℚ) {δ : ℝ} {K N : ℕ}
    (hdvd : q.den ∣ convDen α (K - 1))
    (hN_lo : convDen α (K - 1) ≤ N) (hN_hi : N < convDen α K)
    (hb_lo : δ * (cfPartQuotNat α K : ℝ) ≤ (ostrowskiDigit α N (K - 1) : ℝ))
    (hb_hi : (ostrowskiDigit α N (K - 1) : ℝ) ≤ (cfPartQuotNat α K : ℝ) / 4) :
    (1 / 16 : ℝ) * δ * (cfPartQuotNat α K : ℝ) * Real.log (convDen α (K - 1) : ℝ) ≤
      (-1 : ℝ) ^ K * periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α 0
        (ostrowskiDigit α N (K - 1) * convDen α (K - 1)) := by
  have hK : 1 ≤ K := by
    by_contra hK0
    have h0 : K = 0 := by omega
    subst h0
    exact (hN_lo.trans_lt hN_hi).false
  exact le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub hα q hK hdvd hb_lo hb_hi

/-- Existential constant formulation of the main-term lower bound for a rational shift: there
exist absolute constants `c₀ > 0` and `A₀ : ℕ` (witnessed by `c₀ = 1 / 16` and `A₀ = 1`) such that
for every irrational `α : ℝ`, `q : ℚ`, `δ > 0`, `K ≥ 1` with `q.den ∣ convDen α (K - 1)` and
`A₀ ≤ cfPartQuotNat α K`, and every `N : ℕ` with `convDen α (K - 1) < N < convDen α K` and
`δ * cfPartQuotNat α K < ostrowskiDigit α N (K - 1) < cfPartQuotNat α K / 4`,
`c₀ * δ * cfPartQuotNat α K * Real.log (convDen α (K - 1)) ≤
(-1) ^ K * periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - q))) α 0
(ostrowskiDigit α N (K - 1) * convDen α (K - 1))`. -/
theorem exists_le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub :
    ∃ c₀ > (0 : ℝ), ∃ A₀ : ℕ,
      ∀ {α : ℝ}, Irrational α → ∀ (q : ℚ) {δ : ℝ}, 0 < δ →
      ∀ {K : ℕ}, 1 ≤ K → q.den ∣ convDen α (K - 1) → A₀ ≤ cfPartQuotNat α K →
      ∀ {N : ℕ}, convDen α (K - 1) < N → N < convDen α K →
        δ * (cfPartQuotNat α K : ℝ) < (ostrowskiDigit α N (K - 1) : ℝ) →
        (ostrowskiDigit α N (K - 1) : ℝ) < (cfPartQuotNat α K : ℝ) / 4 →
        c₀ * δ * (cfPartQuotNat α K : ℝ) * Real.log (convDen α (K - 1) : ℝ) ≤
          (-1 : ℝ) ^ K * periodicBirkhoffSum (fun x ↦ Real.log (Int.fract (x - (q : ℝ)))) α 0
            (ostrowskiDigit α N (K - 1) * convDen α (K - 1)) :=
  ⟨1 / 16, by norm_num, 1, fun hα q _ _ _ hK hdvd _ _ _ _ hb_lo hb_hi ↦
    le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub hα q hK hdvd hb_lo.le hb_hi.le⟩

end MainTermEstimate

end Papers.arxiv_2303_15992
