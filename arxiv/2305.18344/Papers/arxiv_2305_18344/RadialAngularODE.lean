/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Explicit Radial and Angular Solutions for Harmonic Spinors on Scalar-Flat Metrics

This module defines the radial and angular power indices, explicit radial functions
`u₁, u₂, u₃, u₄`, explicit angular functions `v₁, v₂, v₃, v₄`, and polar-to-Cartesian coordinate
map for harmonic spinors on scalar-flat Eguchi--Hanson metrics with parameter `d > 2` and neck
radius `r₀ > 0`, and proves the corresponding first-order ODEs, sign laws, asymptotic limits,
and polar singularity equivalences.

## Main declarations

- **Power indices**: `radExpMinus`, `radExpPlus`, `angExpAMinus`, `angExpAPlus`,
  `angExpBMinus`, `angExpBPlus`, `angExpAPlus_sub_angExpAMinus`, `angExpBPlus_sub_angExpBMinus`.
- **Radial solutions and ODEs**: `radU1`–`radU4`, symmetry and product identities
  (`radU2_eq_radU1_neg`, `radU4_eq_radU3_neg`, `radU1_mul_radU3`), positivity and smoothness on
  `Set.Ioi r₀`, and first-order ODEs (`hasDerivAt_radU1`–`4`, `hasDerivAt_radU1_AB`–`4`, and
  `radU1_reduced_ode`–`4`).
- **Angular solutions and ODEs**: `angV1`–`angV4`, index rewrites (`angV1_eq_exp`,
  `angV2_eq_exp`), positivity and smoothness on `Set.Ioo 0 Real.pi`, and first-order ODEs
  (`hasDerivAt_angV1`–`4`).
- **Exponent sign laws and asymptotic limits**: radial sign trichotomy (`m = 0`, `m ≤ -1`, `1 ≤ m`),
  radial blowup/vanishing limits as `r → nhdsWithin r₀ (Set.Ioi r₀)`, and angular blowup/finite
  limits as `θ → nhdsWithin 0 (Set.Ioi 0)` and `θ → nhdsWithin Real.pi (Set.Iio Real.pi)`.
- **Polar-to-Cartesian relations**: `polarToCartesian`,
  `sum_sq_polarToCartesian`, `angu_sing_sin`, `angu_sing_cos`.

## Source correspondence

* `main.tex` (`arXiv:2305.18344v1`, Section 4):
  - Explicit radial solutions `\label{uu}` (lines 414–417): `radU1`–`radU4`.
  - Explicit angular solutions `\label{vv}` (lines 425–426): `angV1`–`angV4`.
  - Separated radial and angular ODEs (lines 473–483, 494, 504–508):
    `hasDerivAt_radU1`–`4`, `radU1_reduced_ode`–`4`, `hasDerivAt_angV1`–`4`.
  - Polar-to-Cartesian map and singular loci `\label{angu_sing}` (lines 513–519):
    `polarToCartesian`, `sum_sq_polarToCartesian`, `angu_sing_sin`, `angu_sing_cos`.
  - Power indices `\label{abmn}` (lines 522–529): `radExpMinus`, `radExpPlus`, `angExpAMinus`,
    `angExpAPlus`, `angExpBMinus`, `angExpBPlus`, `angExpAPlus_sub_angExpAMinus`,
    `angExpBPlus_sub_angExpBMinus`.
  - Exponent sign trichotomy and asymptotics for Proposition 4.1 (lines 551–570):
    sign lemmas, `tendsto_radU1`–`4`, and `tendsto_angV1`–`4`.
-/

@[expose] public section

namespace Papers.arxiv_2305_18344

open Filter Set
open scoped Topology

/-! ### Power Indices -/

/-- Radial exponent `a_m^- = (1 - d - d * m) / (2 * d)`. -/
noncomputable def radExpMinus (d : ℕ) (m : ℤ) : ℝ := ((1 : ℝ) - d - d * m) / (2 * d)

/-- Radial exponent `a_m^+ = (1 - d + d * m) / (2 * d)`. -/
noncomputable def radExpPlus (d : ℕ) (m : ℤ) : ℝ := ((1 : ℝ) - d + d * m) / (2 * d)

/-- Angular exponent `a_{mn}^- = n + 1 / 2 + (d / 2) * (-m - 1 / 2)`. -/
noncomputable def angExpAMinus (d : ℕ) (m n : ℤ) : ℝ :=
  n + (1 / 2 : ℝ) + (d : ℝ) / 2 * (-(m : ℝ) - 1 / 2)

/-- Angular exponent `a_{mn}^+ = n + 1 / 2 + (d / 2) * (-m + 1 / 2)`. -/
noncomputable def angExpAPlus (d : ℕ) (m n : ℤ) : ℝ :=
  n + (1 / 2 : ℝ) + (d : ℝ) / 2 * (-(m : ℝ) + 1 / 2)

/-- Angular exponent `b_{mn}^- = n + 1 / 2 + (d / 2) * (m - 1 / 2)`. -/
noncomputable def angExpBMinus (d : ℕ) (m n : ℤ) : ℝ :=
  n + (1 / 2 : ℝ) + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)

/-- Angular exponent `b_{mn}^+ = n + 1 / 2 + (d / 2) * (m + 1 / 2)`. -/
noncomputable def angExpBPlus (d : ℕ) (m n : ℤ) : ℝ :=
  n + (1 / 2 : ℝ) + (d : ℝ) / 2 * ((m : ℝ) + 1 / 2)

theorem radExpMinus_def (d : ℕ) (m : ℤ) :
    radExpMinus d m = ((1 : ℝ) - d - d * m) / (2 * d) := rfl

theorem radExpPlus_def (d : ℕ) (m : ℤ) :
    radExpPlus d m = ((1 : ℝ) - d + d * m) / (2 * d) := rfl

theorem angExpAMinus_def (d : ℕ) (m n : ℤ) :
    angExpAMinus d m n = n + (1 / 2 : ℝ) + (d : ℝ) / 2 * (-(m : ℝ) - 1 / 2) := rfl

theorem angExpAPlus_def (d : ℕ) (m n : ℤ) :
    angExpAPlus d m n = n + (1 / 2 : ℝ) + (d : ℝ) / 2 * (-(m : ℝ) + 1 / 2) := rfl

theorem angExpBMinus_def (d : ℕ) (m n : ℤ) :
    angExpBMinus d m n = n + (1 / 2 : ℝ) + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) := rfl

theorem angExpBPlus_def (d : ℕ) (m n : ℤ) :
    angExpBPlus d m n = n + (1 / 2 : ℝ) + (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) := rfl

/-- Symmetry `a_m^+ = a_{-m}^-`. -/
theorem radExpPlus_eq_radExpMinus_neg (d : ℕ) (m : ℤ) :
    radExpPlus d m = radExpMinus d (-m) := by
  simp [radExpPlus_def, radExpMinus_def]

/-- Symmetry `a_m^- = a_{-m}^+`. -/
theorem radExpMinus_eq_radExpPlus_neg (d : ℕ) (m : ℤ) :
    radExpMinus d m = radExpPlus d (-m) := by
  simp [radExpPlus_def, radExpMinus_def]; ring

/-- Difference `a_{mn}^+ - a_{mn}^- = d / 2`. -/
theorem angExpAPlus_sub_angExpAMinus (d : ℕ) (m n : ℤ) :
    angExpAPlus d m n - angExpAMinus d m n = (d : ℝ) / 2 := by
  simp [angExpAPlus_def, angExpAMinus_def]; ring

/-- Difference `b_{mn}^+ - b_{mn}^- = d / 2`. -/
theorem angExpBPlus_sub_angExpBMinus (d : ℕ) (m n : ℤ) :
    angExpBPlus d m n - angExpBMinus d m n = (d : ℝ) / 2 := by
  simp [angExpBPlus_def, angExpBMinus_def]; ring

/-! ### Exponent Sign Laws (`m = 0`, `m ≤ -1`, `1 ≤ m`) -/

private lemma natCast_gt_two {d : ℕ} (hd : 2 < d) : (2 : ℝ) < d := by exact_mod_cast hd

private lemma natCast_pos_of_two_lt {d : ℕ} (hd : 2 < d) : (0 : ℝ) < d :=
  lt_trans zero_lt_two (natCast_gt_two hd)

/-- For `d > 2` and `m = 0`, `a_0^- < 0`. -/
theorem radExpMinus_zero_neg {d : ℕ} (hd : 2 < d) : radExpMinus d 0 < 0 := by
  rw [radExpMinus_def]; have hd2 := natCast_gt_two hd
  simp only [Int.cast_zero, mul_zero, sub_zero]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- For `d > 2` and `m = 0`, `a_0^+ < 0`. -/
theorem radExpPlus_zero_neg {d : ℕ} (hd : 2 < d) : radExpPlus d 0 < 0 := by
  rw [radExpPlus_eq_radExpMinus_neg, neg_zero]; exact radExpMinus_zero_neg hd

/-- For `d > 2` and `m = 0`, `-1 / 2 - a_0^- < 0`. -/
theorem neg_half_sub_radExpMinus_zero_neg {d : ℕ} (hd : 2 < d) :
    -(1 / 2 : ℝ) - radExpMinus d 0 < 0 := by
  rw [radExpMinus_def]; have hd0 := natCast_pos_of_two_lt hd
  rw [show -(1 / 2 : ℝ) - ((1 : ℝ) - d - d * (0 : ℤ)) / (2 * d) = -1 / (2 * d) by
    field_simp; ring]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- For `d > 2` and `m = 0`, `-1 / 2 - a_0^+ < 0`. -/
theorem neg_half_sub_radExpPlus_zero_neg {d : ℕ} (hd : 2 < d) :
    -(1 / 2 : ℝ) - radExpPlus d 0 < 0 := by
  rw [radExpPlus_eq_radExpMinus_neg, neg_zero]; exact neg_half_sub_radExpMinus_zero_neg hd

/-- For `d > 2` and `m ≤ -1`, `a_m^- > 0`. -/
theorem radExpMinus_pos_of_le_neg_one {d : ℕ} {m : ℤ} (hd : 2 < d) (hm : m ≤ -1) :
    0 < radExpMinus d m := by
  rw [radExpMinus_def]; have hd0 := natCast_pos_of_two_lt hd
  have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  exact div_pos (by nlinarith) (by positivity)

/-- For `d > 2` and `m ≤ -1`, `-1 / 2 - a_m^+ > 0`. -/
theorem neg_half_sub_radExpPlus_pos_of_le_neg_one {d : ℕ} {m : ℤ} (hd : 2 < d) (hm : m ≤ -1) :
    0 < -(1 / 2 : ℝ) - radExpPlus d m := by
  rw [radExpPlus_def]; have hd2 := natCast_gt_two hd
  have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  rw [show -(1 / 2 : ℝ) - ((1 : ℝ) - d + d * m) / (2 * d) = (-1 - d * m) / (2 * d) by
    field_simp; ring]
  exact div_pos (by nlinarith) (by linarith)

/-- For `d > 2` and `m ≤ -1`, `a_m^+ < 0`. -/
theorem radExpPlus_neg_of_le_neg_one {d : ℕ} {m : ℤ} (hd : 2 < d) (hm : m ≤ -1) :
    radExpPlus d m < 0 := by
  rw [radExpPlus_def]; have hd2 := natCast_gt_two hd
  have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)

/-- For `d > 2` and `m ≤ -1`, `-1 / 2 - a_m^- < 0`. -/
theorem neg_half_sub_radExpMinus_neg_of_le_neg_one {d : ℕ} {m : ℤ} (hd : 2 < d) (hm : m ≤ -1) :
    -(1 / 2 : ℝ) - radExpMinus d m < 0 := by
  rw [radExpMinus_def]; have hd2 := natCast_gt_two hd
  have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm
  rw [show -(1 / 2 : ℝ) - ((1 : ℝ) - d - d * m) / (2 * d) = (d * m - 1) / (2 * d) by
    field_simp; ring]
  exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)

/-- For `d > 2` and `1 ≤ m`, `a_m^- < 0`. -/
theorem radExpMinus_neg_of_one_le {d : ℕ} {m : ℤ} (hd : 2 < d) (hm : 1 ≤ m) :
    radExpMinus d m < 0 := by
  rw [radExpMinus_eq_radExpPlus_neg]; exact radExpPlus_neg_of_le_neg_one hd (by omega)

/-- For `d > 2` and `1 ≤ m`, `-1 / 2 - a_m^+ < 0`. -/
theorem neg_half_sub_radExpPlus_neg_of_one_le {d : ℕ} {m : ℤ} (hd : 2 < d) (hm : 1 ≤ m) :
    -(1 / 2 : ℝ) - radExpPlus d m < 0 := by
  rw [radExpPlus_eq_radExpMinus_neg]; exact neg_half_sub_radExpMinus_neg_of_le_neg_one hd (by omega)

/-- For `d > 2` and `1 ≤ m`, `a_m^+ > 0`. -/
theorem radExpPlus_pos_of_one_le {d : ℕ} {m : ℤ} (hd : 2 < d) (hm : 1 ≤ m) :
    0 < radExpPlus d m := by
  rw [radExpPlus_eq_radExpMinus_neg]; exact radExpMinus_pos_of_le_neg_one hd (by omega)

/-- For `d > 2` and `1 ≤ m`, `-1 / 2 - a_m^- > 0`. -/
theorem neg_half_sub_radExpMinus_pos_of_one_le {d : ℕ} {m : ℤ} (hd : 2 < d) (hm : 1 ≤ m) :
    0 < -(1 / 2 : ℝ) - radExpMinus d m := by
  rw [radExpMinus_eq_radExpPlus_neg]; exact neg_half_sub_radExpPlus_pos_of_le_neg_one hd (by omega)

/-! ### Explicit Radial Solutions -/

/-- Explicit radial factor `u₁(r)` in terms of `r₀` and `radExpMinus d m`. -/
noncomputable def radU1 (d : ℕ) (m : ℤ) (r₀ r : ℝ) : ℝ :=
  (r ^ 2 - r₀ ^ 2) ^ radExpMinus d m *
    (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ (-radExpMinus d m - (d : ℝ) * (1 + 2 * m) / 4)

/-- Explicit radial factor `u₂(r)` in terms of `r₀` and `radExpPlus d m`. -/
noncomputable def radU2 (d : ℕ) (m : ℤ) (r₀ r : ℝ) : ℝ :=
  (r ^ 2 - r₀ ^ 2) ^ radExpPlus d m *
    (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ (-radExpPlus d m - (d : ℝ) * (1 - 2 * m) / 4)

/-- Explicit radial factor `u₃(r)` in terms of `r₀` and `radExpMinus d m`. -/
noncomputable def radU3 (d : ℕ) (m : ℤ) (r₀ r : ℝ) : ℝ :=
  (1 / r) * (r ^ 2 - r₀ ^ 2) ^ (-(1 / 2 : ℝ) - radExpMinus d m) *
    (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^
      (-(1 / 2 : ℝ) + radExpMinus d m + (d : ℝ) * (1 + 2 * m) / 4)

/-- Explicit radial factor `u₄(r)` in terms of `r₀` and `radExpPlus d m`. -/
noncomputable def radU4 (d : ℕ) (m : ℤ) (r₀ r : ℝ) : ℝ :=
  (1 / r) * (r ^ 2 - r₀ ^ 2) ^ (-(1 / 2 : ℝ) - radExpPlus d m) *
    (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^
      (-(1 / 2 : ℝ) + radExpPlus d m + (d : ℝ) * (1 - 2 * m) / 4)

theorem radU1_def (d : ℕ) (m : ℤ) (r₀ r : ℝ) :
    radU1 d m r₀ r = (r ^ 2 - r₀ ^ 2) ^ radExpMinus d m *
      (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ (-radExpMinus d m - (d : ℝ) * (1 + 2 * m) / 4) := rfl

theorem radU2_def (d : ℕ) (m : ℤ) (r₀ r : ℝ) :
    radU2 d m r₀ r = (r ^ 2 - r₀ ^ 2) ^ radExpPlus d m *
      (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ (-radExpPlus d m - (d : ℝ) * (1 - 2 * m) / 4) := rfl

theorem radU3_def (d : ℕ) (m : ℤ) (r₀ r : ℝ) :
    radU3 d m r₀ r = (1 / r) * (r ^ 2 - r₀ ^ 2) ^ (-(1 / 2 : ℝ) - radExpMinus d m) *
      (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^
        (-(1 / 2 : ℝ) + radExpMinus d m + (d : ℝ) * (1 + 2 * m) / 4) := rfl

theorem radU4_def (d : ℕ) (m : ℤ) (r₀ r : ℝ) :
    radU4 d m r₀ r = (1 / r) * (r ^ 2 - r₀ ^ 2) ^ (-(1 / 2 : ℝ) - radExpPlus d m) *
      (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^
        (-(1 / 2 : ℝ) + radExpPlus d m + (d : ℝ) * (1 - 2 * m) / 4) := rfl

/-- Sign-reflection symmetry `u₂(d, m) = u₁(d, -m)`. -/
theorem radU2_eq_radU1_neg (d : ℕ) (m : ℤ) (r₀ r : ℝ) :
    radU2 d m r₀ r = radU1 d (-m) r₀ r := by
  simp only [radU2_def, radU1_def, radExpPlus_eq_radExpMinus_neg, Int.cast_neg]; ring_nf

/-- Sign-reflection symmetry `u₄(d, m) = u₃(d, -m)`. -/
theorem radU4_eq_radU3_neg (d : ℕ) (m : ℤ) (r₀ r : ℝ) :
    radU4 d m r₀ r = radU3 d (-m) r₀ r := by
  simp only [radU4_def, radU3_def, radExpPlus_eq_radExpMinus_neg, Int.cast_neg]; ring_nf

private lemma rad_sub_pos {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) : 0 < r ^ 2 - r₀ ^ 2 := by
  nlinarith

private lemma rad_add_pos {d : ℕ} {r₀ : ℝ} (hd : 2 < d) (hr₀ : 0 < r₀) (r : ℝ) :
    0 < r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2 := by
  have hd2 := natCast_gt_two hd; nlinarith

private lemma radPowProd_pos {d : ℕ} {r₀ r : ℝ} (p q : ℝ)
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    0 < (r ^ 2 - r₀ ^ 2) ^ p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q :=
  mul_pos (Real.rpow_pos_of_pos (rad_sub_pos hr₀ hr) p)
    (Real.rpow_pos_of_pos (rad_add_pos hd hr₀ r) q)

private lemma contDiffOn_radPowProd {d : ℕ} {r₀ : ℝ} (p q : ℝ) {k : WithTop ℕ∞}
    (hd : 2 < d) (hr₀ : 0 < r₀) :
    ContDiffOn ℝ k
      (fun r : ℝ => (r ^ 2 - r₀ ^ 2) ^ p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q)
      (Set.Ioi r₀) := by
  have h1 : ContDiffOn ℝ k (fun r : ℝ => r ^ 2 - r₀ ^ 2) (Set.Ioi r₀) :=
    ((contDiff_id.pow 2).sub contDiff_const).contDiffOn
  have h2 : ContDiffOn ℝ k (fun r : ℝ => r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) (Set.Ioi r₀) :=
    ((contDiff_id.pow 2).add contDiff_const).contDiffOn
  exact (h1.rpow_const_of_ne fun r hr => (rad_sub_pos hr₀ hr).ne').mul
    (h2.rpow_const_of_ne fun r _ => (rad_add_pos hd hr₀ r).ne')

/-- Product identity `u₁(r) * u₃(r) = (r * √((r² - r₀²)(r² + (d - 1) r₀²)))⁻¹`. -/
theorem radU1_mul_radU3 {d : ℕ} (m : ℤ) {r₀ r : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    radU1 d m r₀ r * radU3 d m r₀ r =
      (r * Real.sqrt ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2)))⁻¹ := by
  have ha := rad_sub_pos hr₀ hr; have hb := rad_add_pos hd hr₀ r
  rw [radU1_def, radU3_def]
  set a := r ^ 2 - r₀ ^ 2; set b := r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2
  set p := radExpMinus d m; set q := -p - (d : ℝ) * (1 + 2 * m) / 4
  have hre : a ^ p * b ^ q * (1 / r * a ^ (-(1 / 2 : ℝ) - p) * b ^ (-(1 / 2 : ℝ) + p +
      (d : ℝ) * (1 + 2 * m) / 4)) =
      (1 / r) * ((a ^ p * a ^ (-(1 / 2 : ℝ) - p)) * (b ^ q * b ^ (-q - 1 / 2))) := by
    rw [show -(1 / 2 : ℝ) + p + (d : ℝ) * (1 + 2 * m) / 4 = -q - 1 / 2 by simp [q]; ring]; ring
  rw [hre, ← Real.rpow_add ha, ← Real.rpow_add hb]
  rw [show p + (-(1 / 2 : ℝ) - p) = -(1 / 2 : ℝ) by ring,
    show q + (-q - 1 / 2) = -(1 / 2 : ℝ) by ring, ← Real.mul_rpow ha.le hb.le]
  rw [Real.rpow_neg (mul_pos ha hb).le, ← Real.sqrt_eq_rpow, one_div, ← mul_inv]

/-- Product identity `u₂(r) * u₄(r) = (r * √((r² - r₀²)(r² + (d - 1) r₀²)))⁻¹`. -/
theorem radU2_mul_radU4 {d : ℕ} (m : ℤ) {r₀ r : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    radU2 d m r₀ r * radU4 d m r₀ r =
      (r * Real.sqrt ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2)))⁻¹ := by
  rw [radU2_eq_radU1_neg, radU4_eq_radU3_neg]; exact radU1_mul_radU3 (-m) hd hr₀ hr

/-- Positivity of `u₁(r)` on `r > r₀ > 0` for `d > 2`. -/
theorem radU1_pos {d : ℕ} (m : ℤ) {r₀ r : ℝ} (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    0 < radU1 d m r₀ r := by rw [radU1_def]; exact radPowProd_pos _ _ hd hr₀ hr

/-- Positivity of `u₂(r)` on `r > r₀ > 0` for `d > 2`. -/
theorem radU2_pos {d : ℕ} (m : ℤ) {r₀ r : ℝ} (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    0 < radU2 d m r₀ r := by rw [radU2_eq_radU1_neg]; exact radU1_pos (-m) hd hr₀ hr

/-- Positivity of `u₃(r)` on `r > r₀ > 0` for `d > 2`. -/
theorem radU3_pos {d : ℕ} (m : ℤ) {r₀ r : ℝ} (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    0 < radU3 d m r₀ r := by
  rw [radU3_def, mul_assoc]
  exact mul_pos (one_div_pos.mpr (hr₀.trans hr)) (radPowProd_pos _ _ hd hr₀ hr)

/-- Positivity of `u₄(r)` on `r > r₀ > 0` for `d > 2`. -/
theorem radU4_pos {d : ℕ} (m : ℤ) {r₀ r : ℝ} (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    0 < radU4 d m r₀ r := by rw [radU4_eq_radU3_neg]; exact radU3_pos (-m) hd hr₀ hr

/-- Smoothness (`C^k` for all `k : WithTop ℕ∞`) of `u₁` on `Set.Ioi r₀`. -/
theorem contDiffOn_radU1 {d : ℕ} (m : ℤ) {r₀ : ℝ} {k : WithTop ℕ∞}
    (hd : 2 < d) (hr₀ : 0 < r₀) : ContDiffOn ℝ k (radU1 d m r₀) (Set.Ioi r₀) := by
  rw [show radU1 d m r₀ = fun r : ℝ => (r ^ 2 - r₀ ^ 2) ^ radExpMinus d m *
      (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ (-radExpMinus d m - (d : ℝ) * (1 + 2 * m) / 4) from
    funext (radU1_def d m r₀)]
  exact contDiffOn_radPowProd _ _ hd hr₀

/-- Smoothness (`C^k` for all `k : WithTop ℕ∞`) of `u₂` on `Set.Ioi r₀`. -/
theorem contDiffOn_radU2 {d : ℕ} (m : ℤ) {r₀ : ℝ} {k : WithTop ℕ∞}
    (hd : 2 < d) (hr₀ : 0 < r₀) : ContDiffOn ℝ k (radU2 d m r₀) (Set.Ioi r₀) := by
  rw [show radU2 d m r₀ = radU1 d (-m) r₀ from funext (radU2_eq_radU1_neg d m r₀)]
  exact contDiffOn_radU1 (-m) hd hr₀

/-- Smoothness (`C^k` for all `k : WithTop ℕ∞`) of `u₃` on `Set.Ioi r₀`. -/
theorem contDiffOn_radU3 {d : ℕ} (m : ℤ) {r₀ : ℝ} {k : WithTop ℕ∞}
    (hd : 2 < d) (hr₀ : 0 < r₀) : ContDiffOn ℝ k (radU3 d m r₀) (Set.Ioi r₀) := by
  have hinv : ContDiffOn ℝ k (fun r : ℝ => 1 / r) (Set.Ioi r₀) :=
    contDiffOn_const.div contDiffOn_id fun r hr => (hr₀.trans hr).ne'
  rw [show radU3 d m r₀ = fun r : ℝ => (1 / r) *
      ((r ^ 2 - r₀ ^ 2) ^ (-(1 / 2 : ℝ) - radExpMinus d m) *
        (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^
          (-(1 / 2 : ℝ) + radExpMinus d m + (d : ℝ) * (1 + 2 * m) / 4)) from
    funext fun r => by simp [radU3_def, mul_assoc]]
  exact hinv.mul (contDiffOn_radPowProd _ _ hd hr₀)

/-- Smoothness (`C^k` for all `k : WithTop ℕ∞`) of `u₄` on `Set.Ioi r₀`. -/
theorem contDiffOn_radU4 {d : ℕ} (m : ℤ) {r₀ : ℝ} {k : WithTop ℕ∞}
    (hd : 2 < d) (hr₀ : 0 < r₀) : ContDiffOn ℝ k (radU4 d m r₀) (Set.Ioi r₀) := by
  rw [show radU4 d m r₀ = radU3 d (-m) r₀ from funext (radU4_eq_radU3_neg d m r₀)]
  exact contDiffOn_radU3 (-m) hd hr₀

/-! ### Radial First-Order ODEs -/

private lemma poly_factor_identity (d : ℕ) (r₀ r : ℝ) :
    r ^ 4 - 2 * (-((d : ℝ) - 2) / 2 * r₀ ^ 2) * r ^ 2 - ((d : ℝ) - 1) * r₀ ^ 4 =
      (r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) := by ring

private lemma hasDerivAt_radPowProd {d : ℕ} {r₀ r : ℝ} (p q : ℝ)
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    HasDerivAt
      (fun x : ℝ => (x ^ 2 - r₀ ^ 2) ^ p * (x ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q)
      (((2 * r * p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) +
          2 * r * q * (r ^ 2 - r₀ ^ 2)) /
          ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2))) *
        ((r ^ 2 - r₀ ^ 2) ^ p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q)) r := by
  have ha := rad_sub_pos hr₀ hr; have hb := rad_add_pos hd hr₀ r
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hda : HasDerivAt (fun x : ℝ => x ^ 2 - r₀ ^ 2) (2 * r) r := hsq.sub_const (r₀ ^ 2)
  have hdb : HasDerivAt (fun x : ℝ => x ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) (2 * r) r :=
    hsq.add_const (((d : ℝ) - 1) * r₀ ^ 2)
  convert (hda.rpow_const (Or.inl ha.ne')).mul (hdb.rpow_const (Or.inl hb.ne')) using 1
  rw [Real.rpow_sub ha, Real.rpow_sub hb, Real.rpow_one, Real.rpow_one]
  have ha0 := ha.ne'; have hb0 := hb.ne'
  field_simp

/-- First-order radial ODE for `u₁` in terms of `r₀`. -/
theorem hasDerivAt_radU1 {d : ℕ} (m : ℤ) {r₀ r : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    HasDerivAt (radU1 d m r₀)
      (((-((d : ℝ) - 2) / 2 * r₀ ^ 2 * r - d * (m + 1 / 2) * r ^ 3) /
        ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2))) *
        radU1 d m r₀ r) r := by
  have hd0 := (natCast_pos_of_two_lt hd).ne'
  have ha0 := (rad_sub_pos hr₀ hr).ne'; have hb0 := (rad_add_pos hd hr₀ r).ne'
  have h := hasDerivAt_radPowProd (radExpMinus d m)
    (-radExpMinus d m - (d : ℝ) * (1 + 2 * m) / 4) hd hr₀ hr
  rw [show radU1 d m r₀ = fun x : ℝ => (x ^ 2 - r₀ ^ 2) ^ radExpMinus d m *
      (x ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ (-radExpMinus d m - (d : ℝ) * (1 + 2 * m) / 4) from
    funext (radU1_def d m r₀)]
  convert h using 1; rw [radExpMinus_def]; congr 1; field_simp; ring

/-- First-order radial ODE for `u₂` in terms of `r₀`. -/
theorem hasDerivAt_radU2 {d : ℕ} (m : ℤ) {r₀ r : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    HasDerivAt (radU2 d m r₀)
      (((-((d : ℝ) - 2) / 2 * r₀ ^ 2 * r + d * (m - 1 / 2) * r ^ 3) /
        ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2))) *
        radU2 d m r₀ r) r := by
  rw [show radU2 d m r₀ = radU1 d (-m) r₀ from funext (radU2_eq_radU1_neg d m r₀)]
  convert hasDerivAt_radU1 (-m) hd hr₀ hr using 2; push_cast; ring

/-- First-order radial ODE for `u₃` in terms of `r₀`. -/
theorem hasDerivAt_radU3 {d : ℕ} (m : ℤ) {r₀ r : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    HasDerivAt (radU3 d m r₀)
      (((3 * (-((d : ℝ) - 2) / 2 * r₀ ^ 2) * r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 4 +
          (d * (m + 1 / 2) - 3) * r ^ 4) /
        (r * ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2)))) *
        radU3 d m r₀ r) r := by
  have hd0 := (natCast_pos_of_two_lt hd).ne'; have hr0 := (hr₀.trans hr).ne'
  have ha0 := (rad_sub_pos hr₀ hr).ne'; have hb0 := (rad_add_pos hd hr₀ r).ne'
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / r ^ 2)) r := by
    simpa [one_div] using hasDerivAt_inv hr0
  have hprod := hasDerivAt_radPowProd (-(1 / 2 : ℝ) - radExpMinus d m)
    (-(1 / 2 : ℝ) + radExpMinus d m + (d : ℝ) * (1 + 2 * m) / 4) hd hr₀ hr
  rw [show radU3 d m r₀ = fun x : ℝ => (1 / x) *
      ((x ^ 2 - r₀ ^ 2) ^ (-(1 / 2 : ℝ) - radExpMinus d m) *
        (x ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^
          (-(1 / 2 : ℝ) + radExpMinus d m + (d : ℝ) * (1 + 2 * m) / 4)) from
    funext fun x => by simp [radU3_def, mul_assoc]]
  convert hinv.mul hprod using 1
  set p := -(1 / 2 : ℝ) - radExpMinus d m
  set q := -(1 / 2 : ℝ) + radExpMinus d m + (d : ℝ) * (1 + 2 * m) / 4
  set P := (r ^ 2 - r₀ ^ 2) ^ p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q
  rw [show -(1 / r ^ 2) * P +
      (1 / r) * (((2 * r * p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) +
        2 * r * q * (r ^ 2 - r₀ ^ 2)) /
        ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2))) * P) =
      (-(1 / r) + (2 * r * p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) +
        2 * r * q * (r ^ 2 - r₀ ^ 2)) /
        ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2))) * (1 / r * P) by ring]
  congr 1
  have hab : (r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ≠ 0 :=
    mul_ne_zero ha0 hb0
  have hden : r * ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2)) ≠ 0 :=
    mul_ne_zero hr0 hab
  refine (div_eq_iff hden).mpr (Eq.symm ?_)
  rw [add_mul, neg_mul, one_div, inv_mul_cancel_left₀ hr0]
  rw [show (2 * r * p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) + 2 * r * q * (r ^ 2 - r₀ ^ 2)) /
      ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2)) *
      (r * ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2))) =
      r * ((2 * r * p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) + 2 * r * q * (r ^ 2 - r₀ ^ 2)) /
        ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2)) *
        ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2))) by ring,
    div_mul_cancel₀ _ hab]
  dsimp only [p, q, radExpMinus_def]
  field_simp [hd0]
  ring

/-- First-order radial ODE for `u₄` in terms of `r₀`. -/
theorem hasDerivAt_radU4 {d : ℕ} (m : ℤ) {r₀ r : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r) :
    HasDerivAt (radU4 d m r₀)
      (((3 * (-((d : ℝ) - 2) / 2 * r₀ ^ 2) * r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 4 -
          (d * (m - 1 / 2) + 3) * r ^ 4) /
        (r * ((r ^ 2 - r₀ ^ 2) * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2)))) *
        radU4 d m r₀ r) r := by
  rw [show radU4 d m r₀ = radU3 d (-m) r₀ from funext (radU4_eq_radU3_neg d m r₀)]
  convert hasDerivAt_radU3 (-m) hd hr₀ hr using 2; push_cast; ring

/-- First-order radial ODE for `u₁` written with `(A, B)`. -/
theorem hasDerivAt_radU1_AB {d : ℕ} (m : ℤ) {r₀ r A B : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hA : A = -((d : ℝ) - 2) / 2 * r₀ ^ 2) (hB : B = ((d : ℝ) - 1) * r₀ ^ 4) :
    HasDerivAt (radU1 d m r₀)
      ((1 / (r ^ 4 - 2 * A * r ^ 2 - B)) * (A * r - d * (m + 1 / 2) * r ^ 3) *
        radU1 d m r₀ r) r := by
  subst hA hB; convert hasDerivAt_radU1 m hd hr₀ hr using 2
  rw [poly_factor_identity, one_div_mul_eq_div]

/-- First-order radial ODE for `u₂` written with `(A, B)`. -/
theorem hasDerivAt_radU2_AB {d : ℕ} (m : ℤ) {r₀ r A B : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hA : A = -((d : ℝ) - 2) / 2 * r₀ ^ 2) (hB : B = ((d : ℝ) - 1) * r₀ ^ 4) :
    HasDerivAt (radU2 d m r₀)
      ((1 / (r ^ 4 - 2 * A * r ^ 2 - B)) * (A * r + d * (m - 1 / 2) * r ^ 3) *
        radU2 d m r₀ r) r := by
  subst hA hB; convert hasDerivAt_radU2 m hd hr₀ hr using 2
  rw [poly_factor_identity, one_div_mul_eq_div]

/-- First-order radial ODE for `u₃` written with `(A, B)`. -/
theorem hasDerivAt_radU3_AB {d : ℕ} (m : ℤ) {r₀ r A B : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hA : A = -((d : ℝ) - 2) / 2 * r₀ ^ 2) (hB : B = ((d : ℝ) - 1) * r₀ ^ 4) :
    HasDerivAt (radU3 d m r₀)
      ((1 / (r * (r ^ 4 - 2 * A * r ^ 2 - B))) *
        (3 * A * r ^ 2 + B + (d * (m + 1 / 2) - 3) * r ^ 4) * radU3 d m r₀ r) r := by
  subst hA hB; convert hasDerivAt_radU3 m hd hr₀ hr using 2
  rw [poly_factor_identity, one_div_mul_eq_div]

/-- First-order radial ODE for `u₄` written with `(A, B)`. -/
theorem hasDerivAt_radU4_AB {d : ℕ} (m : ℤ) {r₀ r A B : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hA : A = -((d : ℝ) - 2) / 2 * r₀ ^ 2) (hB : B = ((d : ℝ) - 1) * r₀ ^ 4) :
    HasDerivAt (radU4 d m r₀)
      ((1 / (r * (r ^ 4 - 2 * A * r ^ 2 - B))) *
        (3 * A * r ^ 2 + B - (d * (m - 1 / 2) + 3) * r ^ 4) * radU4 d m r₀ r) r := by
  subst hA hB; convert hasDerivAt_radU4 m hd hr₀ hr using 2
  rw [poly_factor_identity, one_div_mul_eq_div]

private lemma metric_f_sq_and_logDeriv {d : ℕ} {r₀ r A B f f' : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hA : A = -((d : ℝ) - 2) / 2 * r₀ ^ 2) (hB : B = ((d : ℝ) - 1) * r₀ ^ 4)
    (hf0 : f ≠ 0) (hfsq : f ^ 2 = 1 - 2 * A / r ^ 2 - B / r ^ 4)
    (hff' : 2 * f * f' = 4 * A / r ^ 3 + 4 * B / r ^ 5) :
    (r ^ 4 - 2 * A * r ^ 2 - B ≠ 0) ∧
      f ^ 2 = (r ^ 4 - 2 * A * r ^ 2 - B) / r ^ 4 ∧
      f' / (2 * f) = (A * r ^ 2 + B) / (r * (r ^ 4 - 2 * A * r ^ 2 - B)) := by
  have hr0 : r ≠ 0 := (hr₀.trans hr).ne'
  have hp0 : r ^ 4 - 2 * A * r ^ 2 - B ≠ 0 := by
    subst hA hB; rw [poly_factor_identity]
    exact mul_ne_zero (rad_sub_pos hr₀ hr).ne' (rad_add_pos hd hr₀ r).ne'
  have hf2 : f ^ 2 = (r ^ 4 - 2 * A * r ^ 2 - B) / r ^ 4 := by rw [hfsq]; field_simp
  refine ⟨hp0, hf2, ?_⟩
  have h1 : f' / (2 * f) = (2 * f * f') / (4 * f ^ 2) := by
    rw [show (4 : ℝ) * f ^ 2 = (2 * f) * (2 * f) by ring,
      show 2 * f * f' = (2 * f) * f' by ring, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hf0)]
  rw [h1, hff', hf2]; field_simp

/-- First-order reduced `r`-equation for `u₁` matching the first component of `\vec{L}`. -/
theorem radU1_reduced_ode {d : ℕ} (m : ℤ) {r₀ r A B f f' : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hA : A = -((d : ℝ) - 2) / 2 * r₀ ^ 2) (hB : B = ((d : ℝ) - 1) * r₀ ^ 4)
    (hf0 : f ≠ 0) (hfsq : f ^ 2 = 1 - 2 * A / r ^ 2 - B / r ^ 4)
    (hff' : 2 * f * f' = 4 * A / r ^ 3 + 4 * B / r ^ 5) :
    deriv (radU1 d m r₀) r +
      ((d : ℝ) * (2 * m + 1) / (2 * r * f ^ 2) + 1 / r + f' / (2 * f) - 1 / (r * f ^ 2)) *
        radU1 d m r₀ r = 0 := by
  obtain ⟨hp0, hf2, hflog⟩ := metric_f_sq_and_logDeriv hd hr₀ hr hA hB hf0 hfsq hff'
  have hr0 : r ≠ 0 := (hr₀.trans hr).ne'
  set P := r ^ 4 - 2 * A * r ^ 2 - B
  have hp0' : P ≠ 0 := hp0
  rw [(hasDerivAt_radU1_AB m hd hr₀ hr hA hB).deriv, hflog, hf2]
  change (1 / P * (A * r - d * (m + 1 / 2) * r ^ 3)) * radU1 d m r₀ r +
    ((d : ℝ) * (2 * m + 1) / (2 * r * (P / r ^ 4)) + 1 / r +
      (A * r ^ 2 + B) / (r * P) - 1 / (r * (P / r ^ 4))) * radU1 d m r₀ r = 0
  rw [← add_mul, show 1 / P * (A * r - d * (m + 1 / 2) * r ^ 3) +
    ((d : ℝ) * (2 * m + 1) / (2 * r * (P / r ^ 4)) + 1 / r +
      (A * r ^ 2 + B) / (r * P) - 1 / (r * (P / r ^ 4))) = 0 by
    field_simp [P]; ring, zero_mul]

/-- First-order reduced `r`-equation for `u₂` matching the second component of `\vec{R}`. -/
theorem radU2_reduced_ode {d : ℕ} (m : ℤ) {r₀ r A B f f' : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hA : A = -((d : ℝ) - 2) / 2 * r₀ ^ 2) (hB : B = ((d : ℝ) - 1) * r₀ ^ 4)
    (hf0 : f ≠ 0) (hfsq : f ^ 2 = 1 - 2 * A / r ^ 2 - B / r ^ 4)
    (hff' : 2 * f * f' = 4 * A / r ^ 3 + 4 * B / r ^ 5) :
    deriv (radU2 d m r₀) r +
      (-((d : ℝ) * (2 * m - 1) / (2 * r * f ^ 2)) + 1 / r + f' / (2 * f) - 1 / (r * f ^ 2)) *
        radU2 d m r₀ r = 0 := by
  rw [show radU2 d m r₀ = radU1 d (-m) r₀ from funext (radU2_eq_radU1_neg d m r₀)]
  convert radU1_reduced_ode (-m) hd hr₀ hr hA hB hf0 hfsq hff' using 3; push_cast; ring

/-- First-order reduced `r`-equation for `u₃` matching the third component of `\vec{L}`. -/
theorem radU3_reduced_ode {d : ℕ} (m : ℤ) {r₀ r A B f f' : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hA : A = -((d : ℝ) - 2) / 2 * r₀ ^ 2) (hB : B = ((d : ℝ) - 1) * r₀ ^ 4)
    (hf0 : f ≠ 0) (hfsq : f ^ 2 = 1 - 2 * A / r ^ 2 - B / r ^ 4)
    (hff' : 2 * f * f' = 4 * A / r ^ 3 + 4 * B / r ^ 5) :
    deriv (radU3 d m r₀) r +
      (-((d : ℝ) * (2 * m + 1) / (2 * r * f ^ 2)) + 2 / r + f' / (2 * f) + 1 / (r * f ^ 2)) *
        radU3 d m r₀ r = 0 := by
  obtain ⟨hp0, hf2, hflog⟩ := metric_f_sq_and_logDeriv hd hr₀ hr hA hB hf0 hfsq hff'
  have hr0 : r ≠ 0 := (hr₀.trans hr).ne'
  set P := r ^ 4 - 2 * A * r ^ 2 - B
  have hp0' : P ≠ 0 := hp0
  rw [(hasDerivAt_radU3_AB m hd hr₀ hr hA hB).deriv, hflog, hf2]
  change (1 / (r * P) * (3 * A * r ^ 2 + B + (d * (m + 1 / 2) - 3) * r ^ 4)) * radU3 d m r₀ r +
    (-((d : ℝ) * (2 * m + 1) / (2 * r * (P / r ^ 4))) + 2 / r +
      (A * r ^ 2 + B) / (r * P) + 1 / (r * (P / r ^ 4))) * radU3 d m r₀ r = 0
  rw [← add_mul, show 1 / (r * P) * (3 * A * r ^ 2 + B + (d * (m + 1 / 2) - 3) * r ^ 4) +
    (-((d : ℝ) * (2 * m + 1) / (2 * r * (P / r ^ 4))) + 2 / r +
      (A * r ^ 2 + B) / (r * P) + 1 / (r * (P / r ^ 4))) = 0 by
    field_simp [P]; ring, zero_mul]

/-- First-order reduced `r`-equation for `u₄` matching the fourth component of `\vec{R}`. -/
theorem radU4_reduced_ode {d : ℕ} (m : ℤ) {r₀ r A B f f' : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hr : r₀ < r)
    (hA : A = -((d : ℝ) - 2) / 2 * r₀ ^ 2) (hB : B = ((d : ℝ) - 1) * r₀ ^ 4)
    (hf0 : f ≠ 0) (hfsq : f ^ 2 = 1 - 2 * A / r ^ 2 - B / r ^ 4)
    (hff' : 2 * f * f' = 4 * A / r ^ 3 + 4 * B / r ^ 5) :
    deriv (radU4 d m r₀) r +
      ((d : ℝ) * (2 * m - 1) / (2 * r * f ^ 2) + 2 / r + f' / (2 * f) + 1 / (r * f ^ 2)) *
        radU4 d m r₀ r = 0 := by
  rw [show radU4 d m r₀ = radU3 d (-m) r₀ from funext (radU4_eq_radU3_neg d m r₀)]
  convert radU3_reduced_ode (-m) hd hr₀ hr hA hB hf0 hfsq hff' using 3; push_cast; ring

/-! ### Explicit Angular Solutions and ODEs -/

/-- Explicit angular factor `v₁(θ)` in terms of `sin (θ / 2)` and `cos (θ / 2)`. -/
noncomputable def angV1 (d : ℕ) (m n : ℤ) (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ ((n : ℝ) + 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) *
    Real.cos (θ / 2) ^ (-(n : ℝ) - 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2))

/-- Explicit angular factor `v₂(θ)` in terms of `sin (θ / 2)` and `cos (θ / 2)`. -/
noncomputable def angV2 (d : ℕ) (m n : ℤ) (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ (-(n : ℝ) - 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) *
    Real.cos (θ / 2) ^ ((n : ℝ) + 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2))

/-- Explicit angular factor `v₃(θ) = v₁(θ)`. -/
noncomputable def angV3 (d : ℕ) (m n : ℤ) (θ : ℝ) : ℝ := angV1 d m n θ

/-- Explicit angular factor `v₄(θ) = v₂(θ)`. -/
noncomputable def angV4 (d : ℕ) (m n : ℤ) (θ : ℝ) : ℝ := angV2 d m n θ

theorem angV1_def (d : ℕ) (m n : ℤ) (θ : ℝ) :
    angV1 d m n θ =
      Real.sin (θ / 2) ^ ((n : ℝ) + 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) *
        Real.cos (θ / 2) ^ (-(n : ℝ) - 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) := rfl

theorem angV2_def (d : ℕ) (m n : ℤ) (θ : ℝ) :
    angV2 d m n θ =
      Real.sin (θ / 2) ^ (-(n : ℝ) - 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) *
        Real.cos (θ / 2) ^ ((n : ℝ) + 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) := rfl

theorem angV3_def (d : ℕ) (m n : ℤ) (θ : ℝ) : angV3 d m n θ = angV1 d m n θ := rfl

theorem angV4_def (d : ℕ) (m n : ℤ) (θ : ℝ) : angV4 d m n θ = angV2 d m n θ := rfl

/-- Rewrite `v₁(θ)` in terms of `a_{mn}^-` and `b_{mn}^-`. -/
theorem angV1_eq_exp (d : ℕ) (m n : ℤ) (θ : ℝ) :
    angV1 d m n θ = Real.sin (θ / 2) ^ angExpAMinus d m n *
      Real.cos (θ / 2) ^ (-angExpBMinus d m n - (d : ℝ) / 2) := by
  simp only [angV1_def, angExpAMinus_def, angExpBMinus_def]
  rw [show (n : ℝ) + 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) =
      n + (1 / 2 : ℝ) + (d : ℝ) / 2 * (-(m : ℝ) - 1 / 2) by ring,
    show -(n : ℝ) - 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) =
      -(n + (1 / 2 : ℝ) + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) - (d : ℝ) / 2 by ring]

/-- Rewrite `v₂(θ)` in terms of `a_{mn}^-` and `b_{mn}^-`. -/
theorem angV2_eq_exp (d : ℕ) (m n : ℤ) (θ : ℝ) :
    angV2 d m n θ = Real.sin (θ / 2) ^ (-angExpAMinus d m n - (d : ℝ) / 2) *
      Real.cos (θ / 2) ^ angExpBMinus d m n := by
  simp only [angV2_def, angExpAMinus_def, angExpBMinus_def]
  rw [show -(n : ℝ) - 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) =
      -(n + (1 / 2 : ℝ) + (d : ℝ) / 2 * (-(m : ℝ) - 1 / 2)) - (d : ℝ) / 2 by ring,
    show (n : ℝ) + 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) =
      n + (1 / 2 : ℝ) + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) by ring]

/-- Rewrite `v₃(θ)` in terms of `a_{mn}^-` and `b_{mn}^-`. -/
theorem angV3_eq_exp (d : ℕ) (m n : ℤ) (θ : ℝ) :
    angV3 d m n θ = Real.sin (θ / 2) ^ angExpAMinus d m n *
      Real.cos (θ / 2) ^ (-angExpBMinus d m n - (d : ℝ) / 2) := angV1_eq_exp d m n θ

/-- Rewrite `v₄(θ)` in terms of `a_{mn}^-` and `b_{mn}^-`. -/
theorem angV4_eq_exp (d : ℕ) (m n : ℤ) (θ : ℝ) :
    angV4 d m n θ = Real.sin (θ / 2) ^ (-angExpAMinus d m n - (d : ℝ) / 2) *
      Real.cos (θ / 2) ^ angExpBMinus d m n := angV2_eq_exp d m n θ

private lemma sin_half_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

private lemma angPowProd_pos (p q : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin (θ / 2) ^ p * Real.cos (θ / 2) ^ q :=
  mul_pos (Real.rpow_pos_of_pos (sin_half_pos hθ) p) (Real.rpow_pos_of_pos (cos_half_pos hθ) q)

private lemma contDiffOn_angPowProd (p q : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun θ : ℝ => Real.sin (θ / 2) ^ p * Real.cos (θ / 2) ^ q)
      (Set.Ioo 0 Real.pi) := by
  have hhalf : ContDiff ℝ k (fun θ : ℝ => θ / 2) := contDiff_id.div_const 2
  have hs : ContDiffOn ℝ k (fun θ : ℝ => Real.sin (θ / 2)) (Set.Ioo 0 Real.pi) :=
    (Real.contDiff_sin.comp hhalf).contDiffOn
  have hc : ContDiffOn ℝ k (fun θ : ℝ => Real.cos (θ / 2)) (Set.Ioo 0 Real.pi) :=
    (Real.contDiff_cos.comp hhalf).contDiffOn
  exact (hs.rpow_const_of_ne fun θ hθ => (sin_half_pos hθ).ne').mul
    (hc.rpow_const_of_ne fun θ hθ => (cos_half_pos hθ).ne')

/-- Positivity of `v₁(θ)` for `θ ∈ (0, π)`. -/
theorem angV1_pos (d : ℕ) (m n : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < angV1 d m n θ := angPowProd_pos _ _ hθ

/-- Positivity of `v₂(θ)` for `θ ∈ (0, π)`. -/
theorem angV2_pos (d : ℕ) (m n : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < angV2 d m n θ := angPowProd_pos _ _ hθ

/-- Positivity of `v₃(θ)` for `θ ∈ (0, π)`. -/
theorem angV3_pos (d : ℕ) (m n : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < angV3 d m n θ := angV1_pos d m n hθ

/-- Positivity of `v₄(θ)` for `θ ∈ (0, π)`. -/
theorem angV4_pos (d : ℕ) (m n : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < angV4 d m n θ := angV2_pos d m n hθ

/-- Smoothness (`C^k` for all `k : WithTop ℕ∞`) of `v₁` on `Set.Ioo 0 Real.pi`. -/
theorem contDiffOn_angV1 (d : ℕ) (m n : ℤ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (angV1 d m n) (Set.Ioo 0 Real.pi) := contDiffOn_angPowProd _ _

/-- Smoothness (`C^k` for all `k : WithTop ℕ∞`) of `v₂` on `Set.Ioo 0 Real.pi`. -/
theorem contDiffOn_angV2 (d : ℕ) (m n : ℤ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (angV2 d m n) (Set.Ioo 0 Real.pi) := contDiffOn_angPowProd _ _

/-- Smoothness (`C^k` for all `k : WithTop ℕ∞`) of `v₃` on `Set.Ioo 0 Real.pi`. -/
theorem contDiffOn_angV3 (d : ℕ) (m n : ℤ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (angV3 d m n) (Set.Ioo 0 Real.pi) := contDiffOn_angV1 d m n

/-- Smoothness (`C^k` for all `k : WithTop ℕ∞`) of `v₄` on `Set.Ioo 0 Real.pi`. -/
theorem contDiffOn_angV4 (d : ℕ) (m n : ℤ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (angV4 d m n) (Set.Ioo 0 Real.pi) := contDiffOn_angV2 d m n

private lemma hasDerivAt_angPowProd (p q : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun t : ℝ => Real.sin (t / 2) ^ p * Real.cos (t / 2) ^ q)
      (((p - q) / 2 * (1 / Real.sin θ) + (p + q) / 2 * (Real.cos θ / Real.sin θ)) *
        (Real.sin (θ / 2) ^ p * Real.cos (θ / 2) ^ q)) θ := by
  have hspos := sin_half_pos hθ; have hcpos := cos_half_pos hθ
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  convert (hhalf.sin.rpow_const (Or.inl hspos.ne')).mul
    (hhalf.cos.rpow_const (Or.inl hcpos.ne')) using 1
  have h2s : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hpy := Real.sin_sq_add_cos_sq (θ / 2)
  have h2c : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have hcos := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos; linarith
  rw [Real.rpow_sub hspos, Real.rpow_sub hcpos, Real.rpow_one, Real.rpow_one]
  have hs0 := hspos.ne'; have hc0 := hcpos.ne'; have hsin0 := hsin_pos.ne'
  have h1 : (p - q) / 2 * (1 / Real.sin θ) + (p + q) / 2 * (Real.cos θ / Real.sin θ) =
      (p * Real.cos (θ / 2) ^ 2 - q * Real.sin (θ / 2) ^ 2) /
        (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := by
    have hnum : (p - q) / 2 * 1 + (p + q) / 2 * Real.cos θ =
        p * Real.cos (θ / 2) ^ 2 - q * Real.sin (θ / 2) ^ 2 := by
      calc (p - q) / 2 * 1 + (p + q) / 2 * Real.cos θ
          = (p - q) / 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) +
              (p + q) / 2 * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) := by rw [hpy, h2c]
        _ = p * Real.cos (θ / 2) ^ 2 - q * Real.sin (θ / 2) ^ 2 := by ring
    calc (p - q) / 2 * (1 / Real.sin θ) + (p + q) / 2 * (Real.cos θ / Real.sin θ)
        = ((p - q) / 2 * 1 + (p + q) / 2 * Real.cos θ) / Real.sin θ := by ring
      _ = (p * Real.cos (θ / 2) ^ 2 - q * Real.sin (θ / 2) ^ 2) /
            (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := by rw [hnum, h2s]
  rw [h1]; field_simp; ring

/-- First-order angular ODE for `v₁`. -/
theorem hasDerivAt_angV1 (d : ℕ) (m n : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (angV1 d m n)
      ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
        (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) * (Real.cos θ / Real.sin θ)) * angV1 d m n θ) θ := by
  have h := hasDerivAt_angPowProd
    ((n : ℝ) + 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2))
    (-(n : ℝ) - 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) hθ
  rw [show angV1 d m n = fun t : ℝ =>
      Real.sin (t / 2) ^ ((n : ℝ) + 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) *
        Real.cos (t / 2) ^ (-(n : ℝ) - 1 / 2 - (d : ℝ) / 2 * ((m : ℝ) + 1 / 2)) from
    funext (angV1_def d m n)]
  convert h using 1; congr 1; ring

/-- First-order angular ODE for `v₂`. -/
theorem hasDerivAt_angV2 (d : ℕ) (m n : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (angV2 d m n)
      ((-((n : ℝ) + 1 / 2) * (1 / Real.sin θ) +
        (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) * (Real.cos θ / Real.sin θ)) * angV2 d m n θ) θ := by
  have h := hasDerivAt_angPowProd
    (-(n : ℝ) - 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2))
    ((n : ℝ) + 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) hθ
  rw [show angV2 d m n = fun t : ℝ =>
      Real.sin (t / 2) ^ (-(n : ℝ) - 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) *
        Real.cos (t / 2) ^ ((n : ℝ) + 1 / 2 + (d : ℝ) / 2 * ((m : ℝ) - 1 / 2)) from
    funext (angV2_def d m n)]
  convert h using 1; congr 1; ring

/-- First-order angular ODE for `v₃`. -/
theorem hasDerivAt_angV3 (d : ℕ) (m n : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (angV3 d m n)
      ((((n : ℝ) + 1 / 2) * (1 / Real.sin θ) -
        (d : ℝ) / 2 * ((m : ℝ) + 1 / 2) * (Real.cos θ / Real.sin θ)) * angV3 d m n θ) θ :=
  hasDerivAt_angV1 d m n hθ

/-- First-order angular ODE for `v₄`. -/
theorem hasDerivAt_angV4 (d : ℕ) (m n : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (angV4 d m n)
      ((-((n : ℝ) + 1 / 2) * (1 / Real.sin θ) +
        (d : ℝ) / 2 * ((m : ℝ) - 1 / 2) * (Real.cos θ / Real.sin θ)) * angV4 d m n θ) θ :=
  hasDerivAt_angV2 d m n hθ

/-! ### Radial and Angular Asymptotics -/

private lemma tendsto_sq_sub_sq_nhdsGT {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun r : ℝ => r ^ 2 - r₀ ^ 2) (𝓝[>] r₀) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun r : ℝ => r ^ 2 - r₀ ^ 2) := (continuous_pow 2).sub continuous_const
    simpa using (hc.continuousAt (x := r₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi r₀))
  · filter_upwards [self_mem_nhdsWithin] with r hr; exact rad_sub_pos hr₀ hr

private lemma tendsto_rad_add_rpow {d : ℕ} {r₀ : ℝ} (q : ℝ) (hd : 2 < d) (hr₀ : 0 < r₀) :
    Tendsto (fun r : ℝ => (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q)
      (𝓝[>] r₀) (𝓝 ((r₀ ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q)) := by
  have hc : Continuous (fun r : ℝ => r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) :=
    (continuous_pow 2).add continuous_const
  have hbase := (hc.continuousAt (x := r₀)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi r₀))
  exact hbase.rpow_const (Or.inl (rad_add_pos hd hr₀ r₀).ne')

private lemma tendsto_radPowProd_atTop {d : ℕ} {r₀ p q : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hp : p < 0) :
    Tendsto (fun r : ℝ => (r ^ 2 - r₀ ^ 2) ^ p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q)
      (𝓝[>] r₀) atTop :=
  ((tendsto_rpow_neg_nhdsGT_zero hp).comp (tendsto_sq_sub_sq_nhdsGT hr₀)).atTop_mul_pos
    (Real.rpow_pos_of_pos (rad_add_pos hd hr₀ r₀) q) (tendsto_rad_add_rpow q hd hr₀)

private lemma tendsto_radPowProd_nhds_zero {d : ℕ} {r₀ p q : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hp : 0 < p) :
    Tendsto (fun r : ℝ => (r ^ 2 - r₀ ^ 2) ^ p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q)
      (𝓝[>] r₀) (𝓝 0) := by
  have hbase : Tendsto (fun r : ℝ => r ^ 2 - r₀ ^ 2) (𝓝[>] r₀) (𝓝 0) :=
    (tendsto_sq_sub_sq_nhdsGT hr₀).mono_right nhdsWithin_le_nhds
  simpa using (hbase.rpow_const_nhds_zero hp).mul (tendsto_rad_add_rpow q hd hr₀)

private lemma tendsto_one_div_nhdsGT {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun r : ℝ => 1 / r) (𝓝[>] r₀) (𝓝 (1 / r₀)) :=
  (continuousAt_const.div continuousAt_id hr₀.ne').tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_inv_radPowProd_atTop {d : ℕ} {r₀ p q : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hp : p < 0) :
    Tendsto (fun r : ℝ =>
        (1 / r) * (r ^ 2 - r₀ ^ 2) ^ p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q)
      (𝓝[>] r₀) atTop := by
  simpa [mul_assoc] using (tendsto_one_div_nhdsGT hr₀).pos_mul_atTop (one_div_pos.mpr hr₀)
    (tendsto_radPowProd_atTop (q := q) hd hr₀ hp)

private lemma tendsto_inv_radPowProd_nhds_zero {d : ℕ} {r₀ p q : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hp : 0 < p) :
    Tendsto (fun r : ℝ =>
        (1 / r) * (r ^ 2 - r₀ ^ 2) ^ p * (r ^ 2 + ((d : ℝ) - 1) * r₀ ^ 2) ^ q)
      (𝓝[>] r₀) (𝓝 0) := by
  simpa [mul_assoc] using
    (tendsto_one_div_nhdsGT hr₀).mul (tendsto_radPowProd_nhds_zero (q := q) hd hr₀ hp)

/-- For `d > 2`, `r₀ > 0`, and `m = 0`, `u₁(r) → +∞` as `r → r₀⁺`. -/
theorem tendsto_radU1_zero {d : ℕ} {r₀ : ℝ} (hd : 2 < d) (hr₀ : 0 < r₀) :
    Tendsto (radU1 d 0 r₀) (𝓝[>] r₀) atTop :=
  tendsto_radPowProd_atTop hd hr₀ (radExpMinus_zero_neg hd)

/-- For `d > 2`, `r₀ > 0`, and `m = 0`, `u₂(r) → +∞` as `r → r₀⁺`. -/
theorem tendsto_radU2_zero {d : ℕ} {r₀ : ℝ} (hd : 2 < d) (hr₀ : 0 < r₀) :
    Tendsto (radU2 d 0 r₀) (𝓝[>] r₀) atTop :=
  tendsto_radPowProd_atTop hd hr₀ (radExpPlus_zero_neg hd)

/-- For `d > 2`, `r₀ > 0`, and `m = 0`, `u₃(r) → +∞` as `r → r₀⁺`. -/
theorem tendsto_radU3_zero {d : ℕ} {r₀ : ℝ} (hd : 2 < d) (hr₀ : 0 < r₀) :
    Tendsto (radU3 d 0 r₀) (𝓝[>] r₀) atTop :=
  tendsto_inv_radPowProd_atTop hd hr₀ (neg_half_sub_radExpMinus_zero_neg hd)

/-- For `d > 2`, `r₀ > 0`, and `m = 0`, `u₄(r) → +∞` as `r → r₀⁺`. -/
theorem tendsto_radU4_zero {d : ℕ} {r₀ : ℝ} (hd : 2 < d) (hr₀ : 0 < r₀) :
    Tendsto (radU4 d 0 r₀) (𝓝[>] r₀) atTop :=
  tendsto_inv_radPowProd_atTop hd hr₀ (neg_half_sub_radExpPlus_zero_neg hd)

/-- For `d > 2`, `r₀ > 0`, and `m ≤ -1`, `u₁(r) → 0` as `r → r₀⁺`. -/
theorem tendsto_radU1_of_le_neg_one {d : ℕ} {m : ℤ} {r₀ : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hm : m ≤ -1) : Tendsto (radU1 d m r₀) (𝓝[>] r₀) (𝓝 0) :=
  tendsto_radPowProd_nhds_zero hd hr₀ (radExpMinus_pos_of_le_neg_one hd hm)

/-- For `d > 2`, `r₀ > 0`, and `m ≤ -1`, `u₂(r) → +∞` as `r → r₀⁺`. -/
theorem tendsto_radU2_of_le_neg_one {d : ℕ} {m : ℤ} {r₀ : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hm : m ≤ -1) : Tendsto (radU2 d m r₀) (𝓝[>] r₀) atTop :=
  tendsto_radPowProd_atTop hd hr₀ (radExpPlus_neg_of_le_neg_one hd hm)

/-- For `d > 2`, `r₀ > 0`, and `m ≤ -1`, `u₃(r) → +∞` as `r → r₀⁺`. -/
theorem tendsto_radU3_of_le_neg_one {d : ℕ} {m : ℤ} {r₀ : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hm : m ≤ -1) : Tendsto (radU3 d m r₀) (𝓝[>] r₀) atTop :=
  tendsto_inv_radPowProd_atTop hd hr₀ (neg_half_sub_radExpMinus_neg_of_le_neg_one hd hm)

/-- For `d > 2`, `r₀ > 0`, and `m ≤ -1`, `u₄(r) → 0` as `r → r₀⁺`. -/
theorem tendsto_radU4_of_le_neg_one {d : ℕ} {m : ℤ} {r₀ : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hm : m ≤ -1) : Tendsto (radU4 d m r₀) (𝓝[>] r₀) (𝓝 0) :=
  tendsto_inv_radPowProd_nhds_zero hd hr₀ (neg_half_sub_radExpPlus_pos_of_le_neg_one hd hm)

/-- For `d > 2`, `r₀ > 0`, and `1 ≤ m`, `u₁(r) → +∞` as `r → r₀⁺`. -/
theorem tendsto_radU1_of_one_le {d : ℕ} {m : ℤ} {r₀ : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hm : 1 ≤ m) : Tendsto (radU1 d m r₀) (𝓝[>] r₀) atTop :=
  tendsto_radPowProd_atTop hd hr₀ (radExpMinus_neg_of_one_le hd hm)

/-- For `d > 2`, `r₀ > 0`, and `1 ≤ m`, `u₂(r) → 0` as `r → r₀⁺`. -/
theorem tendsto_radU2_of_one_le {d : ℕ} {m : ℤ} {r₀ : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hm : 1 ≤ m) : Tendsto (radU2 d m r₀) (𝓝[>] r₀) (𝓝 0) :=
  tendsto_radPowProd_nhds_zero hd hr₀ (radExpPlus_pos_of_one_le hd hm)

/-- For `d > 2`, `r₀ > 0`, and `1 ≤ m`, `u₃(r) → 0` as `r → r₀⁺`. -/
theorem tendsto_radU3_of_one_le {d : ℕ} {m : ℤ} {r₀ : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hm : 1 ≤ m) : Tendsto (radU3 d m r₀) (𝓝[>] r₀) (𝓝 0) :=
  tendsto_inv_radPowProd_nhds_zero hd hr₀ (neg_half_sub_radExpMinus_pos_of_one_le hd hm)

/-- For `d > 2`, `r₀ > 0`, and `1 ≤ m`, `u₄(r) → +∞` as `r → r₀⁺`. -/
theorem tendsto_radU4_of_one_le {d : ℕ} {m : ℤ} {r₀ : ℝ}
    (hd : 2 < d) (hr₀ : 0 < r₀) (hm : 1 ≤ m) : Tendsto (radU4 d m r₀) (𝓝[>] r₀) atTop :=
  tendsto_inv_radPowProd_atTop hd hr₀ (neg_half_sub_radExpPlus_neg_of_one_le hd hm)

/-! ### Angular Asymptotics at `0⁺` and `π⁻` -/

private lemma tendsto_sin_half_nhdsGT_zero :
    Tendsto (fun θ : ℝ => Real.sin (θ / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun θ : ℝ => Real.sin (θ / 2)) :=
      Real.continuous_sin.comp (continuous_id.div_const 2)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ; exact sin_half_pos hθ

private lemma tendsto_cos_half_nhdsGT_zero_rpow (q : ℝ) :
    Tendsto (fun θ : ℝ => Real.cos (θ / 2) ^ q) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun θ : ℝ => Real.cos (θ / 2)) :=
    Real.continuous_cos.comp (continuous_id.div_const 2)
  have hbase : Tendsto (fun θ : ℝ => Real.cos (θ / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using hbase.rpow_const (Or.inl one_ne_zero)

private lemma tendsto_cos_half_nhdsLT_pi :
    Tendsto (fun θ : ℝ => Real.cos (θ / 2)) (𝓝[<] Real.pi) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun θ : ℝ => Real.cos (θ / 2)) :=
      Real.continuous_cos.comp (continuous_id.div_const 2)
    simpa [Real.cos_pi_div_two] using
      (hc.continuousAt (x := Real.pi)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
  · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ; exact cos_half_pos hθ

private lemma tendsto_sin_half_nhdsLT_pi_rpow (p : ℝ) :
    Tendsto (fun θ : ℝ => Real.sin (θ / 2) ^ p) (𝓝[<] Real.pi) (𝓝 1) := by
  have hc : Continuous (fun θ : ℝ => Real.sin (θ / 2)) :=
    Real.continuous_sin.comp (continuous_id.div_const 2)
  have hbase : Tendsto (fun θ : ℝ => Real.sin (θ / 2)) (𝓝[<] Real.pi) (𝓝 1) := by
    simpa [Real.sin_pi_div_two] using
      (hc.continuousAt (x := Real.pi)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
  simpa using hbase.rpow_const (Or.inl one_ne_zero)

private lemma tendsto_angPowProd_nhdsGT_zero_atTop {p q : ℝ} (hp : p < 0) :
    Tendsto (fun θ : ℝ => Real.sin (θ / 2) ^ p * Real.cos (θ / 2) ^ q) (𝓝[>] 0) atTop :=
  ((tendsto_rpow_neg_nhdsGT_zero hp).comp tendsto_sin_half_nhdsGT_zero).atTop_mul_pos
    zero_lt_one (tendsto_cos_half_nhdsGT_zero_rpow q)

private lemma tendsto_angPowProd_nhdsGT_zero_finite {p q : ℝ} (hp : 0 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (fun θ : ℝ => Real.sin (θ / 2) ^ p * Real.cos (θ / 2) ^ q) (𝓝[>] 0) (𝓝 c) := by
  refine ⟨(0 : ℝ) ^ p, Real.zero_rpow_nonneg p, ?_⟩
  have hs := (tendsto_sin_half_nhdsGT_zero.mono_right nhdsWithin_le_nhds).rpow_const (Or.inr hp)
  simpa using hs.mul (tendsto_cos_half_nhdsGT_zero_rpow q)

private lemma tendsto_angPowProd_nhdsLT_pi_atTop {p q : ℝ} (hq : q < 0) :
    Tendsto (fun θ : ℝ => Real.sin (θ / 2) ^ p * Real.cos (θ / 2) ^ q) (𝓝[<] Real.pi) atTop :=
  (tendsto_sin_half_nhdsLT_pi_rpow p).pos_mul_atTop zero_lt_one
    ((tendsto_rpow_neg_nhdsGT_zero hq).comp tendsto_cos_half_nhdsLT_pi)

private lemma tendsto_angPowProd_nhdsLT_pi_finite {p q : ℝ} (hq : 0 ≤ q) :
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (fun θ : ℝ => Real.sin (θ / 2) ^ p * Real.cos (θ / 2) ^ q) (𝓝[<] Real.pi) (𝓝 c) := by
  refine ⟨(0 : ℝ) ^ q, Real.zero_rpow_nonneg q, ?_⟩
  have hc := (tendsto_cos_half_nhdsLT_pi.mono_right nhdsWithin_le_nhds).rpow_const (Or.inr hq)
  simpa using (tendsto_sin_half_nhdsLT_pi_rpow p).mul hc

/-- When `a_{mn}^- < 0`, `v₁(θ) → +∞` as `θ → 0⁺`. -/
theorem tendsto_angV1_nhdsGT_zero_atTop (d : ℕ) (m n : ℤ) (h : angExpAMinus d m n < 0) :
    Tendsto (angV1 d m n) (𝓝[>] 0) atTop := by
  rw [funext (angV1_eq_exp d m n)]; exact tendsto_angPowProd_nhdsGT_zero_atTop h

/-- When `0 ≤ a_{mn}^-`, `v₁(θ)` has a finite nonnegative limit as `θ → 0⁺`. -/
theorem tendsto_angV1_nhdsGT_zero_finite (d : ℕ) (m n : ℤ) (h : 0 ≤ angExpAMinus d m n) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (angV1 d m n) (𝓝[>] 0) (𝓝 c) := by
  rw [funext (angV1_eq_exp d m n)]; exact tendsto_angPowProd_nhdsGT_zero_finite h

/-- When `a_{mn}^- < 0`, `v₃(θ) → +∞` as `θ → 0⁺`. -/
theorem tendsto_angV3_nhdsGT_zero_atTop (d : ℕ) (m n : ℤ) (h : angExpAMinus d m n < 0) :
    Tendsto (angV3 d m n) (𝓝[>] 0) atTop := tendsto_angV1_nhdsGT_zero_atTop d m n h

/-- When `0 ≤ a_{mn}^-`, `v₃(θ)` has a finite nonnegative limit as `θ → 0⁺`. -/
theorem tendsto_angV3_nhdsGT_zero_finite (d : ℕ) (m n : ℤ) (h : 0 ≤ angExpAMinus d m n) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (angV3 d m n) (𝓝[>] 0) (𝓝 c) :=
  tendsto_angV1_nhdsGT_zero_finite d m n h

/-- When `-d / 2 < a_{mn}^-`, `v₂(θ) → +∞` as `θ → 0⁺`. -/
theorem tendsto_angV2_nhdsGT_zero_atTop (d : ℕ) (m n : ℤ) (h : -(d : ℝ) / 2 < angExpAMinus d m n) :
    Tendsto (angV2 d m n) (𝓝[>] 0) atTop := by
  rw [funext (angV2_eq_exp d m n)]
  exact tendsto_angPowProd_nhdsGT_zero_atTop (by linarith : -angExpAMinus d m n - (d : ℝ) / 2 < 0)

/-- When `a_{mn}^- ≤ -d / 2`, `v₂(θ)` has a finite nonnegative limit as `θ → 0⁺`. -/
theorem tendsto_angV2_nhdsGT_zero_finite (d : ℕ) (m n : ℤ) (h : angExpAMinus d m n ≤ -(d : ℝ) / 2) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (angV2 d m n) (𝓝[>] 0) (𝓝 c) := by
  rw [funext (angV2_eq_exp d m n)]
  exact tendsto_angPowProd_nhdsGT_zero_finite (by linarith : 0 ≤ -angExpAMinus d m n - (d : ℝ) / 2)

/-- When `-d / 2 < a_{mn}^-`, `v₄(θ) → +∞` as `θ → 0⁺`. -/
theorem tendsto_angV4_nhdsGT_zero_atTop (d : ℕ) (m n : ℤ) (h : -(d : ℝ) / 2 < angExpAMinus d m n) :
    Tendsto (angV4 d m n) (𝓝[>] 0) atTop := tendsto_angV2_nhdsGT_zero_atTop d m n h

/-- When `a_{mn}^- ≤ -d / 2`, `v₄(θ)` has a finite nonnegative limit as `θ → 0⁺`. -/
theorem tendsto_angV4_nhdsGT_zero_finite (d : ℕ) (m n : ℤ) (h : angExpAMinus d m n ≤ -(d : ℝ) / 2) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (angV4 d m n) (𝓝[>] 0) (𝓝 c) :=
  tendsto_angV2_nhdsGT_zero_finite d m n h

/-- When `-d / 2 < b_{mn}^-`, `v₁(θ) → +∞` as `θ → π⁻`. -/
theorem tendsto_angV1_nhdsLT_pi_atTop (d : ℕ) (m n : ℤ) (h : -(d : ℝ) / 2 < angExpBMinus d m n) :
    Tendsto (angV1 d m n) (𝓝[<] Real.pi) atTop := by
  rw [funext (angV1_eq_exp d m n)]
  exact tendsto_angPowProd_nhdsLT_pi_atTop (by linarith : -angExpBMinus d m n - (d : ℝ) / 2 < 0)

/-- When `b_{mn}^- ≤ -d / 2`, `v₁(θ)` has a finite nonnegative limit as `θ → π⁻`. -/
theorem tendsto_angV1_nhdsLT_pi_finite (d : ℕ) (m n : ℤ) (h : angExpBMinus d m n ≤ -(d : ℝ) / 2) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (angV1 d m n) (𝓝[<] Real.pi) (𝓝 c) := by
  rw [funext (angV1_eq_exp d m n)]
  exact tendsto_angPowProd_nhdsLT_pi_finite (by linarith : 0 ≤ -angExpBMinus d m n - (d : ℝ) / 2)

/-- When `-d / 2 < b_{mn}^-`, `v₃(θ) → +∞` as `θ → π⁻`. -/
theorem tendsto_angV3_nhdsLT_pi_atTop (d : ℕ) (m n : ℤ) (h : -(d : ℝ) / 2 < angExpBMinus d m n) :
    Tendsto (angV3 d m n) (𝓝[<] Real.pi) atTop := tendsto_angV1_nhdsLT_pi_atTop d m n h

/-- When `b_{mn}^- ≤ -d / 2`, `v₃(θ)` has a finite nonnegative limit as `θ → π⁻`. -/
theorem tendsto_angV3_nhdsLT_pi_finite (d : ℕ) (m n : ℤ) (h : angExpBMinus d m n ≤ -(d : ℝ) / 2) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (angV3 d m n) (𝓝[<] Real.pi) (𝓝 c) :=
  tendsto_angV1_nhdsLT_pi_finite d m n h

/-- When `b_{mn}^- < 0`, `v₂(θ) → +∞` as `θ → π⁻`. -/
theorem tendsto_angV2_nhdsLT_pi_atTop (d : ℕ) (m n : ℤ) (h : angExpBMinus d m n < 0) :
    Tendsto (angV2 d m n) (𝓝[<] Real.pi) atTop := by
  rw [funext (angV2_eq_exp d m n)]; exact tendsto_angPowProd_nhdsLT_pi_atTop h

/-- When `0 ≤ b_{mn}^-`, `v₂(θ)` has a finite nonnegative limit as `θ → π⁻`. -/
theorem tendsto_angV2_nhdsLT_pi_finite (d : ℕ) (m n : ℤ) (h : 0 ≤ angExpBMinus d m n) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (angV2 d m n) (𝓝[<] Real.pi) (𝓝 c) := by
  rw [funext (angV2_eq_exp d m n)]; exact tendsto_angPowProd_nhdsLT_pi_finite h

/-- When `b_{mn}^- < 0`, `v₄(θ) → +∞` as `θ → π⁻`. -/
theorem tendsto_angV4_nhdsLT_pi_atTop (d : ℕ) (m n : ℤ) (h : angExpBMinus d m n < 0) :
    Tendsto (angV4 d m n) (𝓝[<] Real.pi) atTop := tendsto_angV2_nhdsLT_pi_atTop d m n h

/-- When `0 ≤ b_{mn}^-`, `v₄(θ)` has a finite nonnegative limit as `θ → π⁻`. -/
theorem tendsto_angV4_nhdsLT_pi_finite (d : ℕ) (m n : ℤ) (h : 0 ≤ angExpBMinus d m n) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (angV4 d m n) (𝓝[<] Real.pi) (𝓝 c) :=
  tendsto_angV2_nhdsLT_pi_finite d m n h

/-! ### Polar-to-Cartesian Coordinates -/

/-- Polar-to-Cartesian coordinate map sending `(r, θ, φ, ψ)` to `(x₀, x₁, x₂, x₃)`. -/
noncomputable def polarToCartesian (x : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => x 0 * Real.sin (x 1 / 2) * Real.sin ((x 3 - x 2) / 2)
  | 1 => x 0 * Real.cos (x 1 / 2) * Real.cos ((x 3 + x 2) / 2)
  | 2 => x 0 * Real.cos (x 1 / 2) * Real.sin ((x 3 + x 2) / 2)
  | 3 => x 0 * Real.sin (x 1 / 2) * Real.cos ((x 3 - x 2) / 2)

theorem polarToCartesian_def (x : Fin 4 → ℝ) :
    polarToCartesian x = fun i : Fin 4 =>
      match i with
      | 0 => x 0 * Real.sin (x 1 / 2) * Real.sin ((x 3 - x 2) / 2)
      | 1 => x 0 * Real.cos (x 1 / 2) * Real.cos ((x 3 + x 2) / 2)
      | 2 => x 0 * Real.cos (x 1 / 2) * Real.sin ((x 3 + x 2) / 2)
      | 3 => x 0 * Real.sin (x 1 / 2) * Real.cos ((x 3 - x 2) / 2) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem polarToCartesian_apply_0 (x : Fin 4 → ℝ) :
    polarToCartesian x 0 = x 0 * Real.sin (x 1 / 2) * Real.sin ((x 3 - x 2) / 2) := rfl

@[simp, grind =]
theorem polarToCartesian_apply_1 (x : Fin 4 → ℝ) :
    polarToCartesian x 1 = x 0 * Real.cos (x 1 / 2) * Real.cos ((x 3 + x 2) / 2) := rfl

@[simp, grind =]
theorem polarToCartesian_apply_2 (x : Fin 4 → ℝ) :
    polarToCartesian x 2 = x 0 * Real.cos (x 1 / 2) * Real.sin ((x 3 + x 2) / 2) := rfl

@[simp, grind =]
theorem polarToCartesian_apply_3 (x : Fin 4 → ℝ) :
    polarToCartesian x 3 = x 0 * Real.sin (x 1 / 2) * Real.cos ((x 3 - x 2) / 2) := rfl

/-- Euclidean radius identity `∑ i, (polarToCartesian x i)² = r²`. -/
theorem sum_sq_polarToCartesian (x : Fin 4 → ℝ) :
    ∑ i : Fin 4, polarToCartesian x i ^ 2 = x 0 ^ 2 := by
  rw [Fin.sum_univ_four]
  simp only [polarToCartesian_apply_0, polarToCartesian_apply_1,
    polarToCartesian_apply_2, polarToCartesian_apply_3]
  have h1 := Real.sin_sq_add_cos_sq ((x 3 - x 2) / 2)
  have h2 := Real.sin_sq_add_cos_sq ((x 3 + x 2) / 2)
  have h3 := Real.sin_sq_add_cos_sq (x 1 / 2)
  linear_combination (x 0 ^ 2 * Real.sin (x 1 / 2) ^ 2) * h1 +
    (x 0 ^ 2 * Real.cos (x 1 / 2) ^ 2) * h2 + x 0 ^ 2 * h3

/-- Singular locus equivalence `sin (θ / 2) = 0 ↔ x₃ = 0 ∧ x₀ = 0` for `x 0 ≠ 0`. -/
theorem angu_sing_sin {x : Fin 4 → ℝ} (hx : x 0 ≠ 0) :
    Real.sin (x 1 / 2) = 0 ↔ polarToCartesian x 3 = 0 ∧ polarToCartesian x 0 = 0 := by
  simp only [polarToCartesian_apply_3, polarToCartesian_apply_0]
  refine ⟨fun h => by simp [h], fun ⟨h3, h0⟩ => ?_⟩
  have hsq : x 0 ^ 2 * Real.sin (x 1 / 2) ^ 2 = 0 := by
    have hsc := Real.sin_sq_add_cos_sq ((x 3 - x 2) / 2)
    have hsum : (x 0 * Real.sin (x 1 / 2) * Real.sin ((x 3 - x 2) / 2)) ^ 2 +
        (x 0 * Real.sin (x 1 / 2) * Real.cos ((x 3 - x 2) / 2)) ^ 2 = 0 := by rw [h0, h3]; ring
    linear_combination -(x 0 ^ 2 * Real.sin (x 1 / 2) ^ 2) * hsc + hsum
  exact (mul_eq_zero.mp hsq).elim (fun h => absurd (eq_zero_of_pow_eq_zero h) hx)
    eq_zero_of_pow_eq_zero

/-- Singular locus equivalence `cos (θ / 2) = 0 ↔ x₁ = 0 ∧ x₂ = 0` for `x 0 ≠ 0`. -/
theorem angu_sing_cos {x : Fin 4 → ℝ} (hx : x 0 ≠ 0) :
    Real.cos (x 1 / 2) = 0 ↔ polarToCartesian x 1 = 0 ∧ polarToCartesian x 2 = 0 := by
  simp only [polarToCartesian_apply_1, polarToCartesian_apply_2]
  refine ⟨fun h => by simp [h], fun ⟨h1, h2⟩ => ?_⟩
  have hsq : x 0 ^ 2 * Real.cos (x 1 / 2) ^ 2 = 0 := by
    have hsc := Real.sin_sq_add_cos_sq ((x 3 + x 2) / 2)
    have hsum : (x 0 * Real.cos (x 1 / 2) * Real.cos ((x 3 + x 2) / 2)) ^ 2 +
        (x 0 * Real.cos (x 1 / 2) * Real.sin ((x 3 + x 2) / 2)) ^ 2 = 0 := by rw [h1, h2]; ring
    linear_combination -(x 0 ^ 2 * Real.cos (x 1 / 2) ^ 2) * hsc + hsum
  exact (mul_eq_zero.mp hsq).elim (fun h => absurd (eq_zero_of_pow_eq_zero h) hx)
    eq_zero_of_pow_eq_zero

end Papers.arxiv_2305_18344
