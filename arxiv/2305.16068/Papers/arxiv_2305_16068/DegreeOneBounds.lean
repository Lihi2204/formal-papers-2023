/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, Raymond Cheng, Christopher
   Felder, "Optimal Polynomial Approximants in $H^p$", arXiv:2305.16068,
   https://arxiv.org/abs/2305.16068. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16068.DegreeOne

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Pythagorean Root Bounds and Leading-Coefficient Bound for Linear OPAs

This module formalizes Section 4.3 (`OPAs_ACT_I_FINAL.tex:538-594`, `\label{deg_1}`) of Raymond
Centner, Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants in $H^p$*
(`arXiv:2305.16068`), under standard Lean axioms:

1. **Pythagorean root bounds (`OPAs_ACT_I_FINAL.tex:538-545`)**:
   `norm_linear_opa_root_bounds`, `norm_linear_opa_root_bounds_of_lt_two`, and
   `norm_linear_opa_root_bounds_of_gt_two`.
2. **Leading-coefficient bound (`\label{aboundfora}`, `OPAs_ACT_I_FINAL.tex:583-589`)**:
   `opa_zero_polyMulHardy_X_sub_C` and `norm_leading_opa_one_rpow_sub_one_le`.
-/

public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

section DegreeOneBounds

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma polyMulHardy_C_eq_smul (f : DiskHardySpace p) (c : ℂ) :
    polyMulHardy p f (C c) = c • f := by
  ext z hz; simp [hz]

/-- Unified Pythagorean root bounds for $q_{1,p}[f](z) = a(z - w)$
(`OPAs_ACT_I_FINAL.tex:538-545`). -/
theorem norm_linear_opa_root_bounds (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0)
    {a w : ℂ} (hQ : opa p 1 f = C a * (X - C w)) :
    let Q := opa p 1 f; let r := lowerPythagExp p; let s := upperPythagExp p
    let K₁ := lowerPythagConst p; let K₂ := upperPythagConst p
    ((‖polyMulHardy p f (C a * X) - DiskHardySpace.monomial p 0‖ ^ s -
        ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0‖ ^ s) /
      (K₂ * ‖polyMulHardy p f (C a)‖ ^ s)) ^ (1 / s) ≤ ‖w‖ ∧
    ‖w‖ ≤ ((‖polyMulHardy p f (C a * X) - DiskHardySpace.monomial p 0‖ ^ r -
        ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0‖ ^ r) /
      (K₁ * ‖polyMulHardy p f (C a)‖ ^ r)) ^ (1 / r) := by
  intro Q r s K₁ K₂
  have ha : a ≠ 0 := leading_ne_zero_of_opa_one_eq hp hf0 hQ
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hortho : IsBirkhoffOrthogonal ℂ
      (polyMulHardy p f Q - DiskHardySpace.monomial p 0) ((a * w) • f) := by
    have h1 := opa_sub_one_isBirkhoffOrthogonal hp 1 f (R := 1) (by simp)
    rw [polyMulHardy_one_right] at h1; exact isBirkhoffOrthogonal_smul_right (a * w) h1
  have hsum : (polyMulHardy p f Q - DiskHardySpace.monomial p 0) + (a * w) • f =
      polyMulHardy p f (C a * X) - DiskHardySpace.monomial p 0 := by
    ext z hz; simp only [Q, hQ, DiskHardySpace.add_apply, DiskHardySpace.sub_apply,
      DiskHardySpace.smul_apply, polyMulHardy_apply_of_mem _ _ hz,
      monomial_apply_of_mem 0 hz, pow_zero, eval_mul, eval_sub, eval_C, eval_X]; ring
  have hawf : ‖(a * w) • f‖ = ‖w‖ * ‖polyMulHardy p f (C a)‖ := by
    rw [polyMulHardy_C_eq_smul, norm_smul, norm_smul, norm_mul, mul_comm ‖a‖ ‖w‖, mul_assoc]
  have haf_pos : 0 < ‖polyMulHardy p f (C a)‖ := by
    rw [polyMulHardy_C_eq_smul, norm_smul]
    exact mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hf)
  have hlow := norm_add_rpow_ge_lowerPythag hp hortho
  have hupp := norm_add_rpow_le_upperPythag hp hortho
  rw [hsum, hawf] at hlow hupp; dsimp only [r, s, K₁, K₂] at hlow hupp ⊢
  set rr := lowerPythagExp p; set ss := upperPythagExp p
  set k1 := lowerPythagConst p; set k2 := upperPythagConst p
  set A₀ := ‖polyMulHardy p f (C a * X) - DiskHardySpace.monomial p 0‖
  set B₀ := ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0‖
  set C₀ := ‖polyMulHardy p f (C a)‖
  have hr_pos : 0 < rr := lowerPythagExp_pos p; have hs_pos : 0 < ss := upperPythagExp_pos hp
  constructor
  · rw [Real.mul_rpow (norm_nonneg w) (norm_nonneg _)] at hupp
    have hden_pos : 0 < k2 * C₀ ^ ss :=
      mul_pos (upperPythagConst_pos hp) (Real.rpow_pos_of_pos haf_pos _)
    have hw_s : (A₀ ^ ss - B₀ ^ ss) / (k2 * C₀ ^ ss) ≤ ‖w‖ ^ ss := by
      rw [div_le_iff₀ hden_pos]; linarith
    have hbase_nn : 0 ≤ (A₀ ^ ss - B₀ ^ ss) / (k2 * C₀ ^ ss) := by
      refine div_nonneg (sub_nonneg.mpr ?_) hden_pos.le
      have hmin := norm_one_sub_opa_le hp 1 f ((Polynomial.natDegree_C_mul_le a X).trans (by simp))
      dsimp only [A₀, B₀]; rw [norm_sub_rev (polyMulHardy p f Q), norm_sub_rev (polyMulHardy p f _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hmin hs_pos.le
    calc ((A₀ ^ ss - B₀ ^ ss) / (k2 * C₀ ^ ss)) ^ (1 / ss)
        ≤ (‖w‖ ^ ss) ^ (1 / ss) := Real.rpow_le_rpow hbase_nn hw_s (one_div_nonneg.mpr hs_pos.le)
      _ = ‖w‖ := by
          rw [← Real.rpow_mul (norm_nonneg w), mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  · rw [Real.mul_rpow (norm_nonneg w) (norm_nonneg _)] at hlow
    have hden_pos : 0 < k1 * C₀ ^ rr :=
      mul_pos (lowerPythagConst_pos hp) (Real.rpow_pos_of_pos haf_pos _)
    have hw_r : ‖w‖ ^ rr ≤ (A₀ ^ rr - B₀ ^ rr) / (k1 * C₀ ^ rr) := by
      rw [le_div_iff₀ hden_pos]; linarith
    calc ‖w‖ = (‖w‖ ^ rr) ^ (1 / rr) := by
          rw [← Real.rpow_mul (norm_nonneg w), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ ≤ ((A₀ ^ rr - B₀ ^ rr) / (k1 * C₀ ^ rr)) ^ (1 / rr) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg w) _) hw_r (one_div_nonneg.mpr hr_pos.le)

/-- **Proposition (`OPAs_ACT_I_FINAL.tex:538-545`, $1 < p < 2$)**: Pythagorean upper and lower
bounds for `‖w‖` when $q_{1,p}[f](z) = a(z - w)$. -/
theorem norm_linear_opa_root_bounds_of_lt_two (hp1 : 1 < p) (hp2 : p < 2)
    {f : DiskHardySpace p} (hf0 : f 0 ≠ 0) {a w : ℂ} (hQ : opa p 1 f = C a * (X - C w)) :
    let Q := opa p 1 f; let K₁ := lowerPythagConst p; let K₂ := upperPythagConst p
    ((‖polyMulHardy p f (C a * X) - DiskHardySpace.monomial p 0‖ ^ p -
        ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0‖ ^ p) /
      (K₂ * ‖polyMulHardy p f (C a)‖ ^ p)) ^ (1 / p) ≤ ‖w‖ ∧
    ‖w‖ ≤ ((‖polyMulHardy p f (C a * X) - DiskHardySpace.monomial p 0‖ ^ (2 : ℝ) -
        ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0‖ ^ (2 : ℝ)) /
      (K₁ * ‖polyMulHardy p f (C a)‖ ^ (2 : ℝ))) ^ (1 / (2 : ℝ)) := by
  simpa [lowerPythagExp_of_le_two hp2.le, upperPythagExp_of_le_two hp2.le] using
    norm_linear_opa_root_bounds hp1 hf0 hQ

/-- **Proposition (`OPAs_ACT_I_FINAL.tex:538-545`, $2 < p < \infty$)**: Pythagorean lower and
upper bounds for `‖w‖` when $q_{1,p}[f](z) = a(z - w)$. -/
theorem norm_linear_opa_root_bounds_of_gt_two (hp2 : 2 < p)
    {f : DiskHardySpace p} (hf0 : f 0 ≠ 0) {a w : ℂ} (hQ : opa p 1 f = C a * (X - C w)) :
    let Q := opa p 1 f; let K₁ := lowerPythagConst p; let K₂ := upperPythagConst p
    ((‖polyMulHardy p f (C a * X) - DiskHardySpace.monomial p 0‖ ^ (2 : ℝ) -
        ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0‖ ^ (2 : ℝ)) /
      (K₂ * ‖polyMulHardy p f (C a)‖ ^ (2 : ℝ))) ^ (1 / (2 : ℝ)) ≤ ‖w‖ ∧
    ‖w‖ ≤ ((‖polyMulHardy p f (C a * X) - DiskHardySpace.monomial p 0‖ ^ p -
        ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0‖ ^ p) /
      (K₁ * ‖polyMulHardy p f (C a)‖ ^ p)) ^ (1 / p) := by
  simpa [lowerPythagExp_of_gt_two hp2, upperPythagExp_of_gt_two hp2] using
    norm_linear_opa_root_bounds (one_lt_two.trans hp2) hf0 hQ

/-- Identification $q_{0,p}[(z - w) f] = a$ when $q_{1,p}[f](z) = a(z - w)$. -/
theorem opa_zero_polyMulHardy_X_sub_C (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0)
    {a w : ℂ} (hQ : opa p 1 f = C a * (X - C w)) :
    opa p 0 (polyMulHardy p f (X - C w)) = C a := by
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hg_ne : polyMulHardy p f (X - C w) ≠ 0 := fun h ↦
    (polyMulHardy_eq_zero_iff.mp h).elim (Polynomial.X_sub_C_ne_zero w) hf
  symm; rw [eq_opa_iff hp 0 hg_ne]
  refine ⟨by simp, fun R hR ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hR)
  have hdeg : (C c * (X - C w)).natDegree ≤ 1 := by
    by_cases hc : c = 0
    · simp [hc]
    · rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_sub_C]
  have hmin := norm_one_sub_opa_le hp 1 f hdeg
  rw [← polyMulHardy_mul_right, ← polyMulHardy_mul_right, ← hQ]
  exact hmin

private lemma one_sub_rpow_le_mul_one_sub {t r : ℝ} (ht : 0 ≤ t) (hr : 1 ≤ r) :
    1 - t ^ r ≤ r * (1 - t) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · obtain ⟨c, ⟨htc, hc1⟩, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ r)
      (fun x : ℝ ↦ r * x ^ (r - 1)) hlt
      (Real.continuous_rpow_const (zero_le_one.trans hr)).continuousOn
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ht hx.1).ne'))
    rw [Real.one_rpow, eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
    have hcr : c ^ (r - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow (ht.trans htc.le) hc1.le (sub_nonneg.mpr hr)
    have hmul : r * c ^ (r - 1) ≤ r := by nlinarith
    have hmul2 : r * c ^ (r - 1) * (1 - t) ≤ r * (1 - t) :=
      mul_le_mul_of_nonneg_right hmul (sub_pos.mpr hlt).le
    linarith
  · simp
  · obtain ⟨c, ⟨h1c, hct⟩, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ r)
      (fun x : ℝ ↦ r * x ^ (r - 1)) hgt
      (Real.continuous_rpow_const (zero_le_one.trans hr)).continuousOn
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hx.1).ne'))
    rw [Real.one_rpow, eq_div_iff (sub_pos.mpr hgt).ne'] at hmv
    have hcr : 1 ≤ c ^ (r - 1) := by simpa using Real.one_le_rpow h1c.le (sub_nonneg.mpr hr)
    have hmul : r ≤ r * c ^ (r - 1) := by nlinarith
    have hmul2 : r * (t - 1) ≤ r * c ^ (r - 1) * (t - 1) :=
      mul_le_mul_of_nonneg_right hmul (sub_pos.mpr hgt).le
    linarith

/-- **Proposition (`\label{aboundfora}`, `OPAs_ACT_I_FINAL.tex:583-589`)**: if $1 < p < \infty$,
$f(0) \neq 0$, and $q_{1,p}[f](z) = a(z - w)$, then
`|a|^(r - 1) ≤ (r * |w * f(0)|) / (K₁ * ‖(z - w) f + w f(0)‖_p^r + K₁ * ‖(z - w) f‖_p^r)`. -/
theorem norm_leading_opa_one_rpow_sub_one_le (hp : 1 < p) {f : DiskHardySpace p}
    (hf0 : f 0 ≠ 0) {a w : ℂ} (hQ : opa p 1 f = C a * (X - C w)) :
    let g := polyMulHardy p f (X - C w); let r := lowerPythagExp p; let K₁ := lowerPythagConst p
    ‖a‖ ^ (r - 1) ≤ (r * ‖w * f 0‖) /
        (K₁ * ‖g + (w * f 0) • DiskHardySpace.monomial p 0‖ ^ r + K₁ * ‖g‖ ^ r) := by
  intro g r K₁
  have ha : a ≠ 0 := leading_ne_zero_of_opa_one_eq hp hf0 hQ
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hg_opa : opa p 0 g = C a := opa_zero_polyMulHardy_X_sub_C hp hf0 hQ
  have hg0 : g 0 = -w * f 0 := by
    dsimp [g]; rw [polyMulHardy_apply_of_mem f (X - C w) (mem_ball_self zero_lt_one),
      eval_sub, eval_X, eval_C, zero_sub]
  have hw0 : w ≠ 0 := fun hw ↦ by
    have h0 := (opa_eq_zero_iff_eval_zero hp 0 g).mpr (by simp [hg0, hw])
    rw [hg_opa, C_eq_zero] at h0; exact ha h0
  have hg_ne : g ≠ 0 := fun h ↦ mul_ne_zero (neg_ne_zero.mpr hw0) hf0
    (by rw [← hg0, h, DiskHardySpace.zero_apply])
  have hortho1 : IsBirkhoffOrthogonal ℂ
      ((a * g 0) • DiskHardySpace.monomial p 0 - DiskHardySpace.monomial p 0)
      (a • (g - g 0 • DiskHardySpace.monomial p 0)) := by
    have h0_eval : (g - g 0 • DiskHardySpace.monomial p 0) 0 = 0 := by
      rw [DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
        monomial_apply_of_mem 0 (mem_ball_self zero_lt_one), pow_zero, mul_one, sub_self]
    have h2 := isBirkhoffOrthogonal_smul_right a
      ((one_isBirkhoffOrthogonal_iff hp (g - g 0 • DiskHardySpace.monomial p 0)).mpr h0_eval)
    have h3 : IsBirkhoffOrthogonal ℂ ((a * g 0 - 1) • DiskHardySpace.monomial p 0)
        (a • (g - g 0 • DiskHardySpace.monomial p 0)) := by
      rcases eq_or_ne (a * g 0 - 1) 0 with hc | hc
      · rw [hc, zero_smul]; exact isBirkhoffOrthogonal_zero_left _
      · rw [isBirkhoffOrthogonal_def] at h2 ⊢; intro β
        calc ‖(a * g 0 - 1) • DiskHardySpace.monomial p 0‖
            = ‖a * g 0 - 1‖ * ‖DiskHardySpace.monomial p 0‖ := norm_smul _ _
          _ ≤ ‖a * g 0 - 1‖ * ‖DiskHardySpace.monomial p 0 + ((a * g 0 - 1)⁻¹ * β) •
                (a • (g - g 0 • DiskHardySpace.monomial p 0))‖ :=
              mul_le_mul_of_nonneg_left (h2 ((a * g 0 - 1)⁻¹ * β)) (norm_nonneg _)
          _ = ‖(a * g 0 - 1) • DiskHardySpace.monomial p 0 +
                β • (a • (g - g 0 • DiskHardySpace.monomial p 0))‖ := by
              rw [← norm_smul, smul_add, smul_smul, mul_inv_cancel_left₀ hc]
    rwa [sub_smul, one_smul] at h3
  have hortho2 : IsBirkhoffOrthogonal ℂ (a • g - DiskHardySpace.monomial p 0) (-a • g) := by
    have h := opa_sub_one_isBirkhoffOrthogonal hp 0 g (R := 1) (by simp)
    rw [hg_opa, polyMulHardy_C_eq_smul, polyMulHardy_one_right] at h
    simpa [neg_smul] using isBirkhoffOrthogonal_smul_right (-a) h
  have hlow1 := norm_add_rpow_ge_lowerPythag hp hortho1
  have hlow2 := norm_add_rpow_ge_lowerPythag hp hortho2
  rw [show ((a * g 0) • DiskHardySpace.monomial p 0 - DiskHardySpace.monomial p 0) +
      a • (g - g 0 • DiskHardySpace.monomial p 0) = a • g - DiskHardySpace.monomial p 0 by
      rw [smul_sub, smul_smul]; abel] at hlow1
  rw [show (a • g - DiskHardySpace.monomial p 0) + (-a • g) = -DiskHardySpace.monomial p 0 by
      rw [sub_eq_add_neg, neg_smul]; abel, norm_neg, norm_monomial, Real.one_rpow] at hlow2
  dsimp only [r, K₁] at hlow1 hlow2 ⊢
  set rr := lowerPythagExp p; set k1 := lowerPythagConst p
  have hr_gt1 : 1 < rr := lowerPythagExp_gt_one p; have hr_pos : 0 < rr := zero_lt_one.trans hr_gt1
  have hK₁_pos : 0 < k1 := lowerPythagConst_pos hp
  have hmvt : 1 - ‖(a * g 0) • DiskHardySpace.monomial p 0 - DiskHardySpace.monomial p 0‖ ^ rr ≤
      rr * ‖a * g 0‖ := by
    have htri := norm_sub_norm_le (DiskHardySpace.monomial p 0)
      ((a * g 0) • DiskHardySpace.monomial p 0)
    rw [norm_monomial, norm_smul, norm_monomial, mul_one, norm_sub_rev] at htri
    exact (one_sub_rpow_le_mul_one_sub (norm_nonneg _) hr_gt1.le).trans
      (mul_le_mul_of_nonneg_left (by linarith) hr_pos.le)
  have hcombined : k1 * ‖a • (g - g 0 • DiskHardySpace.monomial p 0)‖ ^ rr +
      k1 * ‖-a • g‖ ^ rr ≤ rr * ‖a * g 0‖ := by linarith
  rw [norm_smul, norm_smul (-a), norm_neg, norm_mul,
    Real.mul_rpow (norm_nonneg a) (norm_nonneg _), Real.mul_rpow (norm_nonneg a) (norm_nonneg g),
    show g - g 0 • DiskHardySpace.monomial p 0 = g + (w * f 0) • DiskHardySpace.monomial p 0 by
      rw [hg0, neg_mul, neg_smul, sub_neg_eq_add],
    show ‖g 0‖ = ‖w * f 0‖ by rw [hg0, neg_mul, norm_neg]] at hcombined
  have hden_pos : 0 < k1 * ‖g + (w * f 0) • DiskHardySpace.monomial p 0‖ ^ rr + k1 * ‖g‖ ^ rr :=
    add_pos_of_nonneg_of_pos (mul_nonneg hK₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_pos hK₁_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg_ne) _))
  rw [le_div_iff₀ hden_pos]
  refine le_of_mul_le_mul_left ?_ ha_pos
  calc ‖a‖ * (‖a‖ ^ (rr - 1) *
        (k1 * ‖g + (w * f 0) • DiskHardySpace.monomial p 0‖ ^ rr + k1 * ‖g‖ ^ rr))
      = (‖a‖ ^ (rr - 1) * ‖a‖) *
          (k1 * ‖g + (w * f 0) • DiskHardySpace.monomial p 0‖ ^ rr + k1 * ‖g‖ ^ rr) := by ring
    _ = ‖a‖ ^ rr * (k1 * ‖g + (w * f 0) • DiskHardySpace.monomial p 0‖ ^ rr + k1 * ‖g‖ ^ rr) := by
          rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]
    _ ≤ ‖a‖ * (rr * ‖w * f 0‖) := by linarith

end DegreeOneBounds

end Papers.arxiv_2305_16068
