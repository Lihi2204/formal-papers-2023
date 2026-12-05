/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "On the
   Absence and Non-Uniqueness of Classical Solutions of Mixed Problems for the Telegraph
   Equation with a Nonlinear Potential", arXiv:2303.17483, https://arxiv.org/abs/2303.17483.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17483.Nonuniqueness
public import Papers.arxiv_2303_17483.RiemannKernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Statement Discrepancy Counterexamples

This module establishes compiling counterexamples on genuine canonical carriers verifying both
Section 4 statement discrepancies recorded in `README.md#formalization-notes` for Korzyuk–Rudzko
(`arXiv:2303.17483v1`, 2023-03-21):

* `Papers.arxiv_2303_17483.assertion3_missing_lambda_counterexample`: for `a = 1`, `g(z) = -z`
  (`λ = 2`, so `z * g(z) = -z² = 2 * G(z)`), homogeneous Dirichlet boundary data (`B = I`, `μ ≡ 0`,
  `F ≡ 0`), `ψ ≡ 0`, and a compactly supported `C²([0, ∞))` initial datum `φ` with `E(0) < 0`,
  the mixed problem `(∂_t² - ∂_x²) u - u = 0` admits a genuine global `C²(Q̄)` classical solution
  `u` constructed explicitly via the Riemann function `₀F₁(; 1; (t² - s²)/4)` and the odd
  extension of `φ`, refuting Assertion 3 when the lower bound `λ > 2` is omitted.
* `Papers.arxiv_2303_17483.paperInitialEnergy_ne_telegraphEnergy_zero`: concrete `Condition1`
  datum (`a = 10`, `g(z) = -z^3`) demonstrating that the printed `E(0)` expression
  `paperInitialEnergy` (`(φ')² + a² ψ²`) disagrees with `telegraphInitialEnergy`
  (`ψ² + a² (φ')²`) and can even be strictly negative while `telegraphInitialEnergy > 0`.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21), Section 4:
  * Condition 1 and Assertion 3: `assertion3_missing_lambda_counterexample`.
  * Printed `E(0)` formula vs `E(t)` at `t = 0`: `paperInitialEnergy_ne_telegraphEnergy_zero`.
-/

public section

namespace Papers.arxiv_2303_17483

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

section Counterexamples

private noncomputable def stepKernel (x : ℝ) : ℝ :=
  gluedPower 140 3 0 x * gluedPower 1 3 (-1) (-x)

private lemma contDiff_two_stepKernel : ContDiff ℝ 2 stepKernel :=
  (contDiff_two_gluedPower (by norm_num : (2 : ℝ) < 3)).mul
    ((contDiff_two_gluedPower (by norm_num : (2 : ℝ) < 3)).comp contDiff_neg)

private lemma stepKernel_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : stepKernel x = 0 := by
  dsimp [stepKernel]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
  · simp [gluedPower_of_lt hlt]

private lemma stepKernel_zero_of_ge_one {x : ℝ} (hx : 1 ≤ x) : stepKernel x = 0 := by
  dsimp [stepKernel]
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp [Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
  · simp [gluedPower_of_lt (show -x < -1 by linarith)]

private lemma stepKernel_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    stepKernel x = 140 * x ^ 3 * (1 - x) ^ 3 := by
  dsimp [stepKernel]
  rw [gluedPower_of_le hx0, gluedPower_of_le (show (-1 : ℝ) ≤ -x by linarith)]
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, Real.rpow_natCast, Real.rpow_natCast]
  have hsub : -x - (-1 : ℝ) = 1 - x := by ring
  rw [hsub]
  ring

private lemma stepKernel_nonneg (x : ℝ) : 0 ≤ stepKernel x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [stepKernel_zero_of_le_zero hx0]
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [stepKernel_zero_of_ge_one hx1]
    · rw [stepKernel_on_Icc hx0.le hx1.le]
      have : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le
      positivity

private lemma stepKernel_le_three (x : ℝ) : stepKernel x ≤ 3 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [stepKernel_zero_of_le_zero hx0]; norm_num
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [stepKernel_zero_of_ge_one hx1]; norm_num
    · rw [stepKernel_on_Icc hx0.le hx1.le]
      have hprod : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hprod_nn : 0 ≤ x * (1 - x) := mul_nonneg hx0.le (sub_nonneg.mpr hx1.le)
      have hcube : (x * (1 - x)) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hprod_nn hprod 3
      have heq : 140 * x ^ 3 * (1 - x) ^ 3 = 140 * (x * (1 - x)) ^ 3 := by ring
      rw [heq]
      linarith

private lemma stepKernel_integral_one : (∫ x in (0 : ℝ)..1, stepKernel x) = 1 := by
  have hcon : ∫ x in (0 : ℝ)..1, stepKernel x = ∫ x in (0 : ℝ)..1, 140 * x ^ 3 * (1 - x) ^ 3 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact stepKernel_on_Icc hx.1 hx.2
  rw [hcon]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 35 * t ^ 4 - 84 * t ^ 5 + 70 * t ^ 6 - 20 * t ^ 7)
        (140 * x ^ 3 * (1 - x) ^ 3) x := by
    intro x _
    have h4 := (hasDerivAt_pow 4 x).const_mul (35 : ℝ)
    have h5 := (hasDerivAt_pow 5 x).const_mul (84 : ℝ)
    have h6 := (hasDerivAt_pow 6 x).const_mul (70 : ℝ)
    have h7 := (hasDerivAt_pow 7 x).const_mul (20 : ℝ)
    convert ((h4.sub h5).add h6).sub h7 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ 140 * x ^ 3 * (1 - x) ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ 140 * x ^ 3 * (1 - x) ^ 3).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Smooth (`C^3(ℝ)`) nondecreasing step from `0` (for `x ≤ 0`) to `1` (for `x ≥ 1`). -/
private noncomputable def smoothStep (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, stepKernel y

private lemma hasDerivAt_smoothStep (x : ℝ) : HasDerivAt smoothStep (stepKernel x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_two_stepKernel.continuous.intervalIntegrable 0 x)
    (contDiff_two_stepKernel.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
    contDiff_two_stepKernel.continuous.continuousAt

private lemma contDiff_three_smoothStep : ContDiff ℝ 3 smoothStep := by
  have hd : Differentiable ℝ smoothStep := fun x ↦ (hasDerivAt_smoothStep x).differentiableAt
  have heq : deriv smoothStep = stepKernel := funext fun x ↦ (hasDerivAt_smoothStep x).deriv
  rw [show (3 : WithTop ℕ∞) = ((2 : WithTop ℕ∞) + 1) by rfl, contDiff_succ_iff_deriv]
  exact ⟨hd, fun h ↦ by simp at h, heq ▸ contDiff_two_stepKernel⟩

private lemma smoothStep_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : smoothStep x = 0 := by
  dsimp [smoothStep]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hlt.le]
    have hzero : ∫ y in Set.Ioc x 0, stepKernel y = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ stepKernel_zero_of_le_zero hy.2
    rw [hzero, neg_zero]

private lemma smoothStep_one_of_ge_one {x : ℝ} (hx : 1 ≤ x) : smoothStep x = 1 := by
  dsimp [smoothStep]
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (contDiff_two_stepKernel.continuous.intervalIntegrable (μ := volume) 0 1)
    (contDiff_two_stepKernel.continuous.intervalIntegrable (μ := volume) 1 x)
  have htail : ∫ y in (1 : ℝ)..x, stepKernel y = 0 := by
    rw [intervalIntegral.integral_of_le hx]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ stepKernel_zero_of_ge_one hy.1.le
  rw [← ha, stepKernel_integral_one, htail, add_zero]

private lemma smoothStep_bounds (x : ℝ) : 0 ≤ smoothStep x ∧ smoothStep x ≤ 1 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [smoothStep_zero_of_le_zero hx0]; exact ⟨le_rfl, zero_le_one⟩
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [smoothStep_one_of_ge_one hx1]; exact ⟨zero_le_one, le_rfl⟩
    · refine ⟨intervalIntegral.integral_nonneg (μ := volume) hx0.le fun y _ ↦
          stepKernel_nonneg y, ?_⟩
      rw [← stepKernel_integral_one]
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (contDiff_two_stepKernel.continuous.intervalIntegrable (μ := volume) 0 x)
        (contDiff_two_stepKernel.continuous.intervalIntegrable (μ := volume) x 1)
      have htail : 0 ≤ ∫ y in x..1, stepKernel y :=
        intervalIntegral.integral_nonneg (μ := volume) hx1.le fun y _ ↦ stepKernel_nonneg y
      dsimp [smoothStep]
      linarith

/-- Explicit `C^3` plateau bump on `[1, 23]`: `0` on `(-∞, 1] ∪ [23, ∞)`, `1` on `[2, 22]`. -/
private noncomputable def plateauBump (x : ℝ) : ℝ :=
  smoothStep (x - 1) * (1 - smoothStep (x - 22))

private lemma contDiff_three_plateauBump : ContDiff ℝ 3 plateauBump := by
  have h1 : ContDiff ℝ 3 (fun x : ℝ ↦ smoothStep (x - 1)) :=
    contDiff_three_smoothStep.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ 3 (fun x : ℝ ↦ 1 - smoothStep (x - 22)) :=
    contDiff_const.sub (contDiff_three_smoothStep.comp (contDiff_id.sub contDiff_const))
  exact h1.mul h2

private lemma plateauBump_bounds (x : ℝ) : 0 ≤ plateauBump x ∧ plateauBump x ≤ 1 := by
  obtain ⟨h1a, h1b⟩ := smoothStep_bounds (x - 1)
  obtain ⟨h2a, h2b⟩ := smoothStep_bounds (x - 22)
  dsimp [plateauBump]
  refine ⟨mul_nonneg h1a (sub_nonneg.mpr h2b), ?_⟩
  nlinarith

private lemma plateauBump_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : plateauBump x = 0 := by
  dsimp [plateauBump]
  rw [smoothStep_zero_of_le_zero (by linarith), zero_mul]

private lemma plateauBump_zero_of_ge_23 {x : ℝ} (hx : 23 ≤ x) : plateauBump x = 0 := by
  dsimp [plateauBump]
  rw [smoothStep_one_of_ge_one (by linarith), smoothStep_one_of_ge_one (by linarith), sub_self,
    mul_zero]

private lemma plateauBump_one_on_Icc {x : ℝ} (hx2 : 2 ≤ x) (hx22 : x ≤ 22) :
    plateauBump x = 1 := by
  dsimp [plateauBump]
  rw [smoothStep_one_of_ge_one (by linarith), smoothStep_zero_of_le_zero (by linarith)]
  ring

private lemma hasDerivAt_plateauBump (x : ℝ) :
    HasDerivAt plateauBump
      (stepKernel (x - 1) * (1 - smoothStep (x - 22)) -
        smoothStep (x - 1) * stepKernel (x - 22)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ smoothStep (y - 1)) (stepKernel (x - 1) * 1) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_smoothStep (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - smoothStep (y - 22)) (-(stepKernel (x - 22) * 1)) x := by
    have ha : HasDerivAt (fun y : ℝ ↦ smoothStep (y - 22)) (stepKernel (x - 22) * 1) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_smoothStep (x - 22)).comp x ((hasDerivAt_id x).sub_const 22)
    simpa [Function.comp_def] using ha.const_sub (1 : ℝ)
  change HasDerivAt (fun y : ℝ ↦ smoothStep (y - 1) * (1 - smoothStep (y - 22))) _ x
  convert h1.mul h2 using 1
  ring

private lemma plateauBump_deriv_zero_of_le_one {x : ℝ} (hx : x ≤ 1) :
    deriv plateauBump x = 0 := by
  rw [(hasDerivAt_plateauBump x).deriv, stepKernel_zero_of_le_zero (by linarith),
    smoothStep_zero_of_le_zero (by linarith), stepKernel_zero_of_le_zero (by linarith)]
  ring

private lemma plateauBump_deriv_zero_of_ge_23 {x : ℝ} (hx : 23 ≤ x) :
    deriv plateauBump x = 0 := by
  rw [(hasDerivAt_plateauBump x).deriv, stepKernel_zero_of_ge_one (by linarith),
    smoothStep_one_of_ge_one (by linarith), sub_self, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero]
  exact Or.inr (stepKernel_zero_of_ge_one (by linarith))

private lemma plateauBump_deriv_zero_on_Icc {x : ℝ} (hx2 : 2 ≤ x) (hx22 : x ≤ 22) :
    deriv plateauBump x = 0 := by
  rw [(hasDerivAt_plateauBump x).deriv, stepKernel_zero_of_ge_one (by linarith),
    stepKernel_zero_of_le_zero (by linarith)]
  ring

private lemma plateauBump_deriv_sq_le_nine (x : ℝ) : deriv plateauBump x ^ 2 ≤ 9 := by
  have h1 := stepKernel_nonneg (x - 1)
  have h1' := stepKernel_le_three (x - 1)
  have h2 := stepKernel_nonneg (x - 22)
  have h2' := stepKernel_le_three (x - 22)
  obtain ⟨hs1a, hs1b⟩ := smoothStep_bounds (x - 1)
  obtain ⟨hs2a, hs2b⟩ := smoothStep_bounds (x - 22)
  rw [(hasDerivAt_plateauBump x).deriv]
  have hlow : -(3 : ℝ) ≤ stepKernel (x - 1) * (1 - smoothStep (x - 22)) -
      smoothStep (x - 1) * stepKernel (x - 22) := by
    nlinarith
  have hhigh : stepKernel (x - 1) * (1 - smoothStep (x - 22)) -
      smoothStep (x - 1) * stepKernel (x - 22) ≤ 3 := by
    nlinarith
  nlinarith [sq_abs (stepKernel (x - 1) * (1 - smoothStep (x - 22)) -
    smoothStep (x - 1) * stepKernel (x - 22))]

private lemma plateauBump_energy_negative :
    ∫ x in Set.Ioi (0 : ℝ), (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2) < 0 := by
  have hcont : Continuous fun x : ℝ ↦
      1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2 := by
    have h0 : Continuous plateauBump := contDiff_three_plateauBump.continuous
    have hp1 : ContDiff ℝ 2 (deriv plateauBump) :=
      (contDiff_succ_iff_deriv.mp
        (show ContDiff ℝ ((2 : WithTop ℕ∞) + 1) plateauBump from contDiff_three_plateauBump)).2.2
    have h1 : Continuous (deriv plateauBump) := hp1.continuous
    fun_prop
  have hzero_ge : ∀ x ≥ (23 : ℝ),
      1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2 = 0 := by
    intro x hx
    rw [plateauBump_zero_of_ge_23 hx, plateauBump_deriv_zero_of_ge_23 hx]
    ring
  have hIoi : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 23 ∪ Set.Ioi 23 := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x 23 with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr hgt
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  have hi1 : IntegrableOn
      (fun x : ℝ ↦ 1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)
      (Set.Ioc 0 23) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi2 : IntegrableOn
      (fun x : ℝ ↦ 1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)
      (Set.Ioi 23) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi 23)).congr_fun
      (fun x hx ↦ (hzero_ge x (le_of_lt (Set.mem_Ioi.mp hx))).symm) measurableSet_Ioi
  rw [hIoi, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hzero_ge x (le_of_lt (Set.mem_Ioi.mp hx)),
    add_zero, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 23)]
  have h_split :
      (∫ x in (0 : ℝ)..23, (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)) =
        (∫ x in (0 : ℝ)..1, (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)) +
        (∫ x in (1 : ℝ)..2, (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)) +
        (∫ x in (2 : ℝ)..22, (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)) +
        (∫ x in (22 : ℝ)..23, (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 1) (hcont.intervalIntegrable (μ := volume) 1 2)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 2) (hcont.intervalIntegrable (μ := volume) 2 22)
    have ha3 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 22) (hcont.intervalIntegrable (μ := volume) 22 23)
    linarith
  have h01 : (∫ x in (0 : ℝ)..1,
      (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [plateauBump_zero_of_le_one hx.2, plateauBump_deriv_zero_of_le_one hx.2]
    ring
  have h2_22 : (∫ x in (2 : ℝ)..22,
      (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)) = -10 := by
    have hcon : ∫ x in (2 : ℝ)..22,
        (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2) =
        ∫ _ in (2 : ℝ)..22, (-1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 22)] at hx
      rw [plateauBump_one_on_Icc hx.1 hx.2, plateauBump_deriv_zero_on_Icc hx.1 hx.2]
      ring
    rw [hcon, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have h12 : (∫ x in (1 : ℝ)..2,
      (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)) ≤ 9 / 2 := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      (hcont.intervalIntegrable (μ := volume) 1 2)
      (intervalIntegrable_const (μ := volume) (c := (9 / 2 : ℝ))) fun x _ ↦ by
      have hsq : 0 ≤ plateauBump x ^ 2 := sq_nonneg _
      have hd := plateauBump_deriv_sq_le_nine x
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have h22_23 : (∫ x in (22 : ℝ)..23,
      (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2)) ≤ 9 / 2 := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (22 : ℝ) ≤ 23)
      (hcont.intervalIntegrable (μ := volume) 22 23)
      (intervalIntegrable_const (μ := volume) (c := (9 / 2 : ℝ))) fun x _ ↦ by
      have hsq : 0 ≤ plateauBump x ^ 2 := sq_nonneg _
      have hd := plateauBump_deriv_sq_le_nine x
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  linarith

/-- Odd extension `Φ(x) = plateauBump x - plateauBump (-x)` is `C^3(ℝ)`, odd, agrees with
`plateauBump` on `[0, ∞)`, and satisfies `E(0) < 0` for `g(z) = -z`. -/
private noncomputable def plateauOddExt (x : ℝ) : ℝ := plateauBump x - plateauBump (-x)

private lemma contDiff_three_plateauOddExt : ContDiff ℝ 3 plateauOddExt :=
  contDiff_three_plateauBump.sub (contDiff_three_plateauBump.comp contDiff_neg)

private lemma plateauOddExt_odd (x : ℝ) : plateauOddExt (-x) = -plateauOddExt x := by
  dsimp [plateauOddExt]
  rw [neg_neg]
  ring

private lemma plateauOddExt_eq_on_nonneg {x : ℝ} (hx : 0 ≤ x) :
    plateauOddExt x = plateauBump x := by
  dsimp [plateauOddExt]
  rw [plateauBump_zero_of_le_one (show -x ≤ 1 by linarith), sub_zero]

/-- **Counterexample to Section 4 Assertion 3 without `λ > 2`**:
with `a = 1`, `g(z) = -z` (`λ = 2`, so `z g(z) = -z² ≤ 2 G(z)`), homogeneous Dirichlet boundary
data (`B = I`, `μ ≡ 0`, `F ≡ 0`), `ψ ≡ 0`, and compactly supported `φ ∈ C_c²([0, ∞))` with
`telegraphInitialEnergy 1 (potentialPrimitive g) φ ψ < 0`, the mixed problem `(1)–(3)` admits
a global classical solution `u ∈ C²(Q̄)` given by the Riemann–Hadamard formula for
`u_tt - u_xx - u = 0`. -/
theorem assertion3_missing_lambda_counterexample :
    ∃ (a lam : ℝ) (f : ℝ × ℝ → ℝ → ℝ) (F : ℝ × ℝ → ℝ) (φ ψ μ g : ℝ → ℝ)
      (B : BoundaryOp) (u : ℝ × ℝ → ℝ),
      0 < a ∧ lam = 2 ∧ Condition1 f F φ ψ μ g ∧
        (∀ z : ℝ, z * g z ≤ lam * potentialPrimitive g z) ∧
        telegraphInitialEnergy a (potentialPrimitive g) φ ψ < 0 ∧
        IsClassicalMixedSol a f F φ ψ μ B u := by
  let a : ℝ := 1
  let lam : ℝ := 2
  let g : ℝ → ℝ := fun z ↦ -z
  let f : ℝ × ℝ → ℝ → ℝ := fun _ z ↦ -g z
  let F : ℝ × ℝ → ℝ := 0
  let μ : ℝ → ℝ := 0
  let ψ : ℝ → ℝ := 0
  let φ : ℝ → ℝ := plateauBump
  let u : ℝ × ℝ → ℝ := riemannSol plateauOddExt
  have hG_eq : ∀ z : ℝ, potentialPrimitive g z = -(1 / 2 * z ^ 2) := by
    intro z
    have hderiv : ∀ ξ ∈ Set.uIcc 0 z, HasDerivAt (fun w : ℝ ↦ -(1 / 2 * w ^ 2)) (g ξ) ξ := by
      intro ξ _
      convert ((hasDerivAt_pow 2 ξ).const_mul (1 / 2 : ℝ)).neg using 1
      dsimp [g]
      ring
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    rw [potentialPrimitive_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 z)]
    ring
  have hc1 : Condition1 f F φ ψ μ g := by
    rw [condition1_iff]
    have hφ_cd : ContDiff ℝ 2 φ := contDiff_three_plateauBump.of_le (by norm_num)
    have hφ_supp : HasCompactSupportOnNonneg φ := by
      rw [hasCompactSupportOnNonneg_iff]
      exact ⟨23, by norm_num, fun x hx ↦ plateauBump_zero_of_ge_23 hx⟩
    have hg_cd : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
    refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, by simp [g], hg_cd,
      hφ_cd.contDiffOn, hφ_supp, contDiffOn_const, ?_⟩
    rw [hasCompactSupportOnNonneg_iff]
    exact ⟨0, le_rfl, fun _ _ ↦ rfl⟩
  have hineq : ∀ z : ℝ, z * g z ≤ lam * potentialPrimitive g z := by
    intro z
    rw [hG_eq]
    dsimp [g, lam]
    linarith
  have hneg : telegraphInitialEnergy a (potentialPrimitive g) φ ψ < 0 := by
    have hcon : ∫ x in Set.Ioi (0 : ℝ),
        (1 / 2 * (ψ x ^ 2 + a ^ 2 * derivWithin φ (Set.Ici 0) x ^ 2) +
          potentialPrimitive g (φ x)) =
        ∫ x in Set.Ioi (0 : ℝ),
          (1 / 2 * deriv plateauBump x ^ 2 - 1 / 2 * plateauBump x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hd : DifferentiableAt ℝ plateauBump x :=
        (contDiff_three_plateauBump.of_le (by norm_num)).differentiable one_ne_zero x
      rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) x (le_of_lt hx)),
        hG_eq]
      dsimp [a, ψ, φ]
      ring
    rw [telegraphInitialEnergy_def, hcon]
    exact plateauBump_energy_negative
  have hsol : IsClassicalMixedSol a f F φ ψ μ .dirichlet u := by
    rw [isClassicalMixedSol_iff]
    refine ⟨(contDiff_two_riemannSol (contDiff_three_plateauOddExt.of_le (by norm_num))).contDiffOn,
      ?_, ?_, ?_⟩
    · intro t ht x hx
      have hpde := riemannSol_pde contDiff_three_plateauOddExt t x ht.le hx.le
      have hf_eq : f (t, x) (u (t, x)) = u (t, x) := by dsimp [f, g]; ring
      have hF_eq : F (t, x) = 0 := rfl
      rw [hf_eq, hF_eq]
      dsimp [a]
      linarith [hpde]
    · intro x hx
      refine ⟨?_, ?_⟩
      · change riemannSol plateauOddExt (0, x) = plateauBump x
        rw [riemannSol_initial_val, plateauOddExt_eq_on_nonneg hx]
      · exact riemannSol_initial_deriv (contDiff_three_plateauOddExt.of_le (by norm_num)) x
    · intro t _
      rw [BoundaryOp.apply_dirichlet]
      exact riemannSol_boundary_zero contDiff_three_plateauOddExt.continuous plateauOddExt_odd t
  exact ⟨a, lam, f, F, φ, ψ, μ, g, .dirichlet, u, one_pos, rfl, hc1, hineq, hneg, hsol⟩

/-- **Counterexample to the printed `E(0)` formula in Section 4**:
with `a = 10`, `g(z) = -z^3`, `ψ = 0`, and `φ(x) = 2 * plateauBump x`,
the printed `E(0)` expression `paperInitialEnergy` (`(φ')² + a² ψ²`) is strictly negative while
`telegraphEnergy a G u 0 = telegraphInitialEnergy a G φ ψ` is strictly positive. -/
theorem paperInitialEnergy_ne_telegraphEnergy_zero :
    ∃ (a : ℝ) (f : ℝ × ℝ → ℝ → ℝ) (F : ℝ × ℝ → ℝ) (φ ψ μ g : ℝ → ℝ)
      (u : ℝ × ℝ → ℝ),
      0 < a ∧ Condition1 f F φ ψ μ g ∧
        (∀ x ≥ 0, u (0, x) = φ x ∧ partialT u (0, x) = ψ x) ∧
        paperInitialEnergy a (potentialPrimitive g) φ ψ < 0 ∧
        0 < telegraphEnergy a (potentialPrimitive g) u 0 := by
  let a : ℝ := 10
  let g : ℝ → ℝ := fun z ↦ -(z ^ 3)
  let f : ℝ × ℝ → ℝ → ℝ := fun _ z ↦ -g z
  let F : ℝ × ℝ → ℝ := 0
  let μ : ℝ → ℝ := 0
  let ψ : ℝ → ℝ := 0
  let φ : ℝ → ℝ := fun x ↦ 2 * plateauBump x
  let u : ℝ × ℝ → ℝ := fun p ↦ φ p.2 + p.1 * ψ p.2
  have hG_eq : ∀ z : ℝ, potentialPrimitive g z = -(z ^ 4 / 4) := by
    intro z
    have hderiv : ∀ ξ ∈ Set.uIcc 0 z, HasDerivAt (fun w : ℝ ↦ -(w ^ 4 / 4)) (g ξ) ξ := by
      intro ξ _
      convert ((hasDerivAt_pow 4 ξ).div_const 4).neg using 1
      dsimp [g]
      ring
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    rw [potentialPrimitive_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 z)]
    ring
  have hc1 : Condition1 f F φ ψ μ g := by
    rw [condition1_iff]
    have hφ_cd : ContDiff ℝ 2 φ :=
      contDiff_const.mul (contDiff_three_plateauBump.of_le (by norm_num))
    have hφ_supp : HasCompactSupportOnNonneg φ := by
      rw [hasCompactSupportOnNonneg_iff]
      exact ⟨23, by norm_num, fun x hx ↦ by simp [φ, plateauBump_zero_of_ge_23 hx]⟩
    have hg_cd : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
    refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, by simp [g], hg_cd,
      hφ_cd.contDiffOn, hφ_supp, contDiffOn_const, ?_⟩
    rw [hasCompactSupportOnNonneg_iff]
    exact ⟨0, le_rfl, fun _ _ ↦ rfl⟩
  have hinit : ∀ x ≥ 0, u (0, x) = φ x ∧ partialT u (0, x) = ψ x := by
    intro x _
    refine ⟨by simp [u], ?_⟩
    have hd : HasDerivAt (fun s ↦ φ x + s * ψ x) (ψ x) 0 := by
      have hlin := (hasDerivAt_const (0 : ℝ) (φ x)).add ((hasDerivAt_id 0).mul_const (ψ x))
      convert hlin using 1
      · ext s; simp
      · simp
    exact partialT_eq_deriv_of_hasDerivAt le_rfl hd
  have hφ_deriv : ∀ x : ℝ, deriv φ x = 2 * deriv plateauBump x := by
    intro x
    have hd := (hasDerivAt_plateauBump x).const_mul (2 : ℝ)
    change deriv (fun y ↦ 2 * plateauBump y) x = 2 * deriv plateauBump x
    rw [hd.deriv, (hasDerivAt_plateauBump x).deriv]
  have hcont_b : Continuous plateauBump := contDiff_three_plateauBump.continuous
  have hcont_d : Continuous (deriv plateauBump) :=
    ((contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ ((2 : WithTop ℕ∞) + 1) plateauBump from
        contDiff_three_plateauBump)).2.2).continuous
  have h_cs : 1 ≤ ∫ x in (1 : ℝ)..2, deriv plateauBump x ^ 2 := by
    have h_int1 : (∫ x in (1 : ℝ)..2, deriv plateauBump x) = 1 := by
      have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
          HasDerivAt plateauBump (deriv plateauBump x) x := by
        intro x _
        have hd := hasDerivAt_plateauBump x
        rw [hd.deriv]
        exact hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_d.intervalIntegrable 1 2),
        plateauBump_one_on_Icc (by norm_num) (by norm_num),
        plateauBump_zero_of_le_one (by norm_num), sub_zero]
    have hnonneg : 0 ≤ ∫ x in (1 : ℝ)..2, (deriv plateauBump x - 1) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hexp : ∫ x in (1 : ℝ)..2, (deriv plateauBump x - 1) ^ 2 =
        (∫ x in (1 : ℝ)..2, deriv plateauBump x ^ 2) -
          2 * (∫ x in (1 : ℝ)..2, deriv plateauBump x) + ∫ _ in (1 : ℝ)..2, (1 : ℝ) := by
      have hcon : ∫ x in (1 : ℝ)..2, (deriv plateauBump x - 1) ^ 2 =
          ∫ x in (1 : ℝ)..2, (deriv plateauBump x ^ 2 - 2 * deriv plateauBump x + 1) := by
        refine intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hi2 : IntervalIntegrable (fun x ↦ deriv plateauBump x ^ 2) volume 1 2 :=
        (hcont_d.pow 2).intervalIntegrable 1 2
      have hi1 : IntervalIntegrable (deriv plateauBump) volume 1 2 :=
        hcont_d.intervalIntegrable 1 2
      rw [hcon, intervalIntegral.integral_add (hi2.sub (hi1.const_mul 2)) intervalIntegrable_const,
        intervalIntegral.integral_sub hi2 (hi1.const_mul 2), intervalIntegral.integral_const_mul]
    rw [hexp, h_int1, intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    linarith
  have h_d_total : (∫ x in (0 : ℝ)..23, deriv plateauBump x ^ 2) ≤ 18 := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 0 1)
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 1 2)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 0 2)
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 2 22)
    have ha3 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 0 22)
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 22 23)
    dsimp only [Pi.pow_apply] at ha1 ha2 ha3
    have h01 : (∫ x in (0 : ℝ)..1, deriv plateauBump x ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [plateauBump_deriv_zero_of_le_one hx.2, zero_pow (by norm_num)]
    have h2_22 : (∫ x in (2 : ℝ)..22, deriv plateauBump x ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 22)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [plateauBump_deriv_zero_on_Icc hx.1.le hx.2, zero_pow (by norm_num)]
    have h12 : (∫ x in (1 : ℝ)..2, deriv plateauBump x ^ 2) ≤ 9 := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
        ((hcont_d.pow 2).intervalIntegrable (μ := volume) 1 2)
        (intervalIntegrable_const (μ := volume)) fun x _ ↦ plateauBump_deriv_sq_le_nine x
      dsimp only [Pi.pow_apply] at hm
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have h22_23 : (∫ x in (22 : ℝ)..23, deriv plateauBump x ^ 2) ≤ 9 := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (22 : ℝ) ≤ 23)
        ((hcont_d.pow 2).intervalIntegrable (μ := volume) 22 23)
        (intervalIntegrable_const (μ := volume)) fun x _ ↦ plateauBump_deriv_sq_le_nine x
      dsimp only [Pi.pow_apply] at hm
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    linarith
  have h_d_pos : 1 ≤ ∫ x in (0 : ℝ)..23, deriv plateauBump x ^ 2 := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 0 1)
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 1 2)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 0 2)
      ((hcont_d.pow 2).intervalIntegrable (μ := volume) 2 23)
    dsimp only [Pi.pow_apply] at ha1 ha2
    have h01 : 0 ≤ ∫ x in (0 : ℝ)..1, deriv plateauBump x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have h2_23 : 0 ≤ ∫ x in (2 : ℝ)..23, deriv plateauBump x ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    linarith
  have h_b4_lower : 20 ≤ ∫ x in (0 : ℝ)..23, plateauBump x ^ 4 := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_b.pow 4).intervalIntegrable (μ := volume) 0 2)
      ((hcont_b.pow 4).intervalIntegrable (μ := volume) 2 22)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_b.pow 4).intervalIntegrable (μ := volume) 0 22)
      ((hcont_b.pow 4).intervalIntegrable (μ := volume) 22 23)
    dsimp only [Pi.pow_apply] at ha1 ha2
    have h02 : 0 ≤ ∫ x in (0 : ℝ)..2, plateauBump x ^ 4 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ pow_nonneg (plateauBump_bounds _).1 4
    have h22_23 : 0 ≤ ∫ x in (22 : ℝ)..23, plateauBump x ^ 4 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ pow_nonneg (plateauBump_bounds _).1 4
    have h2_22 : (∫ x in (2 : ℝ)..22, plateauBump x ^ 4) = 20 := by
      have hcon : ∫ x in (2 : ℝ)..22, plateauBump x ^ 4 = ∫ _ in (2 : ℝ)..22, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 22)] at hx
        rw [plateauBump_one_on_Icc hx.1 hx.2, one_pow]
      rw [hcon, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    linarith
  have h_b4_upper : (∫ x in (0 : ℝ)..23, plateauBump x ^ 4) ≤ 22 := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_b.pow 4).intervalIntegrable (μ := volume) 0 1)
      ((hcont_b.pow 4).intervalIntegrable (μ := volume) 1 23)
    dsimp only [Pi.pow_apply] at ha1
    have h01 : (∫ x in (0 : ℝ)..1, plateauBump x ^ 4) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [plateauBump_zero_of_le_one hx.2, zero_pow (by norm_num)]
    have h1_23 : (∫ x in (1 : ℝ)..23, plateauBump x ^ 4) ≤ 22 := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 23)
        ((hcont_b.pow 4).intervalIntegrable (μ := volume) 1 23)
        (intervalIntegrable_const (μ := volume)) fun x _ ↦ by
        obtain ⟨hlo, hhi⟩ := plateauBump_bounds x
        exact pow_le_one₀ hlo hhi
      dsimp only [Pi.pow_apply] at hm
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    linarith
  have hIoi : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 23 ∪ Set.Ioi 23 := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x 23 with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr hgt
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  have h_reduce : ∀ c_d c_g : ℝ,
      (∫ x in Set.Ioi (0 : ℝ), (c_d * deriv plateauBump x ^ 2 - c_g * plateauBump x ^ 4)) =
        c_d * (∫ x in (0 : ℝ)..23, deriv plateauBump x ^ 2) -
          c_g * (∫ x in (0 : ℝ)..23, plateauBump x ^ 4) := by
    intro c_d c_g
    have hc : Continuous fun x : ℝ ↦ c_d * deriv plateauBump x ^ 2 - c_g * plateauBump x ^ 4 := by
      fun_prop
    have hz : ∀ x ≥ (23 : ℝ), c_d * deriv plateauBump x ^ 2 - c_g * plateauBump x ^ 4 = 0 := by
      intro x hx
      rw [plateauBump_zero_of_ge_23 hx, plateauBump_deriv_zero_of_ge_23 hx]
      ring
    have hi1 : IntegrableOn
        (fun x ↦ c_d * deriv plateauBump x ^ 2 - c_g * plateauBump x ^ 4) (Set.Ioc 0 23) volume :=
      hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn
        (fun x ↦ c_d * deriv plateauBump x ^ 2 - c_g * plateauBump x ^ 4) (Set.Ioi 23) volume :=
      (integrableOn_zero (μ := volume) (s := Set.Ioi 23)).congr_fun
        (fun x hx ↦ (hz x (le_of_lt (Set.mem_Ioi.mp hx))).symm) measurableSet_Ioi
    rw [hIoi, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hz x (le_of_lt (Set.mem_Ioi.mp hx)),
      add_zero, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 23)]
    have hiA : IntervalIntegrable (fun x : ℝ ↦ c_d * deriv plateauBump x ^ 2) volume 0 23 :=
      ((hcont_d.pow 2).const_mul c_d).intervalIntegrable 0 23
    have hiB : IntervalIntegrable (fun x : ℝ ↦ c_g * plateauBump x ^ 4) volume 0 23 :=
      ((hcont_b.pow 4).const_mul c_g).intervalIntegrable 0 23
    have hsub_eq : (∫ x in (0 : ℝ)..23, (c_d * deriv plateauBump x ^ 2 - c_g * plateauBump x ^ 4)) =
        (∫ x in (0 : ℝ)..23, c_d * deriv plateauBump x ^ 2) -
          (∫ x in (0 : ℝ)..23, c_g * plateauBump x ^ 4) :=
      intervalIntegral.integral_sub hiA hiB
    rw [hsub_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hpaper : paperInitialEnergy a (potentialPrimitive g) φ ψ < 0 := by
    have hcon : ∫ x in Set.Ioi (0 : ℝ),
        (1 / 2 * (derivWithin φ (Set.Ici 0) x ^ 2 + a ^ 2 * ψ x ^ 2) +
          potentialPrimitive g (φ x)) =
        ∫ x in Set.Ioi (0 : ℝ), (2 * deriv plateauBump x ^ 2 - 4 * plateauBump x ^ 4) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hd : DifferentiableAt ℝ φ x :=
        ((contDiff_const.mul contDiff_three_plateauBump).of_le (by norm_num)).differentiable
          one_ne_zero x
      rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) x (le_of_lt hx)),
        hφ_deriv x, hG_eq]
      dsimp [a, ψ, φ]
      ring
    rw [paperInitialEnergy_def, hcon, h_reduce 2 4]
    linarith
  have htrue : 0 < telegraphEnergy a (potentialPrimitive g) u 0 := by
    rw [telegraphEnergy_zero_eq_telegraphInitialEnergy hinit, telegraphInitialEnergy_def]
    have hcon : ∫ x in Set.Ioi (0 : ℝ),
        (1 / 2 * (ψ x ^ 2 + a ^ 2 * derivWithin φ (Set.Ici 0) x ^ 2) +
          potentialPrimitive g (φ x)) =
        ∫ x in Set.Ioi (0 : ℝ), (200 * deriv plateauBump x ^ 2 - 4 * plateauBump x ^ 4) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hd : DifferentiableAt ℝ φ x :=
        ((contDiff_const.mul contDiff_three_plateauBump).of_le (by norm_num)).differentiable
          one_ne_zero x
      rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) x (le_of_lt hx)),
        hφ_deriv x, hG_eq]
      dsimp [a, ψ, φ]
      ring
    rw [hcon, h_reduce 200 4]
    linarith
  exact ⟨a, f, F, φ, ψ, μ, g, u, by norm_num, hc1, hinit, hpaper, htrue⟩

end Counterexamples

end Papers.arxiv_2303_17483
