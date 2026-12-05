module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600 (v1), https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12600.TestEquation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Asymptotics and Uniqueness for the Continuous Volterra Test Equation

Uniqueness and qualitative asymptotic properties of the continuous linear Volterra test equation
from Section 3 of J. S. C. Prentice (`arXiv:2306.12600` (v1), `Volterra_IDE_general.tex:150-191`),
under standard Lean axioms:

- Uniqueness & regularity: `eqOn_testSol_of_isTestEquationSolOnNonneg`,
  `eq_testSol_of_isTestEquationSol`, `isTestEquationSol_iff_eq_testSol`,
  `contDiff_of_isTestEquationSol`.
- Special parameter rays: `testSol_zero_zero`, `testSol_gam_zero`,
  `testSol_lam_zero_of_gam_nonneg`, `testSol_lam_zero_of_gam_neg`.
- Third-quadrant stability bounds: `abs_testSol_lt_two_iff`, `abs_testSol_le_two_iff`.
- Monotonicity, oscillatory amplitude growth (`Volterra_IDE_general.tex:176-178`), divergence, and
  decay: `strictMonoOn_testSol_iff`, `monotoneOn_testSol_iff`,
  `strictMono_oscillatoryAmplitude_of_lam_pos`, `tendsto_oscillatoryAmplitude_atTop_of_lam_pos`,
  `tendsto_abs_testSol_atTop_iff`, `unbounded_testSol_of_discriminant_neg_of_lam_pos`,
  `tendsto_abs_testSol_zero_iff`, `tendsto_testSol_zero_iff`, and boundary counterexamples.
-/

public section

namespace Papers.arxiv_2306_12600

open Filter

/-! ### Uniqueness via exponential-damped energy method -/

private theorem abs_energy_deriv_le (lam gam i w : ℝ) :
    |2 * (1 + gam) * i * w + 2 * lam * w ^ 2| ≤ (1 + |gam| + 2 * |lam|) * (i ^ 2 + w ^ 2) := by
  have hiw : 2 * |i| * |w| ≤ i ^ 2 + w ^ 2 := by
    simpa [sq_abs] using two_mul_le_add_sq |i| |w|
  have h1 : |2 * (1 + gam) * i * w| ≤ (1 + |gam|) * (i ^ 2 + w ^ 2) := by
    have heq : |2 * (1 + gam) * i * w| = |1 + gam| * (2 * |i| * |w|) := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [heq]
    exact mul_le_mul (by simpa [abs_one] using abs_add_le (1 : ℝ) gam) hiw
      (by positivity) (by positivity)
  have h2 : |2 * lam * w ^ 2| ≤ (2 * |lam|) * (i ^ 2 + w ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg i)) (by positivity)
  calc
    |2 * (1 + gam) * i * w + 2 * lam * w ^ 2|
        ≤ |2 * (1 + gam) * i * w| + |2 * lam * w ^ 2| := abs_add_le _ _
    _ ≤ (1 + |gam|) * (i ^ 2 + w ^ 2) + (2 * |lam|) * (i ^ 2 + w ^ 2) := add_le_add h1 h2
    _ = (1 + |gam| + 2 * |lam|) * (i ^ 2 + w ^ 2) := by ring

private theorem eq_zero_on_Icc_of_nonneg {lam gam b : ℝ} (hb : 0 < b) {w : ℝ → ℝ}
    (hw0 : w 0 = 0) (hwc : ContinuousOn w (Set.Icc 0 b))
    (hwd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt w (lam * w x + gam * ∫ t in (0 : ℝ)..x, w t) x) :
    w b = 0 := by
  let I : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, w t
  let C : ℝ := 1 + |gam| + 2 * |lam|
  let E : ℝ → ℝ := fun x => I x ^ 2 + w x ^ 2
  let F : ℝ → ℝ := fun x => Real.exp (-C * x) * E x
  have hw_int_b : IntervalIntegrable w MeasureTheory.volume 0 b :=
    (Set.uIcc_of_le hb.le ▸ hwc).intervalIntegrable
  have hI_cont : ContinuousOn I (Set.Icc 0 b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hw_int_b Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hb.le] at h
  have hF_cont : ContinuousOn F (Set.Icc 0 b) :=
    (Continuous.continuousOn (by fun_prop)).mul ((hI_cont.pow 2).add (hwc.pow 2))
  have hF_deriv : ∀ x ∈ Set.Ioo 0 b,
      HasDerivAt F (Real.exp (-C * x) *
        (2 * (1 + gam) * I x * w x + 2 * lam * w x ^ 2 - C * E x)) x := fun x hx => by
    have hw_int_x : IntervalIntegrable w MeasureTheory.volume 0 x :=
      hw_int_b.mono_set (Set.uIcc_subset_uIcc_left
        (Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2.le⟩)))
    have hmeas : StronglyMeasurableAtFilter w (nhds x) MeasureTheory.volume :=
      (hwc.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hcont_at : ContinuousAt w x :=
      (hwc.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hx)
    have hI_at : HasDerivAt I (w x) x :=
      intervalIntegral.integral_hasDerivAt_right hw_int_x hmeas hcont_at
    have hE_at : HasDerivAt E (2 * I x * w x + 2 * w x * (lam * w x + gam * I x)) x := by
      simpa [E, pow_one] using
        (hI_at.pow 2).fun_add ((hwd x hx).pow 2)
    have hexp_at : HasDerivAt (fun t => Real.exp (-C * t)) (Real.exp (-C * x) * (-C)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-C)).exp
    refine (hexp_at.mul hE_at).congr_deriv ?_
    dsimp [E]; ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F _ hb hF_cont hF_deriv
  have hFc_nonpos :
      Real.exp (-C * c) * (2 * (1 + gam) * I c * w c + 2 * lam * w c ^ 2 - C * E c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (le_trans (le_abs_self _) (abs_energy_deriv_le lam gam (I c) (w c))))
  have hF0 : F 0 = 0 := by simp [F, E, I, hw0]
  have hFb_le : F b ≤ 0 := by
    rw [hc, hF0, sub_zero, sub_zero] at hFc_nonpos
    exact (div_nonpos_iff.mp hFc_nonpos).elim (fun h => absurd hb h.2.not_gt) (fun h => h.1)
  have hEb_zero : E b = 0 := by
    have hFb_zero : F b = 0 := le_antisymm hFb_le (by dsimp [F, E]; positivity)
    exact (mul_eq_zero.mp hFb_zero).resolve_left (Real.exp_ne_zero _)
  have hw_sq_zero : w b ^ 2 = 0 := by
    dsimp [E] at hEb_zero; linarith [sq_nonneg (I b), sq_nonneg (w b)]
  exact sq_eq_zero_iff.mp hw_sq_zero

private theorem eq_zero_on_Icc_of_nonpos {lam gam b : ℝ} (hb : b < 0) {w : ℝ → ℝ}
    (hw0 : w 0 = 0) (hwc : ContinuousOn w (Set.Icc b 0))
    (hwd : ∀ x ∈ Set.Ioo b 0, HasDerivAt w (lam * w x + gam * ∫ t in (0 : ℝ)..x, w t) x) :
    w b = 0 := by
  let w_rev : ℝ → ℝ := fun t => w (-t)
  have hw_rev_cont : ContinuousOn w_rev (Set.Icc 0 (-b)) :=
    hwc.comp continuous_neg.continuousOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hw_rev_deriv : ∀ t ∈ Set.Ioo 0 (-b),
      HasDerivAt w_rev ((-lam) * w_rev t + gam * ∫ s in (0 : ℝ)..t, w_rev s) t := fun t ht => by
    have hneg_mem : -t ∈ Set.Ioo b 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hchain := (hwd (-t) hneg_mem).comp t (hasDerivAt_neg t)
    have hint_neg : (∫ s in (0 : ℝ)..t, w_rev s) = -∫ s in (0 : ℝ)..(-t), w s := by
      dsimp [w_rev]
      rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
    refine hchain.congr_deriv ?_
    rw [hint_neg]; dsimp [w_rev]; ring
  have hres := eq_zero_on_Icc_of_nonneg (neg_pos.mpr hb) (by simp [w_rev, hw0])
    hw_rev_cont hw_rev_deriv
  simpa [w_rev] using hres

private theorem hasDerivAt_testDiff {lam gam : ℝ} {y : ℝ → ℝ}
    (hy_int : ∀ t, IntervalIntegrable y MeasureTheory.volume 0 t)
    (hy_d : ∀ t, HasDerivAt y (lam * (y t - 1) + gam * ∫ s in (0 : ℝ)..t, y s) t) (t : ℝ) :
    HasDerivAt (fun z => y z - testSol lam gam z)
      (lam * (y t - testSol lam gam t) + gam * ∫ s in (0 : ℝ)..t, (y s - testSol lam gam s)) t := by
  have hsol := isTestEquationSol_testSol lam gam
  have hint_sub : (∫ s in (0 : ℝ)..t, (y s - testSol lam gam s)) =
      (∫ s in (0 : ℝ)..t, y s) - ∫ s in (0 : ℝ)..t, testSol lam gam s :=
    intervalIntegral.integral_sub (hy_int t) (hsol.2.1.intervalIntegrable _ _)
  refine ((hy_d t).fun_sub (hsol.2.2 t)).congr_deriv ?_
  rw [hint_sub]
  ring

/-- Uniqueness on `[0, ∞)`: any half-line solution to the test equation coincides with `testSol`
on `Set.Ici 0`. -/
theorem eqOn_testSol_of_isTestEquationSolOnNonneg {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSolOnNonneg lam gam y) :
    Set.EqOn y (testSol lam gam) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hy.1]
  have hsol := isTestEquationSol_testSol lam gam
  let w : ℝ → ℝ := fun t => y t - testSol lam gam t
  have hwc : ContinuousOn w (Set.Icc 0 x) :=
    (hy.2.1.mono Set.Icc_subset_Ici_self).sub hsol.2.1.continuousOn
  have hwd : ∀ t ∈ Set.Ioo 0 x,
      HasDerivAt w (lam * w t + gam * ∫ s in (0 : ℝ)..t, w s) t := fun t ht => by
    have hy_int : IntervalIntegrable y MeasureTheory.volume 0 t := by
      have hsub : Set.uIcc 0 t ⊆ Set.Ici 0 := by
        rw [Set.uIcc_of_le ht.1.le]
        exact Set.Icc_subset_Ici_self
      exact (hy.2.1.mono hsub).intervalIntegrable
    have hint_sub : (∫ s in (0 : ℝ)..t, w s) =
        (∫ s in (0 : ℝ)..t, y s) - ∫ s in (0 : ℝ)..t, testSol lam gam s :=
      intervalIntegral.integral_sub hy_int (hsol.2.1.intervalIntegrable _ _)
    refine ((hy.2.2 t ht.1).fun_sub (hsol.2.2 t)).congr_deriv ?_
    rw [hint_sub]
    dsimp [w]
    ring
  exact sub_eq_zero.mp (eq_zero_on_Icc_of_nonneg hx_pos (by simp [w, hy.1]) hwc hwd)

/-- Global uniqueness: any global solution to the continuous test equation equals `testSol`. -/
theorem eq_testSol_of_isTestEquationSol {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) : y = testSol lam gam := by
  ext x
  rcases le_or_gt 0 x with hx | hx_neg
  · exact eqOn_testSol_of_isTestEquationSolOnNonneg hy.toOnNonneg hx
  have hsol := isTestEquationSol_testSol lam gam
  have hwx := eq_zero_on_Icc_of_nonpos hx_neg (w := fun t => y t - testSol lam gam t)
    (by simp [hy.1]) (hy.2.1.sub hsol.2.1).continuousOn
    (fun t _ => hasDerivAt_testDiff (fun z => hy.2.1.intervalIntegrable _ _) hy.2.2 t)
  exact sub_eq_zero.mp hwx

/-- Characterization of global test-equation solutions as `testSol lam gam`. -/
theorem isTestEquationSol_iff_eq_testSol {lam gam : ℝ} {y : ℝ → ℝ} :
    IsTestEquationSol lam gam y ↔ y = testSol lam gam :=
  ⟨eq_testSol_of_isTestEquationSol, fun h => h ▸ isTestEquationSol_testSol lam gam⟩

/-- Every global solution of the test equation is `C^∞`. -/
theorem contDiff_of_isTestEquationSol {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) : ContDiff ℝ ⊤ y := by
  rw [eq_testSol_of_isTestEquationSol hy]
  exact contDiff_testSol lam gam

/-! ### Explicit special cases and third-quadrant bounds -/

/-- When `λ = γ = 0`, the test solution is identically `2`. -/
theorem testSol_zero_zero (x : ℝ) : testSol 0 0 x = 2 := by
  rw [testSol_of_discriminant_eq_zero (by simp [testDiscriminant_def])]; simp

/-- When `γ = 0`, the test solution equals `e^{λ x} + 1` for all `λ, x : ℝ`. -/
theorem testSol_gam_zero (lam x : ℝ) : testSol lam 0 x = Real.exp (lam * x) + 1 := by
  have hΔ : 0 ≤ testDiscriminant lam 0 := by rw [testDiscriminant_def]; positivity
  rw [testSol_eq_testSolReal_of_nonneg hΔ, testSolReal_def, charRootMinus_def, charRootPlus_def,
    testDiscriminant_def]
  have hsqrt : Real.sqrt (lam ^ 2 + 4 * 0) = |lam| := by simpa using Real.sqrt_sq_eq_abs lam
  rw [hsqrt]
  rcases le_or_gt 0 lam with hlam | hlam
  · rw [abs_of_nonneg hlam]; simp [add_comm]
  · rw [abs_of_neg hlam]; simp

/-- When `λ = 0` and `0 ≤ γ`, `testSol 0 γ x = e^{-√γ x} + e^{√γ x}`. -/
theorem testSol_lam_zero_of_gam_nonneg {gam : ℝ} (hgam : 0 ≤ gam) (x : ℝ) :
    testSol 0 gam x = Real.exp (-Real.sqrt gam * x) + Real.exp (Real.sqrt gam * x) := by
  have hΔ : 0 ≤ testDiscriminant 0 gam := by rw [testDiscriminant_def]; linarith
  rw [testSol_eq_testSolReal_of_nonneg hΔ, testSolReal_def, charRootMinus_def, charRootPlus_def,
    testDiscriminant_def]
  have hsqrt : Real.sqrt (0 ^ 2 + 4 * gam) = 2 * Real.sqrt gam := by
    rw [zero_pow two_ne_zero, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; ring_nf

/-- When `λ = 0` and `γ < 0`, `testSol 0 γ x = 2 cos(√(-γ) x)`. -/
theorem testSol_lam_zero_of_gam_neg {gam : ℝ} (hgam : gam < 0) (x : ℝ) :
    testSol 0 gam x = 2 * Real.cos (Real.sqrt (-gam) * x) := by
  have hΔ : testDiscriminant 0 gam < 0 := by rw [testDiscriminant_def]; linarith
  rw [testSol_eq_testSolComplex_of_neg hΔ, testSolComplex_def, testDiscriminant_def]
  have hsqrt : Real.sqrt |0 ^ 2 + 4 * gam| = 2 * Real.sqrt (-gam) := by
    rw [zero_pow two_ne_zero, zero_add, abs_of_neg (by linarith),
      show -(4 * gam) = 2 ^ 2 * (-gam) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; simp [mul_div_cancel_left₀]

/-- In the real-root regime `0 ≤ λ² + 4γ`, the test solution is strictly positive everywhere. -/
theorem testSol_pos_of_nonneg_discriminant {lam gam : ℝ} (hΔ : 0 ≤ testDiscriminant lam gam)
    (x : ℝ) : 0 < testSol lam gam x := by
  rw [testSol_eq_testSolReal_of_nonneg hΔ, testSolReal_def]; positivity

private theorem abs_testSolComplex_le (lam gam x : ℝ) :
    |testSolComplex lam gam x| ≤ 2 * Real.exp (lam * x / 2) := by
  rw [testSolComplex_def, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Continuous stability bound: when `λ < 0` and `γ ≤ 0`, `|testSol λ γ x| < 2` for all `x > 0`. -/
theorem abs_testSol_lt_two_of_neg_of_nonpos {lam gam : ℝ} (hlam : lam < 0) (hgam : gam ≤ 0)
    {x : ℝ} (hx : 0 < x) : |testSol lam gam x| < 2 := by
  by_cases hΔ : 0 ≤ testDiscriminant lam gam
  · have hexp1 : Real.exp (charRootMinus lam gam * x) < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (charRootMinus_neg_of_lam_neg (gam := gam) hlam) hx)
    have hexp2 : Real.exp (charRootPlus lam gam * x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (charRootPlus_nonpos_of_nonpos_of_nonpos hlam.le hgam) hx.le)
    rw [abs_of_pos (testSol_pos_of_nonneg_discriminant hΔ x),
      testSol_eq_testSolReal_of_nonneg hΔ, testSolReal_def]
    linarith
  · rw [testSol_eq_testSolComplex_of_neg (lt_of_not_ge hΔ)]
    have hexp_lt : Real.exp (lam * x / 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [mul_neg_of_neg_of_pos hlam hx])
    exact (abs_testSolComplex_le lam gam x).trans_lt (by linarith)

/-- Non-strict continuous stability bound on `[0, ∞)` in the closed third quadrant
`λ ≤ 0 ∧ γ ≤ 0`. -/
theorem abs_testSol_le_two_of_nonpos {lam gam : ℝ} (hlam : lam ≤ 0) (hgam : gam ≤ 0)
    {x : ℝ} (hx : 0 ≤ x) : |testSol lam gam x| ≤ 2 := by
  by_cases hΔ : 0 ≤ testDiscriminant lam gam
  · have hm2 := charRootPlus_nonpos_of_nonpos_of_nonpos hlam hgam
    have hm1 := le_trans (charRootMinus_le_charRootPlus lam gam) hm2
    have hexp1 : Real.exp (charRootMinus lam gam * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hm1 hx)
    have hexp2 : Real.exp (charRootPlus lam gam * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hm2 hx)
    rw [abs_of_pos (testSol_pos_of_nonneg_discriminant hΔ x),
      testSol_eq_testSolReal_of_nonneg hΔ, testSolReal_def]
    linarith
  · rw [testSol_eq_testSolComplex_of_neg (lt_of_not_ge hΔ)]
    have hexp_le : Real.exp (lam * x / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_nonpos_of_nonpos_of_nonneg hlam hx])
    exact (abs_testSolComplex_le lam gam x).trans (by linarith)

private theorem exists_gt_two_of_lam_pos {lam gam : ℝ} (hlam : 0 < lam) :
    ∃ x > (0 : ℝ), 2 < testSol lam gam x := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_testSol_zero lam gam)).mono_left
    (nhdsWithin_mono 0 fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx))
  obtain ⟨x, hx_slope, hx_pos⟩ :=
    ((hslope.eventually (Ioi_mem_nhds hlam)).and self_mem_nhdsWithin).exists
  refine ⟨x, hx_pos, ?_⟩
  rw [slope_def_field, sub_zero, testSol_zero] at hx_slope
  linarith [(div_pos_iff_of_pos_right hx_pos).mp hx_slope]

private theorem exists_gt_two_of_gam_pos {lam gam : ℝ} (hgam : 0 < gam) :
    ∃ x > (0 : ℝ), 2 < testSol lam gam x := by
  have hΔ := testDiscriminant_pos_of_gam_pos (lam := lam) hgam
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (charRootPlus_pos_of_gam_pos (lam := lam) hgam))
  obtain ⟨x, hx_gt, hx_pos⟩ :=
    ((hlim.eventually_gt_atTop 2).and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨x, hx_pos, ?_⟩
  rw [testSol_eq_testSolReal_of_nonneg hΔ.le, testSolReal_def]
  change 2 < Real.exp (charRootPlus lam gam * x) at hx_gt
  linarith [Real.exp_pos (charRootMinus lam gam * x)]

/-- Exact characterization of the strict stability bound `|y(x)| < 2` for all `x > 0`. -/
theorem abs_testSol_lt_two_iff (lam gam : ℝ) :
    (∀ x > (0 : ℝ), |testSol lam gam x| < 2) ↔ lam < 0 ∧ gam ≤ 0 := by
  refine ⟨fun h => ?_, fun h _ hx => abs_testSol_lt_two_of_neg_of_nonpos h.1 h.2 hx⟩
  by_contra hnot
  rcases lt_trichotomy lam 0 with hlam | rfl | hlam
  · have hgam : 0 < gam := by by_contra hle; exact hnot ⟨hlam, le_of_not_gt hle⟩
    obtain ⟨x, hx_pos, hx_gt⟩ := exists_gt_two_of_gam_pos (lam := lam) hgam
    linarith [h x hx_pos, le_abs_self (testSol lam gam x)]
  · rcases lt_trichotomy gam 0 with hgam | rfl | hgam
    · have hsqrt : 0 < Real.sqrt (-gam) := Real.sqrt_pos.mpr (neg_pos.mpr hgam)
      have hlt := h (2 * Real.pi / Real.sqrt (-gam)) (by positivity)
      rw [testSol_lam_zero_of_gam_neg hgam, mul_div_cancel₀ _ hsqrt.ne'] at hlt
      simp [Real.cos_two_pi] at hlt
    · have hlt := h 1 zero_lt_one; rw [testSol_zero_zero] at hlt; norm_num at hlt
    · obtain ⟨x, hx_pos, hx_gt⟩ := exists_gt_two_of_gam_pos (lam := 0) hgam
      linarith [h x hx_pos, le_abs_self (testSol 0 gam x)]
  · obtain ⟨x, hx_pos, hx_gt⟩ := exists_gt_two_of_lam_pos (gam := gam) hlam
    linarith [h x hx_pos, le_abs_self (testSol lam gam x)]

/-- Exact characterization of the non-strict bound `|y(x)| ≤ 2` for all `x ≥ 0`. -/
theorem abs_testSol_le_two_iff (lam gam : ℝ) :
    (∀ x ≥ (0 : ℝ), |testSol lam gam x| ≤ 2) ↔ lam ≤ 0 ∧ gam ≤ 0 := by
  refine ⟨fun h => ?_, fun h _ hx => abs_testSol_le_two_of_nonpos h.1 h.2 hx⟩
  by_contra hnot
  rcases lt_or_ge 0 lam with hlam | hlam
  · obtain ⟨x, hx_pos, hx_gt⟩ := exists_gt_two_of_lam_pos (gam := gam) hlam
    linarith [h x hx_pos.le, le_abs_self (testSol lam gam x)]
  · have hgam : 0 < gam := by push Not at hnot; exact hnot hlam
    obtain ⟨x, hx_pos, hx_gt⟩ := exists_gt_two_of_gam_pos (lam := lam) hgam
    linarith [h x hx_pos.le, le_abs_self (testSol lam gam x)]

/-! ### Monotonicity, oscillatory amplitude growth, and unboundedness -/

/-- Whenever `λ < 0`, `testSol lam gam` initially decreases at `0` and fails to be monotone
increasing on `[0, ∞)` (even if `γ > 0`). -/
theorem not_monotoneOn_testSol_of_lam_neg {lam : ℝ} (hlam : lam < 0) (gam : ℝ) :
    ¬ MonotoneOn (testSol lam gam) (Set.Ici 0) := by
  intro hmono
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_testSol_zero lam gam)).mono_left
    (nhdsWithin_mono 0 fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx))
  obtain ⟨x, hx_slope, hx_pos⟩ := (hslope.eventually (Iio_mem_nhds hlam) |>.and
    self_mem_nhdsWithin).exists
  rw [slope_def_field, sub_zero, testSol_zero] at hx_slope
  have hnum : testSol lam gam x - 2 < 0 := (div_neg_iff.mp hx_slope).elim
    (fun h => absurd hx_pos h.2.not_gt) (fun h => h.1)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx_pos.le) hx_pos.le
  rw [testSol_zero] at hle; linarith

/-- Explicit counterexample with `γ = 4 > 0` (`λ = -3`): `testSol (-3) 4` is not monotone
increasing on `[0, ∞)` since `y'(0) = -3 < 0`. -/
theorem not_monotoneOn_testSol_neg_three_four : ¬ MonotoneOn (testSol (-3) 4) (Set.Ici 0) :=
  not_monotoneOn_testSol_of_lam_neg (by norm_num) 4

/-- Explicit counterexample with `γ = 2 > 0` (`λ = -3`): `testSol (-3) 2` is not monotone
increasing on `[0, ∞)` since `y'(0) = -3 < 0`. -/
theorem not_monotoneOn_testSol_neg_three_two : ¬ MonotoneOn (testSol (-3) 2) (Set.Ici 0) :=
  not_monotoneOn_testSol_of_lam_neg (by norm_num) 2

/-- Whenever `λ² + 4γ < 0`, `testSol lam gam` changes sign and is not monotone increasing on
`[0, ∞)` (even if `λ > 0`). -/
theorem not_monotoneOn_testSol_of_discriminant_neg {lam gam : ℝ}
    (hΔ : testDiscriminant lam gam < 0) : ¬ MonotoneOn (testSol lam gam) (Set.Ici 0) := by
  intro hmono
  set ω : ℝ := Real.sqrt |testDiscriminant lam gam| / 2
  have hω : 0 < ω := div_pos (Real.sqrt_pos.mpr (abs_pos.mpr hΔ.ne)) (by norm_num)
  have hx_pos : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx_pos.le) hx_pos.le
  rw [testSol_zero, testSol_eq_testSolComplex_of_neg hΔ, testSolComplex_def] at hle
  change 2 ≤ 2 * Real.exp (lam * (Real.pi / ω) / 2) * Real.cos (ω * (Real.pi / ω)) at hle
  rw [mul_div_cancel₀ _ hω.ne', Real.cos_pi, mul_neg_one] at hle
  linarith [Real.exp_pos (lam * (Real.pi / ω) / 2)]

/-- Explicit counterexample with `λ = 2 > 0` (`γ = -2`, `λ² + 4γ = -4 < 0`): `testSol 2 (-2)` is
not monotone increasing on `[0, ∞)`. -/
theorem not_monotoneOn_testSol_two_neg_two : ¬ MonotoneOn (testSol 2 (-2)) (Set.Ici 0) :=
  not_monotoneOn_testSol_of_discriminant_neg (by norm_num [testDiscriminant_def])

/-- Sharp sufficient condition for strict monotonicity on `[0, ∞)`: `0 ≤ λ² + 4γ`, `0 ≤ λ`, and
`λ > 0 ∨ γ > 0`. -/
theorem strictMonoOn_testSol_of_nonneg {lam gam : ℝ} (hΔ : 0 ≤ testDiscriminant lam gam)
    (hlam : 0 ≤ lam) (hpos : 0 < lam ∨ 0 < gam) :
    StrictMonoOn (testSol lam gam) (Set.Ici 0) := by
  rw [show testSol lam gam = testSolReal lam gam from funext (testSol_eq_testSolReal_of_nonneg hΔ)]
  have hm2 : 0 < charRootPlus lam gam :=
    charRootPlus_pos_of_nonneg_of_pos (hpos.elim (fun h => Or.inl ⟨h, hΔ⟩) Or.inr)
  have hsum := charRootMinus_add_charRootPlus lam gam
  have hprod := charRootMinus_mul_charRootPlus hΔ
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (continuous_testSolReal lam gam).continuousOn
    (f' := fun x => charRootMinus lam gam * Real.exp (charRootMinus lam gam * x) +
      charRootPlus lam gam * Real.exp (charRootPlus lam gam * x)) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_testSolReal lam gam x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    rcases le_or_gt gam 0 with hgam | hgam
    · have hm1 : 0 ≤ charRootMinus lam gam :=
        nonneg_of_mul_nonneg_left (by linarith) hm2
      have h1 : 0 ≤ charRootMinus lam gam * Real.exp (charRootMinus lam gam * x) :=
        mul_nonneg hm1 (Real.exp_pos _).le
      have h2 : 0 < charRootPlus lam gam * Real.exp (charRootPlus lam gam * x) :=
        mul_pos hm2 (Real.exp_pos _)
      linarith
    · have hm1_lt : charRootMinus lam gam < charRootPlus lam gam := by
        linarith [charRootMinus_neg_of_gam_pos (lam := lam) hgam]
      have hexp_lt : Real.exp (charRootMinus lam gam * x) < Real.exp (charRootPlus lam gam * x) :=
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hm1_lt hx_pos)
      have hmul_lt := mul_lt_mul_of_pos_left hexp_lt hm2
      have hlow : 0 ≤ (charRootMinus lam gam + charRootPlus lam gam) *
          Real.exp (charRootMinus lam gam * x) := by
        rw [hsum]; exact mul_nonneg hlam (Real.exp_pos _).le
      linarith

/-- Exact characterization of strict monotonicity of `testSol lam gam` on `[0, ∞)`. -/
theorem strictMonoOn_testSol_iff (lam gam : ℝ) :
    StrictMonoOn (testSol lam gam) (Set.Ici 0) ↔
      0 ≤ testDiscriminant lam gam ∧ 0 ≤ lam ∧ (0 < lam ∨ 0 < gam) := by
  refine ⟨fun h => ?_, fun h => strictMonoOn_testSol_of_nonneg h.1 h.2.1 h.2.2⟩
  have hΔ : 0 ≤ testDiscriminant lam gam := by
    by_contra hnot
    exact not_monotoneOn_testSol_of_discriminant_neg (lt_of_not_ge hnot) h.monotoneOn
  have hlam : 0 ≤ lam := by
    by_contra hnot; exact not_monotoneOn_testSol_of_lam_neg (lt_of_not_ge hnot) gam h.monotoneOn
  refine ⟨hΔ, hlam, ?_⟩
  by_contra hnot; push Not at hnot
  have hlam0 : lam = 0 := le_antisymm hnot.1 hlam
  have hgam0 : gam = 0 := by rw [testDiscriminant_def, hlam0] at hΔ; linarith [hnot.2]
  have hlt := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  rw [hlam0, hgam0, testSol_zero, testSol_zero_zero] at hlt; exact lt_irrefl 2 hlt

/-- Exact characterization of monotonicity of `testSol lam gam` on `[0, ∞)`. -/
theorem monotoneOn_testSol_iff (lam gam : ℝ) :
    MonotoneOn (testSol lam gam) (Set.Ici 0) ↔
      0 ≤ testDiscriminant lam gam ∧ 0 ≤ lam := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hΔ : 0 ≤ testDiscriminant lam gam := by
      by_contra hnot; exact not_monotoneOn_testSol_of_discriminant_neg (lt_of_not_ge hnot) h
    have hlam : 0 ≤ lam := by
      by_contra hnot; exact not_monotoneOn_testSol_of_lam_neg (lt_of_not_ge hnot) gam h
    exact ⟨hΔ, hlam⟩
  · by_cases hpos : 0 < lam ∨ 0 < gam
    · exact (strictMonoOn_testSol_of_nonneg h.1 h.2 hpos).monotoneOn
    · push Not at hpos
      have hlam0 : lam = 0 := le_antisymm hpos.1 h.2
      have hgam0 : gam = 0 := by
        have hΔ := h.1; rw [testDiscriminant_def, hlam0] at hΔ; linarith [hpos.2]
      rw [hlam0, hgam0]; intro x _ y _ _; simp [testSol_zero_zero]

/-- When `λ > 0`, the oscillatory amplitude envelope `x ↦ 2 exp(λ x / 2)` is strictly increasing. -/
theorem strictMono_oscillatoryAmplitude_of_lam_pos {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (fun x ↦ 2 * Real.exp (lam * x / 2)) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hlam) (by norm_num)))
    (by norm_num)

/-- When `λ > 0`, the oscillatory amplitude envelope `x ↦ 2 exp(λ x / 2)` tends to `+∞` as
`x → +∞`. -/
theorem tendsto_oscillatoryAmplitude_atTop_of_lam_pos {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x ↦ 2 * Real.exp (lam * x / 2)) atTop atTop :=
  (Real.tendsto_exp_atTop.comp
    ((tendsto_id.const_mul_atTop hlam).atTop_div_const (by norm_num))).const_mul_atTop
    (by norm_num)

/-- In the real-root regime `0 ≤ λ² + 4γ` with `λ > 0 ∨ γ > 0`, `testSol lam gam x → +∞` as
`x → +∞`. -/
theorem tendsto_testSol_atTop_of_nonneg {lam gam : ℝ} (hΔ : 0 ≤ testDiscriminant lam gam)
    (hpos : 0 < lam ∨ 0 < gam) : Tendsto (testSol lam gam) atTop atTop := by
  have hm2 := charRootPlus_pos_of_nonneg_of_pos (hpos.elim (fun h => Or.inl ⟨h, hΔ⟩) Or.inr)
  have hlim := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hm2)
  refine tendsto_atTop_mono (fun x => ?_) hlim
  rw [testSol_eq_testSolReal_of_nonneg hΔ, testSolReal_def]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Exact characterization of `|testSol lam gam x| → ∞` as `x → ∞`. -/
theorem tendsto_abs_testSol_atTop_iff (lam gam : ℝ) :
    Tendsto (fun x => |testSol lam gam x|) atTop atTop ↔
      0 ≤ testDiscriminant lam gam ∧ (0 < lam ∨ 0 < gam) := by
  refine ⟨fun h => ?_, fun h => tendsto_atTop_mono (fun x => le_abs_self _)
    (tendsto_testSol_atTop_of_nonneg h.1 h.2)⟩
  have hΔ : 0 ≤ testDiscriminant lam gam := by
    by_contra hnot
    have hΔneg := lt_of_not_ge hnot
    set ω : ℝ := Real.sqrt |testDiscriminant lam gam| / 2
    have hω : 0 < ω := div_pos (Real.sqrt_pos.mpr (abs_pos.mpr hΔneg.ne)) (by norm_num)
    let xseq : ℕ → ℝ := fun k => (Real.pi / 2 + (k : ℝ) * (2 * Real.pi)) / ω
    have hx_tend : Tendsto xseq atTop atTop :=
      (tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))).atTop_div_const hω
    have hcomp : Tendsto (fun k => |testSol lam gam (xseq k)|) atTop atTop := h.comp hx_tend
    have hzero : (fun k : ℕ => |testSol lam gam (xseq k)|) = fun _ => (0 : ℝ) := by
      funext k; rw [testSol_eq_testSolComplex_of_neg hΔneg, testSolComplex_def]
      change |2 * Real.exp (lam * xseq k / 2) * Real.cos (ω * xseq k)| = 0
      rw [mul_div_cancel₀ _ hω.ne', Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]; simp
    rw [hzero] at hcomp
    obtain ⟨k, hk⟩ := (hcomp.eventually_ge_atTop (1 : ℝ)).exists; linarith
  refine ⟨hΔ, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨k, hk⟩ := ((h.eventually_gt_atTop (2 : ℝ)).and (eventually_ge_atTop (0 : ℝ))).exists
  linarith [abs_testSol_le_two_of_nonpos hnot.1 hnot.2 hk.2, hk.1]

/-- In the complex-root regime `λ² + 4γ < 0`, `|testSol lam gam x|` never tends to `+∞` (even
when `λ > 0`), because `testSol` vanishes along an unbounded sequence. -/
theorem not_tendsto_abs_testSol_atTop_of_discriminant_neg {lam gam : ℝ}
    (hΔ : testDiscriminant lam gam < 0) :
    ¬ Tendsto (fun x => |testSol lam gam x|) atTop atTop := by
  rw [tendsto_abs_testSol_atTop_iff]
  exact fun h => hΔ.not_ge h.1

/-- Explicit counterexample with `λ = 2 > 0` (`γ = -2`, `λ² + 4γ = -4 < 0`): `|testSol 2 (-2) x|`
does not tend to `+∞`. -/
theorem not_tendsto_abs_testSol_atTop_two_neg_two :
    ¬ Tendsto (fun x => |testSol 2 (-2) x|) atTop atTop :=
  not_tendsto_abs_testSol_atTop_of_discriminant_neg (by norm_num [testDiscriminant_def])

/-- When `λ² + 4γ < 0` and `λ > 0`, `testSol lam gam` is unbounded above along the peak sequence
`2 k π / ω`, achieving arbitrarily large positive values for arbitrarily large `x`. -/
theorem unbounded_testSol_of_discriminant_neg_of_lam_pos {lam gam : ℝ}
    (hΔ : testDiscriminant lam gam < 0) (hlam : 0 < lam) :
    ∀ M X : ℝ, ∃ x ≥ X, M < testSol lam gam x := by
  intro M X
  set ω : ℝ := Real.sqrt |testDiscriminant lam gam| / 2
  have hω : 0 < ω := div_pos (Real.sqrt_pos.mpr (abs_pos.mpr hΔ.ne)) (by norm_num)
  let xseq : ℕ → ℝ := fun k => (k : ℝ) * (2 * Real.pi) / ω
  have hx_tend : Tendsto xseq atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_div_const hω
  have hamp : Tendsto (fun k : ℕ => 2 * Real.exp (lam * xseq k / 2)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      ((hx_tend.const_mul_atTop hlam).atTop_div_const (by norm_num))).const_mul_atTop
      (by norm_num)
  obtain ⟨k, hk⟩ := ((hx_tend.eventually_ge_atTop X).and (hamp.eventually_gt_atTop M)).exists
  refine ⟨xseq k, hk.1, ?_⟩
  rw [testSol_eq_testSolComplex_of_neg hΔ, testSolComplex_def]
  change M < 2 * Real.exp (lam * xseq k / 2) * Real.cos (ω * xseq k)
  rw [mul_div_cancel₀ _ hω.ne', Real.cos_nat_mul_two_pi, mul_one]; exact hk.2

/-- When `λ² + 4γ < 0` and `λ > 0`, `|testSol lam gam x|` is unbounded above on `ℝ`. -/
theorem not_bddAbove_abs_testSol_of_discriminant_neg_of_lam_pos {lam gam : ℝ}
    (hΔ : testDiscriminant lam gam < 0) (hlam : 0 < lam) :
    ¬ BddAbove (Set.range (fun x => |testSol lam gam x|)) := by
  rintro ⟨B, hB⟩
  obtain ⟨x, _, hx⟩ := unbounded_testSol_of_discriminant_neg_of_lam_pos hΔ hlam B 0
  linarith [hB ⟨x, rfl⟩, le_abs_self (testSol lam gam x)]

/-! ### Asymptotic decay characterization and boundary cases -/

/-- In the open third quadrant `λ < 0 ∧ γ < 0`, `testSol lam gam x → 0` as `x → ∞`. -/
theorem tendsto_testSol_zero_of_neg_of_neg {lam gam : ℝ} (hlam : lam < 0) (hgam : gam < 0) :
    Tendsto (testSol lam gam) atTop (nhds 0) := by
  by_cases hΔ : 0 ≤ testDiscriminant lam gam
  · rw [show testSol lam gam = testSolReal lam gam from
      funext (testSol_eq_testSolReal_of_nonneg hΔ)]
    have h1 : Tendsto (fun x => Real.exp (charRootMinus lam gam * x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (charRootMinus_neg_of_lam_neg hlam))
    have h2 : Tendsto (fun x => Real.exp (charRootPlus lam gam * x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (charRootPlus_neg_of_neg_of_neg hlam hgam))
    rw [show testSolReal lam gam = fun x =>
      Real.exp (charRootMinus lam gam * x) + Real.exp (charRootPlus lam gam * x) from
      funext (testSolReal_def lam gam)]
    simpa only [add_zero] using h1.add h2
  · rw [show testSol lam gam = testSolComplex lam gam from
      funext (testSol_eq_testSolComplex_of_neg (lt_of_not_ge hΔ))]
    have hexp : Tendsto (fun x => 2 * Real.exp (lam * x / 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x => Real.exp (lam / 2 * x)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa [mul_div_assoc', mul_comm, mul_assoc] using (tendsto_const_nhds (x := (2 : ℝ))).mul h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hexp.neg) hexp
      (fun x => ?_) (fun x => ?_)
    · rw [testSolComplex_def]
      have hcos := Real.neg_one_le_cos (Real.sqrt |testDiscriminant lam gam| / 2 * x)
      linarith [mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2 * Real.exp (lam * x / 2) by positivity)]
    · rw [testSolComplex_def]
      have hcos := Real.cos_le_one (Real.sqrt |testDiscriminant lam gam| / 2 * x)
      linarith [mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2 * Real.exp (lam * x / 2) by positivity)]

/-- In the open third quadrant `λ < 0 ∧ γ < 0`, `|testSol lam gam x| → 0` as `x → ∞`. -/
theorem tendsto_abs_testSol_zero_of_neg_of_neg {lam gam : ℝ} (hlam : lam < 0) (hgam : gam < 0) :
    Tendsto (fun x => |testSol lam gam x|) atTop (nhds 0) := by
  simpa using (tendsto_testSol_zero_of_neg_of_neg hlam hgam).abs

/-- On the negative `λ`-axis (`λ < 0, γ = 0`), `testSol lam 0 x → 1` as `x → ∞`. -/
theorem tendsto_testSol_gam_zero {lam : ℝ} (hlam : lam < 0) :
    Tendsto (testSol lam 0) atTop (nhds 1) := by
  rw [show testSol lam 0 = fun x => Real.exp (lam * x) + 1 from funext (testSol_gam_zero lam)]
  have hexp : Tendsto (fun x => Real.exp (lam * x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlam)
  simpa using hexp.add tendsto_const_nhds

/-- On the negative `λ`-axis (`λ < 0, γ = 0`), `|testSol lam 0 x|` converges to `1`, not `0`. -/
theorem not_tendsto_abs_testSol_zero_of_gam_zero {lam : ℝ} (hlam : lam < 0) :
    ¬ Tendsto (fun x => |testSol lam 0 x|) atTop (nhds 0) := by
  intro h0
  have h1 : Tendsto (fun x => |testSol lam 0 x|) atTop (nhds 1) := by
    simpa using (tendsto_testSol_gam_zero hlam).abs
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0; norm_num at heq

/-- Explicit boundary counterexample `(λ, γ) = (-1, 0)`: `|testSol (-1) 0 x| → 1 ≠ 0`. -/
theorem not_tendsto_abs_testSol_zero_neg_one_zero :
    ¬ Tendsto (fun x => |testSol (-1) 0 x|) atTop (nhds 0) :=
  not_tendsto_abs_testSol_zero_of_gam_zero (by norm_num)

/-- On the negative `γ`-axis (`λ = 0, γ < 0`), `|testSol 0 gam x|` oscillates with constant
amplitude `2` and does not converge to `0`. -/
theorem not_tendsto_abs_testSol_zero_of_lam_zero {gam : ℝ} (hgam : gam < 0) :
    ¬ Tendsto (fun x => |testSol 0 gam x|) atTop (nhds 0) := by
  intro h0
  have hsqrt : 0 < Real.sqrt (-gam) := Real.sqrt_pos.mpr (neg_pos.mpr hgam)
  let xseq : ℕ → ℝ := fun k => (k : ℝ) * (2 * Real.pi) / Real.sqrt (-gam)
  have hx_tend : Tendsto xseq atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_div_const hsqrt
  have hcomp : Tendsto (fun k => |testSol 0 gam (xseq k)|) atTop (nhds 0) := h0.comp hx_tend
  have hconst : (fun k : ℕ => |testSol 0 gam (xseq k)|) = fun _ => (2 : ℝ) := by
    funext k
    rw [testSol_lam_zero_of_gam_neg hgam, mul_div_cancel₀ _ hsqrt.ne', Real.cos_nat_mul_two_pi]
    norm_num
  rw [hconst] at hcomp
  have heq : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hcomp; norm_num at heq

/-- Explicit boundary counterexample `(λ, γ) = (0, -1)`: `|testSol 0 (-1) x|` does not converge
to `0`. -/
theorem not_tendsto_abs_testSol_zero_zero_neg_one :
    ¬ Tendsto (fun x => |testSol 0 (-1) x|) atTop (nhds 0) :=
  not_tendsto_abs_testSol_zero_of_lam_zero (by norm_num)

/-- At the origin `(λ, γ) = (0, 0)`, `testSol 0 0 x ≡ 2` does not converge to `0`. -/
theorem not_tendsto_abs_testSol_zero_zero_zero :
    ¬ Tendsto (fun x => |testSol 0 0 x|) atTop (nhds 0) := by
  intro h0
  have hconst : (fun x : ℝ => |testSol 0 0 x|) = fun _ => (2 : ℝ) :=
    funext fun _ => by rw [testSol_zero_zero]; norm_num
  rw [hconst] at h0
  have heq : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0; norm_num at heq

/-- Exact equivalence for asymptotic decay `|testSol lam gam x| → 0`: holds if and only if
`λ < 0 ∧ γ < 0` (the open third quadrant). -/
theorem tendsto_abs_testSol_zero_iff (lam gam : ℝ) :
    Tendsto (fun x => |testSol lam gam x|) atTop (nhds 0) ↔ lam < 0 ∧ gam < 0 := by
  refine ⟨fun h => ?_, fun h => tendsto_abs_testSol_zero_of_neg_of_neg h.1 h.2⟩
  have hle : lam ≤ 0 ∧ gam ≤ 0 := by
    by_contra hnot
    rcases lt_or_ge 0 lam with hlam | hlam
    · by_cases hΔ : 0 ≤ testDiscriminant lam gam
      · have htop := (tendsto_abs_testSol_atTop_iff lam gam).mpr ⟨hΔ, Or.inl hlam⟩
        obtain ⟨x, hx1, hx2⟩ := ((htop.eventually_gt_atTop 1).and
          (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
        linarith
      · obtain ⟨N, hN⟩ := eventually_atTop.mp
          (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
        obtain ⟨x', hxN, hx'⟩ :=
          unbounded_testSol_of_discriminant_neg_of_lam_pos (lt_of_not_ge hΔ) hlam 1 N
        have hx'lt : |testSol lam gam x'| < 1 := hN x' hxN
        linarith [le_abs_self (testSol lam gam x')]
    · have hgam : 0 < gam := by push Not at hnot; exact hnot hlam
      have htop := (tendsto_abs_testSol_atTop_iff lam gam).mpr
        ⟨(testDiscriminant_pos_of_gam_pos hgam).le, Or.inr hgam⟩
      obtain ⟨x, hx1, hx2⟩ := ((htop.eventually_gt_atTop 1).and
        (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
      linarith
  rcases lt_or_eq_of_le hle.1 with hlam_lt | rfl
  · rcases lt_or_eq_of_le hle.2 with hgam_lt | rfl
    · exact ⟨hlam_lt, hgam_lt⟩
    · exact absurd h (not_tendsto_abs_testSol_zero_of_gam_zero hlam_lt)
  · rcases lt_or_eq_of_le hle.2 with hgam_lt | rfl
    · exact absurd h (not_tendsto_abs_testSol_zero_of_lam_zero hgam_lt)
    · exact absurd h not_tendsto_abs_testSol_zero_zero_zero

/-- Exact equivalence for asymptotic decay `testSol lam gam x → 0`: holds if and only if
`λ < 0 ∧ γ < 0`. -/
theorem tendsto_testSol_zero_iff (lam gam : ℝ) :
    Tendsto (testSol lam gam) atTop (nhds 0) ↔ lam < 0 ∧ gam < 0 :=
  (tendsto_zero_iff_abs_tendsto_zero (f := testSol lam gam)).trans
    (tendsto_abs_testSol_zero_iff lam gam)

end Papers.arxiv_2306_12600
