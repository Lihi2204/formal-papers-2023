module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.DualCertificate

import PaperLib.Probability.Moments.Cantelli
import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Paley-Zygmund Counterexample to the Literal Linear-in-$\Delta$ Dual Certificate Bound

Fourth-moment Paley-Zygmund and Rosenthal anti-concentration refutation showing that the literal
linear-in-`\Delta` sample complexity (`m ≥ C Δ⁻¹ n`) and tail exponent (`5 exp (-c₀ m Δ)`) stated in
Section 4.2 and Lemma 4 of `arXiv:2311.13219v1` fail for `dualCertMatrix` at
`n = 1, S = ∅, u₀ = ![1]` for every positive pair `C, c₀ > 0`.

## Main declarations

* `Papers.arxiv_2311_13219.lemma4_literal_linear_delta_counterexample`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Lemma 4 (`Adversarial_PhaseLift.tex:744-758`)
and Section 4.2 (`Adversarial_PhaseLift.tex:852-942`) of `arXiv:2311.13219v1`.

## Formalization Notes

In `arXiv:2311.13219v1` Section 4.2 (lines 853–862 and 890–942) and Lemma 4,
the authors prove `‖Y_T‖_F² ≤ 2 Δ / 3` under `m ≥ C Δ⁻¹ n` with failure probability `5 e^{-c m Δ}`
and then drop the square root without replacing `Δ` by `Δ²`. For `n = 1, S = ∅`,
`‖Y_T‖_F = |u₀ᵀ Y u₀| = |m⁻¹ ∑ᵢ g(a_{i,0})|` is a normalized sum of `m` i.i.d. centered
finite-fourth-moment random variables of strictly positive variance `≥ 1 / 100`. Taking
`m = k⁴` and `Δ = 1 / (40 k²)` satisfies both `C Δ⁻¹ ≤ m` and `C Δ⁻¹ max 1 (log Δ⁻¹) ≤ m`, yet
Paley-Zygmund anti-concentration bounds `ℙ(‖Y_T‖_F ≤ Δ) ≤ 1 - p_min < 1 - 5 e^{-c₀ m Δ}` for
sufficiently large `k`.
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Real Set
open PaperLib.ProbabilityTheory (integral_sum_pow_two_mul_le rosenthalEvenConst_def)
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2311_13219

private lemma p_lit_g_sq_integral_ge :
    let g : ℝ → ℝ := fun x ↦ beta0 * x ^ 2 - x ^ 4 * (Set.Icc (-3 : ℝ) 3).indicator 1 x
    (1 / 100 : ℝ) ≤ ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1) := by
  intro g
  have hpdf_ge : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, (1 / 6 : ℝ) ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    have hsqrt_lt3 : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
    have hexp_ge : (1 / 2 : ℝ) ≤ rexp (-x ^ 2 / 2) := by
      have hexp_half : rexp (1 / 2) < 2 := by
        have h1 := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          (n := 4) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        linarith
      have hle : rexp (x ^ 2 / 2) ≤ 2 :=
        (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2] : x ^ 2 / 2 ≤ 1 / 2)).trans hexp_half.le
      rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg, ← one_div]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
    rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    calc (1 / 6 : ℝ) = 3⁻¹ * (1 / 2) := by norm_num
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * rexp (-x ^ 2 / 2) :=
          mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt3.le) hexp_ge
            (by norm_num) (by positivity)
  have hg_ge : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, (9 / 64 : ℝ) ≤ (g x) ^ 2 := fun x hx ↦ by
    obtain ⟨hβ_lo, _⟩ := beta0_bounds
    have hx3 : x ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hgx : (3 / 8 : ℝ) ≤ g x := by
      dsimp [g]; rw [Set.indicator_of_mem hx3, Pi.one_apply, mul_one]
      have hx2_lo : (1 / 4 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1]
      have hx2_hi : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      calc (3 / 8 : ℝ) = (1 / 4) * (3 / 2) := by norm_num
        _ ≤ x ^ 2 * (beta0 - x ^ 2) :=
            mul_le_mul hx2_lo (by linarith) (by norm_num) (sq_nonneg x)
        _ = beta0 * x ^ 2 - x ^ 4 := by ring
    exact (by norm_num : (9 / 64 : ℝ) = (3 / 8) ^ 2).trans_le
      (pow_le_pow_left₀ (by norm_num) hgx 2)
  have hint_g2 : Integrable (fun x : ℝ ↦ (g x) ^ 2) (gaussianReal 0 1) := by
    refine ((TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul 49).mono
      ((((continuous_pow 2).measurable.const_mul beta0).sub ((continuous_pow 4).measurable.mul
        (measurable_const.indicator measurableSet_Icc))).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have h1 : |beta0 - x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x| ≤ 7 := by
      obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
      by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, abs_le]
        have hx2 : x ^ 2 ≤ 9 := by nlinarith [hx.1, hx.2]
        constructor <;> linarith [sq_nonneg x]
      · rw [Set.indicator_of_notMem hx, mul_zero, sub_zero, abs_le]; constructor <;> linarith
    have hgx_sq : (g x) ^ 2 ≤ 49 * x ^ 4 := by
      have hfac : g x = x ^ 2 * (beta0 - x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) := by
        dsimp [g]; ring
      rw [hfac, mul_pow, show (x ^ 2) ^ 2 = x ^ 4 by ring, show (49 : ℝ) = 7 ^ 2 by norm_num,
        mul_comm (7 ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2) (by positivity)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]; exact hgx_sq
  have hsub_int : ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1) ≥
      ∫ x in Set.Icc (1 / 2 : ℝ) 1, (3 / 128 : ℝ) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul]
    have hpt : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1,
        (3 / 128 : ℝ) ≤ gaussianPDFReal 0 1 x * (g x) ^ 2 := fun x hx ↦
      (by norm_num : (3 / 128 : ℝ) = (1 / 6) * (9 / 64)).trans_le
        (mul_le_mul (hpdf_ge x hx) (hg_ge x hx) (by norm_num) (gaussianPDFReal_nonneg _ _ _))
    have hi_lebesgue : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (g x) ^ 2) := by
      have hwd := hint_g2
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hwd
      exact hwd.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [toReal_gaussianPDF, mul_comm])
    refine (setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
      hi_lebesgue.integrableOn measurableSet_Icc hpt).trans ?_
    exact setIntegral_le_integral hi_lebesgue (Eventually.of_forall fun x ↦
      mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc] at hsub_int
  norm_num at hsub_int; linarith

/-- **Paley-Zygmund counterexample to the literal linear-in-`Δ` dual-certificate bound**:
at `n = 1, S = ∅, u₀ = ![1]`, for every `C > 0` and `c₀ > 0` there exist `m ≥ 1` and `Δ ∈ (0, 1]`
satisfying both `C * Δ⁻¹ * 1 ≤ m` and `C * Δ⁻¹ * max 1 (log (Δ⁻¹)) * 1 ≤ m` such that
`ℙ(‖projTangent u₀ (dualCertMatrix a ∅ ε u₀)‖_F ≤ Δ) < 1 - 5 * exp (-c₀ * m * Δ)`. -/
theorem lemma4_literal_linear_delta_counterexample :
    ∀ C c₀ : ℝ, 0 < C → 0 < c₀ →
      ∃ (m : ℕ) (Δ : ℝ), 1 ≤ m ∧ Δ ∈ Ioc (0 : ℝ) 1 ∧
        C * Δ⁻¹ * (1 : ℝ) ≤ (m : ℝ) ∧
        C * Δ⁻¹ * max 1 (Real.log (Δ⁻¹)) * (1 : ℝ) ≤ (m : ℝ) ∧
        (phaseLiftJointMeasure m 1).real
          {p | frobeniusNorm (projTangent (fun _ : Fin 1 ↦ 1)
            (dualCertMatrix p.1 ∅ p.2 (fun _ : Fin 1 ↦ 1))) ≤ Δ} <
          1 - 5 * rexp (-c₀ * (m : ℝ) * Δ) := by
  intro C c₀ hC hc₀
  let u₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hu₀ : dotProduct u₀ u₀ = 1 := by simp [u₀, dotProduct]
  let g : ℝ → ℝ := fun x ↦ beta0 * x ^ 2 - x ^ 4 * (Set.Icc (-3 : ℝ) 3).indicator 1 x
  have hg_bound : ∀ x : ℝ, |g x| ≤ 7 * x ^ 2 := fun x ↦ by
    obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
    have h1 : |beta0 - x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x| ≤ 7 := by
      by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, abs_le]
        have hx2 : x ^ 2 ≤ 9 := by nlinarith [hx.1, hx.2]
        constructor <;> linarith [sq_nonneg x]
      · rw [Set.indicator_of_notMem hx, mul_zero, sub_zero, abs_le]; constructor <;> linarith
    rw [show g x = x ^ 2 * (beta0 - x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) by dsimp [g]; ring,
      abs_mul, abs_of_nonneg (sq_nonneg x), mul_comm 7]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
  have hg_meas : Measurable g :=
    ((continuous_pow 2).measurable.const_mul beta0).sub
      ((continuous_pow 4).measurable.mul (measurable_const.indicator measurableSet_Icc))
  let p_min : ℝ := (9 / 16 : ℝ) * (1 / 100 : ℝ) ^ 2 / (256 * ((147 : ℝ) ^ 2 + 252105))
  have hp_min : 0 < p_min := by dsimp [p_min]; positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max (640 * C) (max 1 (40 / c₀ * (1 / p_min * 5))))
  let k : ℕ := max 1 k₀
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (le_max_left 1 k₀)
  have hk_gt : max (640 * C) (max 1 (40 / c₀ * (1 / p_min * 5))) < (k : ℝ) :=
    hk₀.trans_le (Nat.cast_le.mpr (le_max_right 1 k₀))
  let m : ℕ := k ^ 4
  let Δ : ℝ := 1 / (40 * (k : ℝ) ^ 2)
  have hm_ge1 : 1 ≤ m := Nat.one_le_pow 4 k (le_max_left 1 k₀)
  have hΔ_mem : Δ ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by dsimp [Δ]; positivity, ?_⟩
    dsimp [Δ]; rw [div_le_one (by positivity)]; nlinarith [hk1]
  have hΔ_inv : Δ⁻¹ = 40 * (k : ℝ) ^ 2 := by dsimp [Δ]; rw [one_div, inv_inv]
  have hk_log : max 1 (Real.log (Δ⁻¹)) ≤ 16 * (k : ℝ) := by
    rw [hΔ_inv]; refine max_le (by linarith) ?_
    have hlog_le : Real.log (40 * (k : ℝ) ^ 2) ≤ 16 * (k : ℝ) := by
      have h1 : 40 * (k : ℝ) ^ 2 ≤ (8 * (k : ℝ)) ^ 2 := by nlinarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Nat.cast_ofNat] at h2
      have h3 : Real.log (8 * (k : ℝ)) ≤ 8 * (k : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      linarith
    exact hlog_le
  have hm_log_cond : C * Δ⁻¹ * max 1 (Real.log (Δ⁻¹)) * (1 : ℝ) ≤ (m : ℝ) := by
    have hm_eq : (m : ℝ) = (k : ℝ) ^ 4 := by dsimp [m]; push_cast; ring
    have hC640 : 640 * C ≤ (k : ℝ) := (le_max_left _ _).trans hk_gt.le
    rw [hm_eq, hΔ_inv, mul_one]
    calc C * (40 * (k : ℝ) ^ 2) * max 1 (Real.log (40 * (k : ℝ) ^ 2))
        ≤ C * (40 * (k : ℝ) ^ 2) * (16 * (k : ℝ)) := by
          gcongr; simpa [hΔ_inv] using hk_log
      _ = (640 * C) * (k : ℝ) ^ 3 := by ring
      _ ≤ (k : ℝ) * (k : ℝ) ^ 3 := by gcongr
      _ = (k : ℝ) ^ 4 := by ring
  have hm_lin_cond : C * Δ⁻¹ * (1 : ℝ) ≤ (m : ℝ) := by
    refine le_trans ?_ hm_log_cond
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (le_max_left 1 (Real.log (Δ⁻¹)))) zero_le_one
  let μ := phaseLiftJointMeasure m 1
  let Z : Fin m → (Fin m → Fin 1 → ℝ) × (Fin m → ℝ) → ℝ := fun i p ↦ g (p.1 i 0)
  have hZ_meas : ∀ i : Fin m, Measurable (Z i) := fun i ↦
    hg_meas.comp ((measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_fst))
  have hZ_indep : iIndepFun Z μ :=
    (iIndepFun_rowPair_phaseLiftJointMeasure m 1).comp (fun _ q ↦ g (q.1 0))
      (fun _ ↦ hg_meas.comp ((measurable_pi_apply 0).comp measurable_fst))
  have hZ_mp : ∀ i : Fin m, MeasurePreserving (fun p ↦ p.1 i 0) μ (gaussianReal 0 1) := fun i ↦
    ⟨(measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_fst), by
      have h1 : (fun p : (Fin m → Fin 1 → ℝ) × (Fin m → ℝ) ↦ p.1 i 0) =
          (fun q : (Fin 1 → ℝ) × ℝ ↦ q.1 0) ∘ (fun p ↦ (p.1 i, p.2 i)) := rfl
      have h2 : (fun q : (Fin 1 → ℝ) × ℝ ↦ q.1 0) = (fun x : Fin 1 → ℝ ↦ x 0) ∘ Prod.fst := rfl
      rw [h1, ← Measure.map_map (by fun_prop : Measurable fun q : (Fin 1 → ℝ) × ℝ ↦ q.1 0)
        (by fun_prop : Measurable fun p : (Fin m → Fin 1 → ℝ) × (Fin m → ℝ) ↦ (p.1 i, p.2 i)),
        map_rowPair_phaseLiftJointMeasure, h2,
        ← Measure.map_map (measurable_pi_apply 0) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, map_eval_stdGaussianVecMeasure]⟩
  have hm4_val : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hm8_val : ∫ x : ℝ, x ^ 8 ∂(gaussianReal 0 1) = 105 := by
    have h8 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 4
    simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h8
    rw [show 2 * 4 = 8 from rfl] at h8; rw [h8]; norm_num [Nat.doubleFactorial]
  have hv2_ge : (1 / 100 : ℝ) ≤ ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1) :=
    p_lit_g_sq_integral_ge
  have hg2_int : Integrable (fun x : ℝ ↦ (g x) ^ 2) (gaussianReal 0 1) :=
    ((TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul 49).mono
      (hg_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
        have h := pow_le_pow_left₀ (abs_nonneg _) (hg_bound x) 2
        rw [sq_abs, mul_pow] at h; linarith [show (x ^ 2) ^ 2 = x ^ 4 by ring])
  have hg4_int : Integrable (fun x : ℝ ↦ (g x) ^ 4) (gaussianReal 0 1) :=
    ((TauCeti.integrable_pow_gaussianReal 0 1 8).const_mul 2401).mono
      (hg_meas.pow_const 4).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        have h := pow_le_pow_left₀ (abs_nonneg _) (hg_bound x) 4
        rw [show |g x| ^ 4 = (|g x| ^ 2) ^ 2 by ring, sq_abs, mul_pow] at h
        linarith [show (x ^ 2) ^ 4 = x ^ 8 by ring])
  have hv2_le : ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1) ≤ 147 := by
    calc ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1)
        ≤ ∫ x : ℝ, 49 * x ^ 4 ∂(gaussianReal 0 1) := integral_mono hg2_int
          ((TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul 49) fun x ↦ by
            have h := pow_le_pow_left₀ (abs_nonneg _) (hg_bound x) 2
            rw [sq_abs, mul_pow] at h; linarith [show (x ^ 2) ^ 2 = x ^ 4 by ring]
      _ = 147 := by rw [integral_const_mul, hm4_val]; norm_num
  have hv4_le : ∫ x : ℝ, (g x) ^ 4 ∂(gaussianReal 0 1) ≤ 252105 := by
    calc ∫ x : ℝ, (g x) ^ 4 ∂(gaussianReal 0 1)
        ≤ ∫ x : ℝ, 2401 * x ^ 8 ∂(gaussianReal 0 1) := integral_mono hg4_int
          ((TauCeti.integrable_pow_gaussianReal 0 1 8).const_mul 2401) fun x ↦ by
            have h := pow_le_pow_left₀ (abs_nonneg _) (hg_bound x) 4
            rw [show |g x| ^ 4 = (|g x| ^ 2) ^ 2 by ring, sq_abs, mul_pow] at h
            linarith [show (x ^ 2) ^ 4 = x ^ 8 by ring]
      _ = 252105 := by rw [integral_const_mul, hm8_val]; norm_num
  have hZ_mean : ∀ i : Fin m, ∫ p, Z i p ∂μ = 0 := fun i ↦ by
    change ∫ p, g (p.1 i 0) ∂μ = 0
    rw [← integral_map (hZ_mp i).measurable.aemeasurable hg_meas.aestronglyMeasurable,
      (hZ_mp i).map_eq]
    exact centered_and_psiOrliczNorm_beta0_sq_sub_pow_four.1
  have hZ_int2 : ∀ i : Fin m, Integrable (fun p ↦ (Z i p) ^ 2) μ := fun i ↦ by
    have h1 : Integrable (fun x ↦ (g x) ^ 2) (μ.map fun p ↦ p.1 i 0) := by
      rwa [(hZ_mp i).map_eq]
    exact (integrable_map_measure h1.aestronglyMeasurable (hZ_mp i).measurable.aemeasurable).mp h1
  have hZ_int4 : ∀ i : Fin m, Integrable (fun p ↦ (Z i p) ^ 4) μ := fun i ↦ by
    have h1 : Integrable (fun x ↦ (g x) ^ 4) (μ.map fun p ↦ p.1 i 0) := by
      rwa [(hZ_mp i).map_eq]
    exact (integrable_map_measure h1.aestronglyMeasurable (hZ_mp i).measurable.aemeasurable).mp h1
  have hZ_int1 : ∀ i : Fin m, Integrable (Z i) μ := fun i ↦ by
    have h1 : Integrable g (μ.map fun p ↦ p.1 i 0) := by
      rw [(hZ_mp i).map_eq]
      exact centered_and_psiOrliczNorm_beta0_sq_sub_pow_four.2.1.integrable zero_lt_one
        hg_meas.aestronglyMeasurable
    exact (integrable_map_measure h1.aestronglyMeasurable (hZ_mp i).measurable.aemeasurable).mp h1
  have hZ_v2 : ∀ i : Fin m, ∫ p, (Z i p) ^ 2 ∂μ = ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1) :=
    fun i ↦ by
      change ∫ p, (g (p.1 i 0)) ^ 2 ∂μ = _
      rw [← (hZ_mp i).map_eq, integral_map (hZ_mp i).measurable.aemeasurable
        (hg_meas.pow_const 2).aestronglyMeasurable]
  have hZ_v4 : ∀ i : Fin m, ∫ p, (Z i p) ^ 4 ∂μ = ∫ x : ℝ, (g x) ^ 4 ∂(gaussianReal 0 1) :=
    fun i ↦ by
      change ∫ p, (g (p.1 i 0)) ^ 4 ∂μ = _
      rw [← (hZ_mp i).map_eq, integral_map (hZ_mp i).measurable.aemeasurable
        (hg_meas.pow_const 4).aestronglyMeasurable]
  let W : (Fin m → Fin 1 → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ ∑ i : Fin m, Z i p
  have hW_meas : Measurable W := Finset.measurable_sum Finset.univ fun i _ ↦ hZ_meas i
  have hW_sq_eq : ∫ p, W p ^ 2 ∂μ = (m : ℝ) * ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1) := by
    have hsum_sq : (fun p ↦ W p ^ 2) = fun p ↦ ∑ i : Fin m, ∑ j : Fin m, Z i p * Z j p := by
      ext p; simp only [W, sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have hij_int : ∀ i j : Fin m, Integrable (fun p ↦ Z i p * Z j p) μ := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [sq] using hZ_int2 i
      · exact (hZ_indep.indepFun hij).integrable_mul (hZ_int1 i) (hZ_int1 j)
    rw [hsum_sq, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hij_int i j]
    calc ∑ i : Fin m, ∫ p, (∑ j : Fin m, Z i p * Z j p) ∂μ
        = ∑ i : Fin m, ∑ j : Fin m, ∫ p, Z i p * Z j p ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hij_int i j
      _ = ∑ i : Fin m, ∫ p, Z i p * Z i p ∂μ := Finset.sum_congr rfl fun i _ ↦
          Finset.sum_eq_single i (fun j _ hji ↦ by
            rw [(hZ_indep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
              (hZ_meas i).aestronglyMeasurable (hZ_meas j).aestronglyMeasurable,
              hZ_mean i, zero_mul]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
      _ = ∑ _ : Fin m, ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1) :=
          Finset.sum_congr rfl fun i _ ↦ by simpa [sq] using hZ_v2 i
      _ = (m : ℝ) * ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1) := by simp [nsmul_eq_mul]
  have hW4_le : ∫ p, W p ^ 4 ∂μ ≤
      256 * ((m : ℝ) ^ 2 * (147 : ℝ) ^ 2 + (m : ℝ) * 252105) := by
    have hros := integral_sum_pow_two_mul_le hZ_indep (m := 2) (by omega) Finset.univ
      (fun i _ ↦ hZ_int1 i) (fun i _ ↦ by simpa using hZ_int4 i) (fun i _ ↦ hZ_mean i)
    rw [show (2 * 2 : ℕ) = 4 from rfl, rosenthalEvenConst_def] at hros
    norm_num at hros
    have hsum2 : ∑ i : Fin m, ∫ p, (Z i p) ^ 2 ∂μ ≤ (m : ℝ) * 147 := by
      simp_rw [hZ_v2]; simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_left hv2_le
        (Nat.cast_nonneg m)
    have hsum4 : ∑ i : Fin m, ∫ p, (Z i p) ^ 4 ∂μ ≤ (m : ℝ) * 252105 := by
      simp_rw [hZ_v4]; simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_left hv4_le
        (Nat.cast_nonneg m)
    have hsq_le : (∑ i : Fin m, ∫ p, (Z i p) ^ 2 ∂μ) ^ 2 ≤ ((m : ℝ) * 147) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum2 2
    linarith [show ((m : ℝ) * 147) ^ 2 = (m : ℝ) ^ 2 * 147 ^ 2 by ring]
  have hZ_mem4 : ∀ i : Fin m, MemLp (Z i) 4 μ := fun i ↦ by
    refine (integrable_norm_rpow_iff (hZ_meas i).aestronglyMeasurable
      (by norm_num) (by norm_num)).mp ?_
    have hcongr : (fun p ↦ ‖Z i p‖ ^ (4 : ℝ≥0∞).toReal) = fun p ↦ (Z i p) ^ 4 := by
      ext p
      rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
        show |Z i p| ^ 4 = (|Z i p| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [hcongr]; exact hZ_int4 i
  have hW_mem4 : MemLp W 4 μ := by
    change MemLp (fun p ↦ ∑ i ∈ Finset.univ, Z i p) 4 μ
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      convert (hZ_mem4 i).add ih using 1; ext p; simp [Finset.sum_insert his]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge1
  have hW2_ge : (m : ℝ) / 100 ≤ ∫ p, W p ^ 2 ∂μ := by rw [hW_sq_eq]; nlinarith
  have hW2_pos : 0 < ∫ p, W p ^ 2 ∂μ := lt_of_lt_of_le (by positivity) hW2_ge
  have hpz := paley_zygmund_pow_four_gt_of_integral_sq_pos
    hW_meas hW_mem4 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) hW2_pos
  have hW4_pos : 0 < ∫ p, W p ^ 4 ∂μ := pos_of_mul_pos_right
    ((pow_pos hW2_pos 3).trans_le (pow_three_integral_sq_le_sq_integral_abs_mul_integral_pow_four
      hW_mem4)) (sq_nonneg _)
  have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm_ge1]
  have hW4_ub : ∫ p, W p ^ 4 ∂μ ≤ 256 * ((m : ℝ) ^ 2 * ((147 : ℝ) ^ 2 + 252105)) := by
    nlinarith [hW4_le, hm_le_sq]
  have hp_min_le : p_min ≤ μ.real {p | (1 / 4 : ℝ) * ∫ p', W p' ^ 2 ∂μ < W p ^ 2} := by
    have hnum : (1 - 1 / 4 : ℝ) ^ 2 * ((m : ℝ) / 100) ^ 2 ≤
        (1 - 1 / 4 : ℝ) ^ 2 * (∫ p, W p ^ 2 ∂μ) ^ 2 := by gcongr
    have hdiv : (1 - 1 / 4 : ℝ) ^ 2 * ((m : ℝ) / 100) ^ 2 /
        (256 * ((m : ℝ) ^ 2 * ((147 : ℝ) ^ 2 + 252105))) ≤
        (1 - 1 / 4 : ℝ) ^ 2 * (∫ p, W p ^ 2 ∂μ) ^ 2 / ∫ p, W p ^ 4 ∂μ :=
      div_le_div₀ (by positivity) hnum hW4_pos hW4_ub
    have hpmin_eq : p_min = (1 - 1 / 4 : ℝ) ^ 2 * ((m : ℝ) / 100) ^ 2 /
        (256 * ((m : ℝ) ^ 2 * ((147 : ℝ) ^ 2 + 252105))) := by
      dsimp [p_min]; field_simp [hm_pos.ne']; norm_num
    exact (hpmin_eq ▸ hdiv).trans hpz
  have hW_eq_diag : ∀ p : (Fin m → Fin 1 → ℝ) × (Fin m → ℝ),
      W p = (m : ℝ) * dotProduct u₀ ((dualCertMatrix p.1 ∅ p.2 u₀).mulVec u₀) := fun p ↦ by
    rw [dualCertMatrix_def, measureAdjoint_def, sum_mulVec, dotProduct_sum, Finset.mul_sum]
    dsimp [W]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, rankOneLift_def, vecOuter_mulVec,
      dotProduct_smul, smul_eq_mul, dualCertWeights_apply]
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hdot : dotProduct u₀ (p.1 i) = p.1 i 0 := by simp [u₀, dotProduct]
    have hdot' : dotProduct (p.1 i) u₀ = p.1 i 0 := by simp [u₀, dotProduct]
    rw [hdot, hdot']
    dsimp [Z, g]; field_simp [hm_pos.ne']
  have hW_sq_le_frob : ∀ p : (Fin m → Fin 1 → ℝ) × (Fin m → ℝ),
      W p ^ 2 ≤ (m : ℝ) ^ 2 *
        (frobeniusNorm (projTangent u₀ (dualCertMatrix p.1 ∅ p.2 u₀))) ^ 2 := fun p ↦ by
    rw [hW_eq_diag p, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [frobeniusNorm_projTangent_sq_eq_vecNorm hu₀ (isSymm_dualCertMatrix p.1 ∅ p.2 u₀)]
    linarith [sq_nonneg (vecNorm ((1 - rankOneLift u₀).mulVec
      ((dualCertMatrix p.1 ∅ p.2 u₀).mulVec u₀)))]
  have hmΔ_eq : (m : ℝ) * Δ = (k : ℝ) ^ 2 / 40 := by
    have hm_eq : (m : ℝ) = (k : ℝ) ^ 4 := by dsimp [m]; push_cast; ring
    dsimp [Δ]; rw [hm_eq]; field_simp [(by linarith : (0 : ℝ) < k).ne']
  have hmΔ_sq_lt : (m : ℝ) ^ 2 * Δ ^ 2 < (1 / 4 : ℝ) * ∫ p', W p' ^ 2 ∂μ := by
    have h1 : (m : ℝ) ^ 2 * Δ ^ 2 = (m : ℝ) / 1600 := by
      have hm_eq : (m : ℝ) = (k : ℝ) ^ 4 := by dsimp [m]; push_cast; ring
      rw [← mul_pow, hmΔ_eq, hm_eq]; ring
    linarith [hW2_ge]
  let E : Set ((Fin m → Fin 1 → ℝ) × (Fin m → ℝ)) :=
    {p | (1 / 4 : ℝ) * ∫ p', W p' ^ 2 ∂μ < W p ^ 2}
  let G : Set ((Fin m → Fin 1 → ℝ) × (Fin m → ℝ)) :=
    {p | frobeniusNorm (projTangent u₀ (dualCertMatrix p.1 ∅ p.2 u₀)) ≤ Δ}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const (hW_meas.pow_const 2)
  have hG_sub : G ⊆ Eᶜ := fun p hp hE ↦ by
    have hp_sq : W p ^ 2 ≤ (m : ℝ) ^ 2 * Δ ^ 2 := (hW_sq_le_frob p).trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobeniusNorm_nonneg _) hp 2) (sq_nonneg _)
    exact absurd (hmΔ_sq_lt.trans hE) (not_lt.mpr hp_sq)
  have hG_le : μ.real G ≤ 1 - p_min := by
    change p_min ≤ μ.real E at hp_min_le
    refine (measureReal_mono hG_sub).trans ?_
    rw [measureReal_compl hE_meas, probReal_univ]; linarith [hp_min_le]
  have hk2_gt : 40 / c₀ * (1 / p_min * 5) < (k : ℝ) ^ 2 := by
    have h1 : 40 / c₀ * (1 / p_min * 5) < (k : ℝ) := (le_max_right _ _).trans_lt
      ((le_max_right _ _).trans_lt hk_gt)
    exact h1.trans_le (by nlinarith [hk1])
  have hexp_arg : 5 / p_min < c₀ * (m : ℝ) * Δ := by
    rw [mul_assoc, hmΔ_eq]
    have h1 := mul_lt_mul_of_pos_left hk2_gt (div_pos hc₀ (by norm_num : (0 : ℝ) < 40))
    have h2 : (c₀ / 40) * (40 / c₀ * (1 / p_min * 5)) = 5 / p_min := by
      field_simp [hc₀.ne', hp_min.ne']
    have h3 : (c₀ / 40) * (k : ℝ) ^ 2 = c₀ * ((k : ℝ) ^ 2 / 40) := by ring
    linarith
  have hexp_lt : 5 * rexp (-c₀ * (m : ℝ) * Δ) < p_min := by
    have hgt : 5 / p_min < rexp (c₀ * (m : ℝ) * Δ) :=
      hexp_arg.trans_le (by linarith [Real.add_one_le_exp (c₀ * (m : ℝ) * Δ)])
    have hmul := mul_lt_mul_of_pos_left hgt (Real.exp_pos (-(c₀ * (m : ℝ) * Δ)))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have h5 : rexp (-(c₀ * (m : ℝ) * Δ)) * (5 / p_min) =
        (5 * rexp (-c₀ * (m : ℝ) * Δ)) / p_min := by
      have : -(c₀ * (m : ℝ) * Δ) = -c₀ * (m : ℝ) * Δ := by ring
      rw [this]; ring
    rw [h5, div_lt_one hp_min] at hmul; exact hmul
  exact ⟨m, Δ, hm_ge1, hΔ_mem, hm_lin_cond, hm_log_cond, hG_le.trans_lt (by linarith)⟩

end Papers.arxiv_2311_13219
end
