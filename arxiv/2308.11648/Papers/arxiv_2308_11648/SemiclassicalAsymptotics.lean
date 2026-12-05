module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11648.RiemannSiegelApprox
public import Papers.arxiv_2308_11648.SemiclassicalSpectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# High-Energy State-Count Asymptotics, Four-Sector Counting, and Riemann–Siegel Comparison

Formalization of the v2 additions to Section 3 (`article2-v5.tex:281-345`) of Yu-Qi Chen and
Zhao-Feng Ge, *A Regularized $(XP)^2$ Model* (`arXiv:2308.11648v2`), using standard Lean axioms
only.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11648

open Real Filter Set intervalIntegral MeasureTheory
open scoped Topology

/-! ### High-energy state-count asymptotics (`lim-N`, `article2-v5.tex:283-285`) -/

private lemma continuous_const_div_sqrt_sq_add_sq (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun y : ℝ ↦ c / √(y ^ 2 + ε ^ 2) :=
  continuous_const.div (((continuous_pow 2).add continuous_const).sqrt) fun _ ↦
    (Real.sqrt_pos.2 (by positivity)).ne'

private lemma integral_inv_sqrt_sq_add_sq {ε : ℝ} (hε : 0 < ε) :
    ∫ y in (0 : ℝ)..1, 1 / √(y ^ 2 + ε ^ 2) = Real.arsinh (1 / ε) := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.arsinh (t / ε)) (1 / √(y ^ 2 + ε ^ 2)) y := fun y _ ↦ by
    refine ((Real.hasDerivAt_arsinh (y / ε)).comp y
      ((hasDerivAt_id y).div_const ε)).congr_deriv ?_
    have hsq : √(1 + (y / ε) ^ 2) * ε = √(y ^ 2 + ε ^ 2) := by
      calc √(1 + (y / ε) ^ 2) * ε = √(1 + (y / ε) ^ 2) * √(ε ^ 2) := by rw [Real.sqrt_sq hε.le]
        _ = √((1 + (y / ε) ^ 2) * ε ^ 2) := (Real.sqrt_mul (by positivity) (ε ^ 2)).symm
        _ = √(y ^ 2 + ε ^ 2) := by congr 1; field_simp; ring
    rw [← hsq]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const_div_sqrt_sq_add_sq 1 hε).intervalIntegrable 0 1),
    zero_div, Real.arsinh_zero, sub_zero]

private lemma arsinh_inv_sub_log_bound {ε : ℝ} (hε : 0 < ε) :
    0 ≤ Real.arsinh (1 / ε) - Real.log (2 / ε) ∧
      Real.arsinh (1 / ε) - Real.log (2 / ε) ≤ ε ^ 2 / 4 := by
  have hs : √(1 + (1 / ε) ^ 2) = √(1 + ε ^ 2) / ε := by
    rw [show 1 + (1 / ε) ^ 2 = (1 + ε ^ 2) / ε ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hε.le]
  have hs1 : (1 : ℝ) < √(1 + ε ^ 2) := Real.lt_sqrt_of_sq_lt (by norm_num; positivity)
  rw [Real.arsinh, show 1 / ε + √(1 + (1 / ε) ^ 2) = (2 / ε) * ((1 + √(1 + ε ^ 2)) / 2) by
      rw [hs]; field_simp, Real.log_mul (by positivity) (by positivity),
    show Real.log (2 / ε) + Real.log ((1 + √(1 + ε ^ 2)) / 2) - Real.log (2 / ε) =
      Real.log ((1 + √(1 + ε ^ 2)) / 2) by ring]
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + √(1 + ε ^ 2)) / 2)
  have hsq : (√(1 + ε ^ 2) - 1) * (√(1 + ε ^ 2) + 1) = ε ^ 2 := by
    linarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + ε ^ 2),
      show (√(1 + ε ^ 2) - 1) * (√(1 + ε ^ 2) + 1) = √(1 + ε ^ 2) ^ 2 - 1 by ring]
  have hs_le := eq_div_of_mul_eq (by positivity) hsq ▸
    div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) (by linarith : 2 ≤ √(1 + ε ^ 2) + 1)
  linarith

private lemma integral_id_div_one_add_sqrt :
    ∫ y in (0 : ℝ)..1, y / (1 + √(1 - y ^ 2)) = 1 - Real.log 2 := by
  let g : ℝ → ℝ := fun y ↦ y / (1 + √(1 - y ^ 2))
  have hg : Continuous g :=
    continuous_id.div (continuous_const.add (continuous_const.sub (continuous_pow 2)).sqrt)
      fun y ↦ by linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := Real.sin) (f' := Real.cos) (g := g) (fun θ _ ↦ Real.hasDerivAt_sin θ)
    Real.continuous_cos.continuousOn hg.continuousOn
  simp only [Real.sin_zero, Real.sin_pi_div_two, Function.comp_apply] at hsub
  have hpos : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), 0 < 1 + Real.cos θ := fun θ hθ ↦ by
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hθ
    linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩]
  have htrig : (∫ θ in (0 : ℝ)..Real.pi / 2, g (Real.sin θ) * Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ * Real.cos θ / (1 + Real.cos θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hθ
    have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    simp only [g, show √(1 - Real.sin θ ^ 2) = Real.cos θ by rw [← Real.cos_sq', Real.sqrt_sq hc]]
    ring
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt
      (fun t : ℝ ↦ -Real.cos t + Real.log (1 + Real.cos t))
      (Real.sin θ * Real.cos θ / (1 + Real.cos θ)) θ := fun θ hθ ↦ by
    have hne : 1 + Real.cos θ ≠ 0 := (hpos θ hθ).ne'
    refine (((hasDerivAt_neg (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).add
      (((Real.hasDerivAt_cos θ).const_add 1).log hne)).congr_deriv ?_
    field_simp; ring
  have hcont : ContinuousOn (fun θ : ℝ ↦ Real.sin θ * Real.cos θ / (1 + Real.cos θ))
      (uIcc 0 (Real.pi / 2)) := (Real.continuous_sin.mul Real.continuous_cos).continuousOn.div
    (continuous_const.add Real.continuous_cos).continuousOn fun θ hθ ↦ (hpos θ hθ).ne'
  rw [← hsub, htrig, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [Real.cos_pi_div_two, Real.cos_zero, neg_zero, add_zero, Real.log_one,
    one_add_one_eq_two]
  ring

private lemma residual_integrand_bounds {ε y : ℝ} (hε : 0 < ε) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ y / (1 + √(1 - y ^ 2)) - (1 - √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2) ∧
      y / (1 + √(1 - y ^ 2)) - (1 - √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2) ≤
        ε ^ 2 / √(y ^ 2 + ε ^ 2) := by
  have hs1 : 0 ≤ √(1 - y ^ 2) := Real.sqrt_nonneg _
  have hs2 : 0 < √(y ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hconj1 : 1 - √(1 - y ^ 2) = y ^ 2 / (1 + √(1 - y ^ 2)) := eq_div_of_mul_eq (by linarith)
    (by linarith [Real.sq_sqrt (by nlinarith [hy.1, hy.2] : 0 ≤ 1 - y ^ 2),
      show (1 - √(1 - y ^ 2)) * (1 + √(1 - y ^ 2)) = 1 - √(1 - y ^ 2) ^ 2 by ring])
  have hconj2 : √(y ^ 2 + ε ^ 2) - y = ε ^ 2 / (√(y ^ 2 + ε ^ 2) + y) :=
    eq_div_of_mul_eq (by linarith [hy.1])
      (by linarith [Real.sq_sqrt (by positivity : 0 ≤ y ^ 2 + ε ^ 2),
        show (√(y ^ 2 + ε ^ 2) - y) * (√(y ^ 2 + ε ^ 2) + y) =
          √(y ^ 2 + ε ^ 2) ^ 2 - y ^ 2 by ring])
  rw [show y / (1 + √(1 - y ^ 2)) - (1 - √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2) =
      (ε ^ 2 / √(y ^ 2 + ε ^ 2)) * (y / (√(y ^ 2 + ε ^ 2) + y)) * (1 / (1 + √(1 - y ^ 2))) by
    rw [hconj1, show y / (1 + √(1 - y ^ 2)) - y ^ 2 / (1 + √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2) =
        (y / (1 + √(1 - y ^ 2))) * ((√(y ^ 2 + ε ^ 2) - y) / √(y ^ 2 + ε ^ 2)) by field_simp,
      hconj2]; ring]
  have hf1 : 0 ≤ ε ^ 2 / √(y ^ 2 + ε ^ 2) := by positivity
  have hf2 : y / (√(y ^ 2 + ε ^ 2) + y) ∈ Icc 0 1 :=
    ⟨div_nonneg hy.1 (by linarith [hy.1]), (div_le_one (by linarith [hy.1])).2 (by linarith [hy.1])⟩
  have hf3 : 1 / (1 + √(1 - y ^ 2)) ∈ Icc 0 1 :=
    ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  refine ⟨mul_nonneg (mul_nonneg hf1 hf2.1) hf3.1, ?_⟩
  calc (ε ^ 2 / √(y ^ 2 + ε ^ 2)) * (y / (√(y ^ 2 + ε ^ 2) + y)) * (1 / (1 + √(1 - y ^ 2)))
      ≤ (ε ^ 2 / √(y ^ 2 + ε ^ 2)) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf2.2 hf1) hf3.2 hf3.1 (mul_nonneg hf1 zero_le_one)
    _ = ε ^ 2 / √(y ^ 2 + ε ^ 2) := by ring

private lemma integral_phaseSpaceUpperBound_change_var {a E : ℝ} (ha : a ≠ 0) (hE : 0 < E) :
    ∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x =
      E * ∫ y in (0 : ℝ)..1, √(1 - y ^ 2) / √(y ^ 2 + (a ^ 2 / E) ^ 2) := by
  have ha_abs : 0 < |a| := abs_pos.2 ha
  have hcomp := (intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := phaseSpaceUpperBound a E) (E / |a|)).symm
  simp only [mul_zero, mul_one] at hcomp
  rw [hcomp, show E / |a| = E * |a|⁻¹ by ring, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le zero_le_one] at hy
  have hrad : ((E ^ 2 - a ^ 2 * (E * |a|⁻¹ * y) ^ 2) / ((E * |a|⁻¹ * y) ^ 2 + a ^ 2)) =
      a ^ 2 * ((1 - y ^ 2) / (y ^ 2 + (a ^ 2 / E) ^ 2)) := by
    rw [mul_pow, mul_pow, inv_pow, sq_abs]; field_simp
  rw [phaseSpaceUpperBound_apply, hrad, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs,
    ← mul_assoc, inv_mul_cancel₀ ha_abs.ne', one_mul, Real.sqrt_div (by nlinarith [hy.1, hy.2])]

private lemma phaseSpaceUpperBound_sub_asymptotic_bounds {a E : ℝ} (ha : a ≠ 0) (hE : 0 < E) :
    0 ≤ (∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x) -
        E * (Real.log (4 * E / a ^ 2) - 1) ∧
      (∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x) -
          E * (Real.log (4 * E / a ^ 2) - 1) ≤
        a ^ 2 * ((a ^ 2 / E) / 4 + (a ^ 2 / E) * Real.arsinh (E / a ^ 2)) := by
  set ε : ℝ := a ^ 2 / E
  have hε : 0 < ε := div_pos (sq_pos_of_ne_zero ha) hE
  have hc2 : Continuous fun y : ℝ ↦ (1 - √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2) :=
    (continuous_const.sub (continuous_const.sub (continuous_pow 2)).sqrt).div
      (((continuous_pow 2).add continuous_const).sqrt) fun _ ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  have hc3 : Continuous fun y : ℝ ↦ y / (1 + √(1 - y ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_const.sub (continuous_pow 2)).sqrt)
      fun y ↦ by linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  have hsplit : (∫ y in (0 : ℝ)..1, √(1 - y ^ 2) / √(y ^ 2 + ε ^ 2)) =
      Real.arsinh (1 / ε) - ∫ y in (0 : ℝ)..1, (1 - √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2) := by
    rw [show (fun y : ℝ ↦ √(1 - y ^ 2) / √(y ^ 2 + ε ^ 2)) =
        fun y ↦ 1 / √(y ^ 2 + ε ^ 2) - (1 - √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2) by ext; ring,
      intervalIntegral.integral_sub
        ((continuous_const_div_sqrt_sq_add_sq 1 hε).intervalIntegrable 0 1)
        (hc2.intervalIntegrable 0 1), integral_inv_sqrt_sq_add_sq hε]
  have hlog4 : Real.log (4 * E / a ^ 2) - 1 = Real.log (2 / ε) - (1 - Real.log 2) := by
    rw [show 4 * E / a ^ 2 = 2 * (2 / ε) by dsimp [ε]; field_simp; ring,
      Real.log_mul two_ne_zero (by positivity)]; ring
  have hsub := (intervalIntegral.integral_sub
    (hc3.intervalIntegrable (μ := volume) 0 1) (hc2.intervalIntegrable (μ := volume) 0 1)).symm
  have hdiff_eq : (∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x) -
        E * (Real.log (4 * E / a ^ 2) - 1) = E * ((Real.arsinh (1 / ε) - Real.log (2 / ε)) +
        ∫ y in (0 : ℝ)..1,
          (y / (1 + √(1 - y ^ 2)) - (1 - √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2))) := by
    rw [integral_phaseSpaceUpperBound_change_var ha hE, hsplit, hlog4,
      ← integral_id_div_one_add_sqrt, ← hsub]; ring
  have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..1,
      (y / (1 + √(1 - y ^ 2)) - (1 - √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2)) :=
    intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ (residual_integrand_bounds hε hy).1
  have hint_le : (∫ y in (0 : ℝ)..1,
      (y / (1 + √(1 - y ^ 2)) - (1 - √(1 - y ^ 2)) / √(y ^ 2 + ε ^ 2))) ≤
        ε ^ 2 * Real.arsinh (1 / ε) := by
    refine (intervalIntegral.integral_mono_on zero_le_one ((hc3.sub hc2).intervalIntegrable 0 1)
      ((continuous_const_div_sqrt_sq_add_sq (ε ^ 2) hε).intervalIntegrable 0 1)
      fun y hy ↦ (residual_integrand_bounds hε hy).2).trans_eq ?_
    rw [show (fun y : ℝ ↦ ε ^ 2 / √(y ^ 2 + ε ^ 2)) =
        fun y ↦ ε ^ 2 * (1 / √(y ^ 2 + ε ^ 2)) by ext y; ring,
      intervalIntegral.integral_const_mul, integral_inv_sqrt_sq_add_sq hε]
  have hars := arsinh_inv_sub_log_bound hε
  rw [hdiff_eq]
  refine ⟨mul_nonneg hE.le (add_nonneg hars.1 hint_nn),
    (mul_le_mul_of_nonneg_left (add_le_add hars.2 hint_le) hE.le).trans_eq ?_⟩
  have hEε : E * ε ^ 2 = a ^ 2 * ε := by dsimp [ε]; field_simp
  rw [mul_add, ← mul_div_assoc, hEε, ← mul_assoc, hEε, show 1 / ε = E / a ^ 2 by simp [ε]]; ring

/-- High-energy remainder asymptotic for the action integral (`lim-N`, `article2-v5.tex:283-285`):
$\int_0^{E/|a|} g(x)\,dx - E(\ln(4E/a^2) - 1) \to 0$ as $E \to \infty$. -/
theorem tendsto_integral_phaseSpaceUpperBound_sub_asymptotic {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun E ↦ (∫ x in (0 : ℝ)..(E / |a|), phaseSpaceUpperBound a E x) -
        E * (Real.log (4 * E / a ^ 2) - 1)) atTop (𝓝 0) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hε_zero : Tendsto (fun E : ℝ ↦ a ^ 2 / E) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlog_div : Tendsto (fun E : ℝ ↦ (a ^ 2 / E) * Real.log (2 * E / a ^ 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := a ^ 2 * Real.log (2 / a ^ 2)).div_atTop tendsto_id).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (a ^ 2))
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun E hE ↦ ?_)
    dsimp only [id_eq]
    rw [show 2 * E / a ^ 2 = (2 / a ^ 2) * E by ring,
      Real.log_mul (div_pos two_pos ha2).ne' hE.ne']; ring
  have hars_zero : Tendsto (fun E : ℝ ↦ (a ^ 2 / E) * Real.arsinh (E / a ^ 2)) atTop (𝓝 0) := by
    have h_ub := hlog_div.add ((hε_zero.pow 3).div_const 4)
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at h_ub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
      (eventually_gt_atTop (0 : ℝ) |>.mono fun E hE ↦
        mul_nonneg (div_pos ha2 hE).le (Real.arsinh_nonneg_iff.2 (div_pos hE ha2).le))
      (eventually_gt_atTop (0 : ℝ) |>.mono fun E hE ↦ ?_)
    have hε : 0 < a ^ 2 / E := div_pos ha2 hE
    have hars := (arsinh_inv_sub_log_bound hε).2
    rw [show 1 / (a ^ 2 / E) = E / a ^ 2 by field_simp,
      show 2 / (a ^ 2 / E) = 2 * E / a ^ 2 by field_simp] at hars
    calc (a ^ 2 / E) * Real.arsinh (E / a ^ 2)
        ≤ (a ^ 2 / E) * (Real.log (2 * E / a ^ 2) + (a ^ 2 / E) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = (a ^ 2 / E) * Real.log (2 * E / a ^ 2) + (a ^ 2 / E) ^ 3 / 4 := by ring
  have hbound := ((hε_zero.div_const 4).add hars_zero).const_mul (a ^ 2)
  simp only [zero_div, add_zero, mul_zero] at hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hE ↦
      (phaseSpaceUpperBound_sub_asymptotic_bounds ha hE).1)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hE ↦
      (phaseSpaceUpperBound_sub_asymptotic_bounds ha hE).2)

/-- High-energy remainder asymptotic for `classicalAction` (`lim-N`, `article2-v5.tex:283-285`):
$I(E) - \frac{2}{\pi} E (\ln(4E/a^2) - 1) \to 0$ as $E \to \infty$. -/
theorem tendsto_classicalAction_sub_asymptotic {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun E ↦ classicalAction a E - (2 / Real.pi) * E * (Real.log (4 * E / a ^ 2) - 1))
      atTop (𝓝 0) := by
  have h := (tendsto_integral_phaseSpaceUpperBound_sub_asymptotic ha).const_mul (2 / Real.pi)
  simp only [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun E ↦ by dsimp only; rw [classicalAction_apply]; ring)

/-- High-energy remainder asymptotic for `semiclassicalStateCount`
(`lim-N`, `article2-v5.tex:283-285`):
$N(E) - \frac{4}{2\pi\hbar} E (\ln(4E/a^2) - 1) \to 0$ as $E \to \infty$. -/
theorem tendsto_semiclassicalStateCount_sub_asymptotic {a : ℝ} (ha : a ≠ 0) (ħ : ℝ) :
    Tendsto (fun E ↦ semiclassicalStateCount a E ħ -
        (4 / (2 * Real.pi * ħ)) * E * (Real.log (4 * E / a ^ 2) - 1)) atTop (𝓝 0) := by
  have h := (tendsto_classicalAction_sub_asymptotic ha).div_const ħ
  simp only [zero_div] at h
  refine h.congr' (Eventually.of_forall fun E ↦ ?_); dsimp only
  rw [semiclassicalStateCount_apply, show (4 : ℝ) / (2 * Real.pi * ħ) = (2 / Real.pi) / ħ by
    by_cases hħ : ħ = 0
    · simp [hħ]
    · field_simp; ring]; ring

private lemma tendsto_mul_log_sub_one_atTop {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun E : ℝ ↦ E * (Real.log (4 * E / a ^ 2) - 1)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| (Real.tendsto_log_atTop.comp
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_div_const
      (sq_pos_of_ne_zero ha))).atTop_add tendsto_const_nhds

/-- High-energy asymptotic equivalence for `semiclassicalStateCount`
(`lim-N`, `article2-v5.tex:283-285`):
$N(E) / \bigl(\frac{4}{2\pi\hbar} E (\ln(4E/a^2) - 1)\bigr) \to 1$ as $E \to \infty$. -/
theorem tendsto_semiclassicalStateCount_div_asymptotic {a ħ : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) :
    Tendsto (fun E ↦ semiclassicalStateCount a E ħ /
        ((4 / (2 * Real.pi * ħ)) * E * (Real.log (4 * E / a ^ 2) - 1))) atTop (𝓝 1) := by
  let c : ℝ := 4 / (2 * Real.pi * ħ)
  have hc : c ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ)
  have hnorm_top :
      Tendsto (fun E : ℝ ↦ ‖c * E * (Real.log (4 * E / a ^ 2) - 1)‖) atTop atTop := by
    refine ((tendsto_mul_log_sub_one_atTop ha).const_mul_atTop (norm_pos_iff.2 hc)).congr' ?_
    filter_upwards [(tendsto_mul_log_sub_one_atTop ha).eventually_ge_atTop 0] with E hE
    rw [mul_assoc c, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hE]
  have hinv_zero := tendsto_zero_iff_norm_tendsto_zero.2 <|
    (tendsto_inv_atTop_zero.comp hnorm_top).congr' (Eventually.of_forall fun _ ↦ (norm_inv _).symm)
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_semiclassicalStateCount_sub_asymptotic ha ħ).mul hinv_zero)
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' (hnorm_top.eventually_gt_atTop 0 |>.mono fun E hpos ↦ ?_); dsimp only
  set X : ℝ := 4 / (2 * Real.pi * ħ) * E * (Real.log (4 * E / a ^ 2) - 1)
  have hX : X ≠ 0 := norm_pos_iff.1 hpos
  calc 1 + (semiclassicalStateCount a E ħ - X) * X⁻¹
      = X * X⁻¹ + (semiclassicalStateCount a E ħ - X) * X⁻¹ := by rw [mul_inv_cancel₀ hX]
    _ = (X + (semiclassicalStateCount a E ħ - X)) * X⁻¹ := (add_mul _ _ _).symm
    _ = semiclassicalStateCount a E ħ / X := by rw [add_sub_cancel, div_eq_mul_inv]

/-! ### Four-sector counting (`lim-N-j`, `lim-N-3`, `article2-v5.tex:290-296`) -/

/-- Four-sector state-counting function
$N'_j(E) = \frac{1}{4}\bigl(N(E) + j - \frac{1}{2}\bigr)$ for $j \in \mathrm{Fin}\,4$
(`lim-N-j`, `article2-v5.tex:291`). -/
def sectorStateCount (j : Fin 4) (a E ħ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (semiclassicalStateCount a E ħ + (j : ℝ) - 1 / 2)

theorem sectorStateCount_def (j : Fin 4) (a E : ℝ) : sectorStateCount j a E =
    fun ħ ↦ (1 / 4 : ℝ) * (semiclassicalStateCount a E ħ + (j : ℝ) - 1 / 2) := (rfl)

@[simp] theorem sectorStateCount_apply (j : Fin 4) (a E ħ : ℝ) : sectorStateCount j a E ħ =
    (1 / 4 : ℝ) * (semiclassicalStateCount a E ħ + (j : ℝ) - 1 / 2) := (rfl)

private lemma ne_zero_of_sq_eq_eight_mul_pi {a : ℝ} (ha : a ^ 2 = 8 * Real.pi) : a ≠ 0 :=
  fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at ha; linarith [Real.pi_pos]

private lemma sector_riemann_asymptotic_eq {a : ℝ} (ha : a ^ 2 = 8 * Real.pi) (E : ℝ) :
    (4 / (2 * Real.pi * 1)) * E * (Real.log (4 * E / a ^ 2) - 1) =
      4 * ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1)) := by
  rw [ha, show 4 * E / (8 * Real.pi) = E / (2 * Real.pi) by ring]; ring

/-- Leading Riemann-zero asymptotic for every sector (`lim-N-j`, `article2-v5.tex:291, 295-297`):
for $a^2 = 8\pi$, $N'_j(E) / \bigl(\frac{E}{2\pi}(\ln\frac{E}{2\pi} - 1)\bigr) \to 1$. -/
theorem tendsto_sectorStateCount_div_riemann (j : Fin 4) {a : ℝ} (ha : a ^ 2 = 8 * Real.pi) :
    Tendsto (fun E ↦ sectorStateCount j a E 1 /
        ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1))) atTop (𝓝 1) := by
  have ha0 : a ≠ 0 := ne_zero_of_sq_eq_eight_mul_pi ha
  have hR_top : Tendsto (fun E : ℝ ↦ (E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1))
      atTop atTop :=
    ((tendsto_mul_log_sub_one_atTop ha0).const_mul_atTop
      (div_pos one_pos (mul_pos two_pos Real.pi_pos))).congr' (Eventually.of_forall fun E ↦ by
        dsimp only; rw [ha, show 4 * E / (8 * Real.pi) = E / (2 * Real.pi) by ring]; ring)
  have h1 : Tendsto (fun E : ℝ ↦ semiclassicalStateCount a E 1 /
      (4 * ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1)))) atTop (𝓝 1) :=
    (tendsto_semiclassicalStateCount_div_asymptotic ha0 one_ne_zero).congr'
      (Eventually.of_forall fun E ↦ by dsimp only; rw [sector_riemann_asymptotic_eq ha])
  have hsum := h1.add (tendsto_const_nhds (x := ((j : ℝ) - 1 / 2) / 4).div_atTop hR_top)
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun E ↦ ?_); dsimp only
  rw [sectorStateCount_apply, show semiclassicalStateCount a E 1 /
      (4 * ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1))) =
      ((1 / 4 : ℝ) * semiclassicalStateCount a E 1) /
        ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1)) by rw [← div_div]; ring]
  ring

/-- Exact high-energy remainder for $j = 3$ (`lim-N-j`, `article2-v5.tex:291`):
when $a^2 = 8\pi$, $N'_3(E) - \bigl(\frac{E}{2\pi}(\ln\frac{E}{2\pi} - 1) +
  \frac{5}{8}\bigr) \to 0$. -/
theorem tendsto_sectorStateCount_three_sub_five_eighths {a : ℝ} (ha : a ^ 2 = 8 * Real.pi) :
    Tendsto (fun E ↦ sectorStateCount 3 a E 1 -
        ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1) + 5 / 8)) atTop (𝓝 0) := by
  have h := (tendsto_semiclassicalStateCount_sub_asymptotic
    (ne_zero_of_sq_eq_eight_mul_pi ha) 1).const_mul (1 / 4 : ℝ)
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun E ↦ by
    dsimp only; rw [sectorStateCount_apply, sector_riemann_asymptotic_eq ha]; norm_num; ring)

/-- Erratum limit (`lim-N-3`, `article2-v5.tex:295`): comparing $N'_3(E)$ from `lim-N-j` against
the compiled `+ 7/8` constant yields limit `-1/4` rather than `0`. -/
theorem tendsto_sectorStateCount_three_sub_seven_eighths {a : ℝ} (ha : a ^ 2 = 8 * Real.pi) :
    Tendsto (fun E ↦ sectorStateCount 3 a E 1 -
        ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1) + 7 / 8))
      atTop (𝓝 (-1 / 4)) := by
  have h := (tendsto_sectorStateCount_three_sub_five_eighths ha).sub_const (1 / 4 : ℝ)
  rw [show (0 : ℝ) - 1 / 4 = -1 / 4 by norm_num] at h
  exact h.congr' (Eventually.of_forall fun _ ↦ by ring)

/-- Erratum (`lim-N-3`, `article2-v5.tex:295`): $N'_3(E)$ from Eq. (`lim-N-j`) fails to satisfy
$N'_3(E) - \bigl(\frac{E}{2\pi}(\ln\frac{E}{2\pi} - 1) + \frac{7}{8}\bigr) \to 0$. -/
theorem sectorStateCount_three_not_tendsto_seven_eighths {a : ℝ} (ha : a ^ 2 = 8 * Real.pi) :
    ¬ Tendsto (fun E ↦ sectorStateCount 3 a E 1 -
        ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1) + 7 / 8))
      atTop (𝓝 0) := fun h0 ↦ by
  have huniq := tendsto_nhds_unique h0 (tendsto_sectorStateCount_three_sub_seven_eighths ha)
  norm_num at huniq

/-- Repaired $j = 3$ sector count matching the Riemann-zero constant `+ 7/8` (`lim-N-3`,
`article2-v5.tex:295`): replacing `- 1/2` by `+ 1/2` in $N'_3$ gives remainder tending to `0`. -/
theorem tendsto_sectorStateCount_three_repaired_sub_seven_eighths {a : ℝ}
    (ha : a ^ 2 = 8 * Real.pi) :
    Tendsto (fun E ↦ (1 / 4 : ℝ) * (semiclassicalStateCount a E 1 + (3 : ℝ) + 1 / 2) -
        ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1) + 7 / 8)) atTop (𝓝 0) := by
  have h := (tendsto_semiclassicalStateCount_sub_asymptotic
    (ne_zero_of_sq_eq_eight_mul_pi ha) 1).const_mul (1 / 4 : ℝ)
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun E ↦ by
    dsimp only; rw [sector_riemann_asymptotic_eq ha]; ring)

/-! ### Hardy $Z$-function, Riemann–Siegel $\theta$-function & phase comparison
(`article2-v5.tex:299-345`) -/

/-- Dirichlet series representation of $\zeta(s)$ for $\mathrm{Re}(s) > 1$
(`article2-v5.tex:311`). -/
theorem riemannZeta_eq_tsum_dirichlet {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_cpow hs

/-- High-energy asymptotic phase for the $n$-th Riemann–Siegel term (`article2-v5.tex:326`):
$\frac{E}{2}\ln\frac{E}{2\pi n^2} - \frac{E}{2} - \frac{\pi}{8}$. -/
def riemannSiegelPhaseApprox (E : ℝ) (n : ℕ) : ℝ :=
  (E / 2) * Real.log (E / (2 * Real.pi * (n : ℝ) ^ 2)) - E / 2 - Real.pi / 8

theorem riemannSiegelPhaseApprox_def (E : ℝ) : riemannSiegelPhaseApprox E = fun n : ℕ ↦
    (E / 2) * Real.log (E / (2 * Real.pi * (n : ℝ) ^ 2)) - E / 2 - Real.pi / 8 := (rfl)

@[simp] theorem riemannSiegelPhaseApprox_apply (E : ℝ) (n : ℕ) : riemannSiegelPhaseApprox E n =
    (E / 2) * Real.log (E / (2 * Real.pi * (n : ℝ) ^ 2)) - E / 2 - Real.pi / 8 := (rfl)

/-- High-energy asymptotic phase for each Riemann–Siegel summand (`article2-v5.tex:318, 326`):
$(\theta(E) - E\ln n) - \bigl(\frac{E}{2}\ln\frac{E}{2\pi n^2} - \frac{E}{2} - \frac{\pi}{8}\bigr)
\to 0$ as $E \to \infty$ for $1 \le n$. -/
theorem tendsto_theta_sub_mul_log_sub_riemannSiegelPhaseApprox {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun E ↦ (riemannSiegelTheta E - E * Real.log n) - riemannSiegelPhaseApprox E n)
      atTop (𝓝 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine tendsto_riemannSiegelTheta_sub_asymp_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
  have hlog : Real.log (E / (2 * Real.pi * Real.exp 1)) =
      Real.log (E / (2 * Real.pi * (n : ℝ) ^ 2)) - 1 + 2 * Real.log n := by
    rw [show E / (2 * Real.pi * Real.exp 1) =
        ((E / (2 * Real.pi * (n : ℝ) ^ 2)) / Real.exp 1) * (n : ℝ) ^ 2 by field_simp,
      Real.log_mul (by positivity) (pow_pos hn0 2).ne',
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow, Nat.cast_two]
  rw [riemannSiegelPhaseApprox_apply, hlog]; ring

private lemma continuousOn_classicalAction {a : ℝ} (ha : a ≠ 0) :
    ContinuousOn (classicalAction a) (Set.Ici 0) := by
  set F : ℝ → ℝ := fun e ↦
    (2 / Real.pi) *
      (((e ^ 2 + a ^ 4) / a ^ 2) * TauCeti.Real.ellipticKParam (-e ^ 2 / a ^ 4) -
        a ^ 2 * TauCeti.Real.ellipticEParam (-e ^ 2 / a ^ 4))
  have hF_cont : Continuous F := by
    have hmap : Continuous fun e : ℝ ↦ -e ^ 2 / a ^ 4 := by fun_prop
    have hmaps : MapsTo (fun e : ℝ ↦ -e ^ 2 / a ^ 4) univ (Iio 1) := fun e _ ↦ by
      have hnn : 0 ≤ e ^ 2 / a ^ 4 := by positivity
      dsimp only; rw [mem_Iio, neg_div]; linarith
    have hKc := continuousOn_univ.1 (TauCeti.Real.continuousOn_ellipticKParam.comp
      hmap.continuousOn hmaps)
    have hEc := continuousOn_univ.1 (TauCeti.Real.continuousOn_ellipticEParam.comp
      hmap.continuousOn hmaps)
    exact continuous_const.mul ((((by fun_prop : Continuous fun e : ℝ ↦ (e ^ 2 + a ^ 4) / a ^ 2).mul
      hKc).sub (continuous_const.mul hEc)))
  exact hF_cont.continuousOn.congr fun _ he ↦ classicalAction_eq_elliptic ha he

/-- Counterexample showing that Eq. (`s0`, `article2-v5.tex:334`) requires the action argument to
carry a factor of $\pi$ (or $\pi/\hbar$): for every $a \ne 0$, there exists $E > 0$ realizing
$S(a) = I(E) = 1/2$ on the regularized $(xp)^2$ model such that $\mathrm{Re}\exp(i S(a)) =
\cos(1/2) \ne 0$, whereas $\mathrm{Re}\exp(i \pi S(a)) = \cos(\pi/2) = 0$. -/
theorem bohrSommerfeld_s0_counterexample {a : ℝ} (ha : a ≠ 0) :
    ∃ E > 0, classicalAction a E = 1 / 2 ∧
      (Complex.exp (Complex.I * (classicalAction a E : ℂ))).re ≠ 0 ∧
      (Complex.exp (Complex.I * ((Real.pi * classicalAction a E : ℝ) : ℂ))).re = 0 := by
  have htop : Tendsto (classicalAction a) atTop atTop := by
    have hlim := ((tendsto_mul_log_sub_one_atTop ha).const_mul_atTop
      (div_pos two_pos Real.pi_pos)).atTop_add (tendsto_classicalAction_sub_asymptotic ha)
    refine hlim.congr' (Eventually.of_forall fun E ↦ ?_)
    ring
  rcases ((eventually_gt_atTop (0 : ℝ)).and (htop.eventually_ge_atTop (1 / 2 : ℝ))).exists with
    ⟨E₁, hE₁_pos, hE₁_ge⟩
  have hivt : (1 / 2 : ℝ) ∈ Set.Icc (classicalAction a 0) (classicalAction a E₁) :=
    ⟨by rw [classicalAction_zero_right]; norm_num, hE₁_ge⟩
  rcases intermediate_value_Icc hE₁_pos.le
      ((continuousOn_classicalAction ha).mono Set.Icc_subset_Ici_self) hivt with
    ⟨E, hE_mem, hE_eq⟩
  have hE_pos : 0 < E := lt_of_le_of_ne hE_mem.1 fun h0 ↦ by
    rw [← h0, classicalAction_zero_right] at hE_eq
    norm_num at hE_eq
  have hre : ∀ r : ℝ, (Complex.exp (Complex.I * (r : ℂ))).re = Real.cos r := fun r ↦ by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  refine ⟨E, hE_pos, hE_eq, ?_, ?_⟩
  · rw [hE_eq, hre]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩).ne'
  · rw [hE_eq, hre, mul_one_div, Real.cos_pi_div_two]

/-- High-energy comparison of the rescaled classical action with the Riemann–Siegel phase
(`article2-v5.tex:300, 326, 341`): for $1 \le n$,
$\frac{\pi}{4} S(n\sqrt{8\pi}) - \bigl(\frac{E}{2}\ln\frac{E}{2\pi n^2} - \frac{E}{2}\bigr)
\to 0$ as $E \to \infty$. -/
theorem tendsto_scaled_classicalAction_sub_phase {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun E ↦ (Real.pi / 4) * classicalAction ((n : ℝ) * √(8 * Real.pi)) E -
        ((E / 2) * Real.log (E / (2 * Real.pi * (n : ℝ) ^ 2)) - E / 2)) atTop (𝓝 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha0 : (n : ℝ) * √(8 * Real.pi) ≠ 0 :=
    mul_ne_zero hn0.ne' (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)).ne'
  have h := (tendsto_classicalAction_sub_asymptotic ha0).const_mul (Real.pi / 4)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun E ↦ ?_); dsimp only
  rw [show ((n : ℝ) * √(8 * Real.pi)) ^ 2 = 8 * Real.pi * (n : ℝ) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
    show 4 * E / (8 * Real.pi * (n : ℝ) ^ 2) = E / (2 * Real.pi * (n : ℝ) ^ 2) by ring]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Exact Maslov-shifted comparison for Eq. (`sn`, `article2-v5.tex:326, 341`): for $1 \le n$,
$\pi N'_0(n\sqrt{8\pi}) = \frac{\pi}{4} S(n\sqrt{8\pi}) - \frac{\pi}{8}$ matches the full
high-energy Riemann–Siegel phase `riemannSiegelPhaseApprox E n` (including $-\pi/8$):
$\pi N'_0(n\sqrt{8\pi}) - \bigl(\frac{E}{2}\ln\frac{E}{2\pi n^2} - \frac{E}{2} -
\frac{\pi}{8}\bigr) \to 0$ as $E \to \infty$. -/
theorem tendsto_pi_mul_sectorStateCount_zero_sub_riemannSiegelPhaseApprox {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun E ↦ Real.pi * sectorStateCount 0 ((n : ℝ) * √(8 * Real.pi)) E 1 -
        riemannSiegelPhaseApprox E n) atTop (𝓝 0) := by
  refine (tendsto_scaled_classicalAction_sub_phase hn).congr' (Eventually.of_forall fun E ↦ ?_)
  dsimp only
  simp only [sectorStateCount_apply, semiclassicalStateCount_apply, riemannSiegelPhaseApprox_apply,
    Fin.val_zero, Nat.cast_zero]
  ring

/-- Divergence of the unscaled phase in Eq. (`sn`, `article2-v5.tex:341`): for $1 \le n$,
since $S(n\sqrt{8\pi}) \sim \frac{2}{\pi} E\bigl(\ln\frac{E}{2\pi n^2} - 1\bigr)$ while the
Riemann–Siegel phase has leading coefficient $\frac{1}{2} < \frac{2}{\pi}$, the difference
$S(n\sqrt{8\pi}) - \bigl(\frac{E}{2}\ln\frac{E}{2\pi n^2} - \frac{E}{2} - \frac{\pi}{8}\bigr)$
diverges to $+\infty$ as $E \to \infty$. -/
theorem tendsto_classicalAction_sub_riemannSiegelPhaseApprox_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun E ↦ classicalAction ((n : ℝ) * √(8 * Real.pi)) E -
        riemannSiegelPhaseApprox E n) atTop atTop := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set b : ℝ := (n : ℝ) * √(8 * Real.pi)
  have hb0 : b ≠ 0 :=
    mul_ne_zero hn0.ne' (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)).ne'
  have hcoeff : 0 < 2 / Real.pi - 1 / 2 := by
    have h1 : 1 / 2 < 2 / Real.pi := by
      rw [div_lt_div_iff₀ two_pos Real.pi_pos]
      linarith [Real.pi_lt_four]
    linarith
  have hmain : Tendsto (fun E ↦ (2 / Real.pi - 1 / 2) *
      (E * (Real.log (4 * E / b ^ 2) - 1)) + Real.pi / 8) atTop atTop :=
    ((tendsto_mul_log_sub_one_atTop hb0).const_mul_atTop hcoeff).atTop_add tendsto_const_nhds
  have hsum := hmain.atTop_add (tendsto_classicalAction_sub_asymptotic hb0)
  refine hsum.congr' (Eventually.of_forall fun E ↦ ?_)
  dsimp only
  have hb2 : b ^ 2 = 8 * Real.pi * (n : ℝ) ^ 2 := by
    dsimp [b]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hlog : 4 * E / b ^ 2 = E / (2 * Real.pi * (n : ℝ) ^ 2) := by rw [hb2]; ring
  rw [riemannSiegelPhaseApprox_apply, hlog]
  ring

/-- Non-convergence of the unscaled phase in Eq. (`sn`, `article2-v5.tex:341`): for $1 \le n$,
$S(n\sqrt{8\pi}) - \bigl(\frac{E}{2}\ln\frac{E}{2\pi n^2} - \frac{E}{2} - \frac{\pi}{8}\bigr)$
does not tend to $0$ as $E \to \infty$. -/
theorem not_tendsto_classicalAction_sub_riemannSiegelPhaseApprox_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ Tendsto (fun E ↦ classicalAction ((n : ℝ) * √(8 * Real.pi)) E -
        riemannSiegelPhaseApprox E n) atTop (𝓝 0) := fun h0 ↦ by
  have hev := ((tendsto_classicalAction_sub_riemannSiegelPhaseApprox_atTop hn).eventually_gt_atTop
    (1 : ℝ)).and (h0.eventually (Iio_mem_nhds zero_lt_one))
  rcases hev.exists with ⟨_, hgt, hlt⟩
  linarith

/-- Rescaled classical action vanishes as the path index $n \to \infty$ (`article2-v5.tex:300`):
for fixed $a \ne 0$ and $E \ge 0$, $S(n a) \to 0$ as $n \to \infty$. -/
theorem tendsto_classicalAction_nat_mul_atTop {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    Tendsto (fun n : ℕ ↦ classicalAction ((n : ℝ) * a) E) atTop (𝓝 0) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hlim : Tendsto (fun n : ℕ ↦ (2 / Real.pi) * E ^ 2 / ((n : ℝ) ^ 2 * a ^ 2))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2 * a ^ 2)) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
        ha2
    exact tendsto_const_nhds.div_atTop hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ classicalAction_nonneg hE ((n : ℝ) * a))
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set b : ℝ := (n : ℝ) * a
  have hb : b ≠ 0 := mul_ne_zero hn0.ne' ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hub : 0 ≤ E / |b| := div_nonneg hE (abs_nonneg b)
  have hint_le : (∫ x in (0 : ℝ)..(E / |b|), phaseSpaceUpperBound b E x) ≤ E ^ 2 / b ^ 2 := by
    have hc := (continuous_phaseSpaceUpperBound hb E).intervalIntegrable (μ := volume) 0 (E / |b|)
    have hconst : IntervalIntegrable (fun _ : ℝ ↦ E / |b|) volume 0 (E / |b|) :=
      continuous_const.intervalIntegrable (μ := volume) 0 (E / |b|)
    have hmono : (∫ x in (0 : ℝ)..(E / |b|), phaseSpaceUpperBound b E x) ≤
        ∫ _ in (0 : ℝ)..(E / |b|), (E / |b|) := by
      refine intervalIntegral.integral_mono_on hub hc hconst fun x _ ↦ ?_
      rw [phaseSpaceUpperBound_apply, show E / |b| = √(E ^ 2 / b ^ 2) by
        rw [Real.sqrt_div (sq_nonneg E), Real.sqrt_sq hE, Real.sqrt_sq_eq_abs]]
      refine Real.sqrt_le_sqrt (div_le_div₀ (sq_nonneg E)
        (by linarith [sq_nonneg (b * x), show b ^ 2 * x ^ 2 = (b * x) ^ 2 by ring]) hb2
        (by linarith [sq_nonneg x]))
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_mul_div_comm,
      ← sq, ← sq, sq_abs]
  rw [classicalAction_apply]
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  rw [show b ^ 2 = (n : ℝ) ^ 2 * a ^ 2 by dsimp [b]; ring, mul_div_assoc']

/-- Asymptotic-phase summand for the high-energy Riemann–Siegel sum (`article2-v5.tex:325-326`):
$\mathrm{Re}\exp\bigl[i\bigl(\frac{E}{2}\ln\frac{E}{2\pi n^2} - \frac{E}{2} -
\frac{\pi}{8}\bigr) - \frac{1}{2}\ln n\bigr]$. -/
def riemannSiegelAsympSummand (E : ℝ) (n : ℕ) : ℝ :=
  (Complex.exp (Complex.I * (riemannSiegelPhaseApprox E n : ℂ) -
    (1 / 2 : ℂ) * (Real.log n : ℂ))).re

/-- Definitional expansion of `riemannSiegelAsympSummand`. -/
theorem riemannSiegelAsympSummand_def (E : ℝ) :
    riemannSiegelAsympSummand E = fun n : ℕ ↦
      (Complex.exp (Complex.I * (riemannSiegelPhaseApprox E n : ℂ) -
        (1 / 2 : ℂ) * (Real.log n : ℂ))).re := (rfl)

/-- Pointwise evaluation of `riemannSiegelAsympSummand`. -/
@[simp] theorem riemannSiegelAsympSummand_apply (E : ℝ) (n : ℕ) :
    riemannSiegelAsympSummand E n =
      (Complex.exp (Complex.I * (riemannSiegelPhaseApprox E n : ℂ) -
        (1 / 2 : ℂ) * (Real.log n : ℂ))).re := (rfl)

/-- Closed cosine form of `riemannSiegelAsympSummand` for $1 \le n$:
$n^{-1/2}\cos(\frac{E}{2}\ln\frac{E}{2\pi n^2} - \frac{E}{2} - \frac{\pi}{8})$. -/
theorem riemannSiegelAsympSummand_eq (E : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    riemannSiegelAsympSummand E n =
      (n : ℝ) ^ (-1 / 2 : ℝ) * Real.cos (riemannSiegelPhaseApprox E n) := by
  set φ : ℝ := riemannSiegelPhaseApprox E n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [riemannSiegelAsympSummand_apply,
    show Complex.I * (φ : ℂ) - (1 / 2 : ℂ) * (Real.log n : ℂ) =
      ((-(1 / 2 : ℝ) * Real.log n : ℝ) : ℂ) + (φ : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero]
  rw [Real.rpow_def_of_pos hn0]; ring_nf

/-- High-energy asymptotic Riemann–Siegel sum (`article2-v5.tex:325-326`):
$Z(E) - 2\sum_{n=1}^{\lfloor\sqrt{E/(2\pi)}\rfloor}
\mathrm{Re}\exp\bigl[i\bigl(\frac{E}{2}\ln\frac{E}{2\pi n^2} - \frac{E}{2} -
\frac{\pi}{8}\bigr) - \frac{1}{2}\ln n\bigr] \to 0$ as $E \to \infty$. -/
theorem tendsto_hardyZ_sub_two_mul_sum_riemannSiegelAsympSummand :
    Tendsto (fun E : ℝ ↦ _root_.hardyZ E -
        2 * ∑ n ∈ Finset.Icc 1 ⌊√(E / (2 * Real.pi))⌋₊, riemannSiegelAsympSummand E n)
      atTop (𝓝 0) := by
  have hsum_diff :
      Tendsto (fun E : ℝ ↦
          2 * ∑ n ∈ Finset.Icc 1 ⌊√(E / (2 * Real.pi))⌋₊,
            (riemannSiegelSummand E n - riemannSiegelAsympSummand E n))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_lim :
        Tendsto (fun E : ℝ ↦ 2 * √(E / (2 * Real.pi)) * (1 / (5 * E ^ 2) + 1 / (48 * E)))
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun E : ℝ ↦ (2 / 5) * (2 * Real.pi) ^ (-1 / 2 : ℝ) * E ^ (-3 / 2 : ℝ))
          atTop (𝓝 0) := by
        have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
          ((2 / 5 : ℝ) * (2 * Real.pi) ^ (-1 / 2 : ℝ))
        simpa only [mul_zero, show -(3 / 2 : ℝ) = -3 / 2 by norm_num] using h0
      have h2 : Tendsto (fun E : ℝ ↦ (1 / 24) * (2 * Real.pi) ^ (-1 / 2 : ℝ) * E ^ (-1 / 2 : ℝ))
          atTop (𝓝 0) := by
        have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          ((1 / 24 : ℝ) * (2 * Real.pi) ^ (-1 / 2 : ℝ))
        simpa only [mul_zero, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] using h0
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun E hE ↦ ?_)
      have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
      have hsqrt : √(E / (2 * Real.pi)) = (2 * Real.pi) ^ (-1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_div hE.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, div_eq_mul_inv,
          ← Real.rpow_neg hpi2.le, mul_comm, show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
      have h15 : E ^ (1 / 2 : ℝ) / (5 * E ^ 2) = (1 / 5 : ℝ) * E ^ (-3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, mul_inv, mul_comm (5⁻¹), ← mul_assoc,
          ← Real.rpow_natCast E 2, ← Real.rpow_neg hE.le, ← Real.rpow_add hE]
        norm_num; ring
      have h148 : E ^ (1 / 2 : ℝ) / (48 * E) = (1 / 48 : ℝ) * E ^ (-1 / 2 : ℝ) := by
        rw [div_eq_mul_inv, mul_inv, mul_comm (48⁻¹), ← mul_assoc,
          ← Real.rpow_neg_one E, ← Real.rpow_add hE]
        norm_num; ring
      dsimp only
      rw [hsqrt]
      calc (2 / 5 : ℝ) * (2 * Real.pi) ^ (-1 / 2 : ℝ) * E ^ (-3 / 2 : ℝ) +
            (1 / 24 : ℝ) * (2 * Real.pi) ^ (-1 / 2 : ℝ) * E ^ (-1 / 2 : ℝ)
          = 2 * (2 * Real.pi) ^ (-1 / 2 : ℝ) *
              ((1 / 5 : ℝ) * E ^ (-3 / 2 : ℝ) + (1 / 48 : ℝ) * E ^ (-1 / 2 : ℝ)) := by ring
        _ = 2 * (2 * Real.pi) ^ (-1 / 2 : ℝ) *
              (E ^ (1 / 2 : ℝ) / (5 * E ^ 2) + E ^ (1 / 2 : ℝ) / (48 * E)) := by rw [h15, h148]
        _ = 2 * ((2 * Real.pi) ^ (-1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) *
              (1 / (5 * E ^ 2) + 1 / (48 * E)) := by ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with E hE
    have hE_pos : 0 < E := by linarith
    have hst := Nat.ExplicitPrimeAbundancy.abs_riemannSiegelTheta_sub_asymp_le hE
    have htheta_err :
        |riemannSiegelTheta E - ((E / 2) * Real.log (E / (2 * Real.pi * Real.exp 1)) -
          Real.pi / 8)| ≤ 1 / (5 * E ^ 2) + 1 / (48 * E) := by
      have hrew : riemannSiegelTheta E -
          ((E / 2) * Real.log (E / (2 * Real.pi * Real.exp 1)) - Real.pi / 8) =
          (riemannSiegelTheta E - ((E / 2) * Real.log (E / (2 * Real.pi * Real.exp 1)) -
            Real.pi / 8 + 1 / (48 * E))) + 1 / (48 * E) := by ring
      rw [hrew]
      exact (abs_add_le _ _).trans (by
        rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (48 * E))]; linarith)
    set N : ℕ := ⌊√(E / (2 * Real.pi))⌋₊
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        |riemannSiegelSummand E n - riemannSiegelAsympSummand E n| ≤
          1 / (5 * E ^ 2) + 1 / (48 * E) := fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      rw [riemannSiegelSummand_eq E hn1, riemannSiegelAsympSummand_eq E hn1, ← mul_sub,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hrpow_le : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
      have hphase : (riemannSiegelTheta E - E * Real.log n) - riemannSiegelPhaseApprox E n =
          riemannSiegelTheta E - ((E / 2) * Real.log (E / (2 * Real.pi * Real.exp 1)) -
            Real.pi / 8) := by
        have hn_pos : (0 : ℝ) < n := by positivity
        have hlog : Real.log (E / (2 * Real.pi * Real.exp 1)) =
            Real.log (E / (2 * Real.pi * (n : ℝ) ^ 2)) - 1 + 2 * Real.log n := by
          rw [show E / (2 * Real.pi * Real.exp 1) =
              ((E / (2 * Real.pi * (n : ℝ) ^ 2)) / Real.exp 1) * (n : ℝ) ^ 2 by field_simp,
            Real.log_mul (by positivity) (pow_pos hn_pos 2).ne',
            Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp, Real.log_pow,
            Nat.cast_two]
        rw [riemannSiegelPhaseApprox_apply, hlog]; ring
      have hcos : |Real.cos (riemannSiegelTheta E - E * Real.log n) -
            Real.cos (riemannSiegelPhaseApprox E n)| ≤ 1 / (5 * E ^ 2) + 1 / (48 * E) :=
        (Real.abs_cos_sub_cos_le _ _).trans (by rw [hphase]; exact htheta_err)
      calc (n : ℝ) ^ (-1 / 2 : ℝ) * |Real.cos (riemannSiegelTheta E - E * Real.log n) -
            Real.cos (riemannSiegelPhaseApprox E n)|
          ≤ 1 * (1 / (5 * E ^ 2) + 1 / (48 * E)) :=
            mul_le_mul hrpow_le hcos (abs_nonneg _) (by positivity)
        _ = 1 / (5 * E ^ 2) + 1 / (48 * E) := one_mul _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hsum_le : |∑ n ∈ Finset.Icc 1 N,
        (riemannSiegelSummand E n - riemannSiegelAsympSummand E n)| ≤
        (N : ℝ) * (1 / (5 * E ^ 2) + 1 / (48 * E)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have hN_le : (N : ℝ) ≤ √(E / (2 * Real.pi)) := Nat.floor_le (Real.sqrt_nonneg _)
    calc 2 * |∑ n ∈ Finset.Icc 1 N, (riemannSiegelSummand E n - riemannSiegelAsympSummand E n)|
        ≤ 2 * ((N : ℝ) * (1 / (5 * E ^ 2) + 1 / (48 * E))) := by gcongr
      _ ≤ 2 * (√(E / (2 * Real.pi)) * (1 / (5 * E ^ 2) + 1 / (48 * E))) := by
          gcongr
      _ = 2 * √(E / (2 * Real.pi)) * (1 / (5 * E ^ 2) + 1 / (48 * E)) := by ring
  have hcomb := tendsto_hardyZ_sub_two_mul_sum_riemannSiegelSummand.add hsum_diff
  rw [add_zero] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun E ↦ ?_)
  dsimp only
  rw [Finset.sum_sub_distrib]
  ring

/-- Asymptotic-phase discrepancy for the missing factor of $2$ in `article2-v5.tex:325-326`:
$Z(E) - \sum_{n=1}^{\lfloor\sqrt{E/(2\pi)}\rfloor} \mathrm{Re}\exp[\dots] - \frac{1}{2} Z(E)
\to 0$ as $E \to \infty$. -/
theorem tendsto_hardyZ_sub_sum_riemannSiegelAsympSummand_sub_half :
    Tendsto (fun E : ℝ ↦ (_root_.hardyZ E -
        ∑ n ∈ Finset.Icc 1 ⌊√(E / (2 * Real.pi))⌋₊, riemannSiegelAsympSummand E n) -
        (1 / 2 : ℝ) * _root_.hardyZ E) atTop (𝓝 0) := by
  have h := tendsto_hardyZ_sub_two_mul_sum_riemannSiegelAsympSummand.const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- Non-vacuity witness for the Section 3 v2 asymptotics (`article2-v5.tex:281-345`):
at $a = \sqrt{8\pi}$, $j = 3$, $n = 1$, and $E = 0$, the standing hypotheses are jointly inhabited
and yield concrete evaluations, non-convergence of the `+7/8` claim in Eq. (`lim-N-3`), and the
Riemann–Siegel truncated-sum approximation bound. -/
theorem semiclassicalAsymptotics_witness :
    let a : ℝ := √(8 * Real.pi)
    a ≠ 0 ∧ a ^ 2 = 8 * Real.pi ∧ riemannSiegelTheta 0 = 0 ∧
      (_root_.hardyZ 0 : ℂ) = riemannZeta (1 / 2) ∧ riemannSiegelSummand 0 1 = 1 ∧
      0 < sectorStateCount 3 a 1 1 ∧
      ¬ Tendsto (fun E ↦ sectorStateCount 3 a E 1 -
          ((E / (2 * Real.pi)) * (Real.log (E / (2 * Real.pi)) - 1) + 7 / 8)) atTop (𝓝 0) ∧
      (∃ E > 0, classicalAction a E = 1 / 2 ∧
        (Complex.exp (Complex.I * (classicalAction a E : ℂ))).re ≠ 0) ∧
      ¬ Tendsto (fun E ↦ classicalAction ((1 : ℕ) * √(8 * Real.pi)) E -
          riemannSiegelPhaseApprox E 1) atTop (𝓝 0) ∧
      (∃ C > 0, ∃ E₀ ≥ (64 : ℝ), ∀ E ≥ E₀,
        |_root_.hardyZ E -
          2 * ∑ n ∈ Finset.Icc 1 ⌊√(E / (2 * Real.pi))⌋₊, riemannSiegelSummand E n| ≤
        C * E ^ (-1 / 4 : ℝ)) := by
  intro a
  have ha2 : a ^ 2 = 8 * Real.pi := Real.sq_sqrt (by positivity)
  have ha0 : a ≠ 0 := ne_zero_of_sq_eq_eight_mul_pi ha2
  have htheta0 : riemannSiegelTheta 0 = 0 := riemannSiegelTheta_zero
  have hZ0 : (_root_.hardyZ 0 : ℂ) = riemannZeta (1 / 2) := by
    simpa only [htheta0, Complex.ofReal_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero,
      one_mul] using hardyZ_eq_exp_I_theta_mul_riemannZeta 0
  have hs0 : riemannSiegelSummand 0 1 = 1 := by
    simpa only [htheta0, Nat.cast_one, Real.log_one, mul_zero, sub_zero, Real.cos_zero,
      Real.one_rpow, mul_one] using riemannSiegelSummand_eq 0 le_rfl
  have hsec0 : 0 < sectorStateCount 3 a 1 1 := by
    rw [sectorStateCount_apply]
    have hN := semiclassicalStateCount_pos_of_pos ha0 one_pos one_pos
    have h3 : ((3 : Fin 4) : ℝ) = 3 := by norm_num
    linarith
  have hs0_wit : ∃ E > 0, classicalAction a E = 1 / 2 ∧
      (Complex.exp (Complex.I * (classicalAction a E : ℂ))).re ≠ 0 :=
    let ⟨E, hE, hS, hne, _⟩ := bohrSommerfeld_s0_counterexample ha0
    ⟨E, hE, hS, hne⟩
  exact ⟨ha0, ha2, htheta0, hZ0, hs0, hsec0,
    sectorStateCount_three_not_tendsto_seven_eighths ha2, hs0_wit,
    not_tendsto_classicalAction_sub_riemannSiegelPhaseApprox_zero le_rfl,
    exists_hardyZ_sub_two_mul_sum_riemannSiegelSummand_le⟩

end Papers.arxiv_2308_11648
