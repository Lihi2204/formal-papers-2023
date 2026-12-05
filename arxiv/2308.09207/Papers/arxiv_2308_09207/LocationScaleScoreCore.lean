module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2308_09207.ScoreSubgaussian

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Independence.Integration

/-!
# Conditional Residual Score Calculus and Location–Scale Core Error Bounds

Deterministic and conditional-on-`D^{(n)}` core of Section 4.2.1, the Appendix C introduction,
and the pointwise estimated-residual score approximation underlying Appendix C.2 and C.4 of
Harvey Klyne and Rajen D. Shah, *Average partial effect estimation using double machine learning*
(`main_aos.tex`).

## Main declarations

- **Density derivative bounds under a Lipschitz score**:
  - `abs_deriv_le_of_abs_deriv_univariateScore_le`,
    `abs_deriv_deriv_le_of_abs_deriv_univariateScore_le`.
- **Estimated residual density & score (Jacobian-corrected)**:
  - `estResidualDensity`, `estResidualDensity_def`, `estResidualDensity_apply`,
    `estResidualDensity_pos`, `map_estResidual_eq_withDensity`,
    `integral_estResidualDensity_eq_one`,
    `differentiable_estResidualDensity`, `deriv_estResidualDensity`,
    `differentiable_deriv_estResidualDensity`, `deriv_deriv_estResidualDensity`.
  - `estResidualScore`, `estResidualScore_def`, `estResidualScore_apply`,
    `estResidualScore_eq_div`, `differentiable_estResidualScore`, `deriv_estResidualScore_eq`,
    `abs_deriv_estResidualScore_le`.
- **Known-family score error bound**:
  - `knownScore_sq_error_le` (`\label{thm:knownscoreestimation}` core).
- **Pointwise estimated residual score approximation bound**:
  - `pointwise_score_sub_estResidualScore_sq_le` (pointwise squared score error bound underlying
    `\label{lem:estimatedresidualscore}` and `\label{lem:estimatedresidualscore_locationonly}`).

## Source correspondence

- `main_aos.tex`:
  - Section 4.2.1: `knownScore_sq_error_le`.
  - Appendix C introduction (lines 1709–1734): `estResidualDensity`, `estResidualScore`,
    `map_estResidual_eq_withDensity`, `integral_estResidualDensity_eq_one`,
    `differentiable_estResidualDensity`, `deriv_estResidualDensity`,
    `differentiable_deriv_estResidualDensity`, `deriv_deriv_estResidualDensity`,
    `estResidualScore_eq_div`, `differentiable_estResidualScore`, `deriv_estResidualScore_eq`,
    `abs_deriv_estResidualScore_le`.
  - Appendix C.2 and Appendix C.4 pointwise Cauchy–Schwarz core:
    `pointwise_score_sub_estResidualScore_sq_le`.

## Formalization Notes

1. `main_aos.tex` lines 1721–1726 omit the change-of-variables Jacobian factor `1 + u_σ(z)` in
   the marginal density `p_{\hat\varepsilon}` of `(\varepsilon - u_m(Z)) / (1 + u_σ(Z))`. We define
   `estResidualDensity` with the true Jacobian `(1 + u_σ z)` and verify it via
   `map_estResidual_eq_withDensity`, `integral_estResidualDensity_eq_one`, and the score
   differentiation identities (`deriv_estResidualDensity`, `estResidualScore_eq_div`,
   `deriv_estResidualScore_eq`, `abs_deriv_estResidualScore_le`).
2. `pointwise_score_sub_estResidualScore_sq_le` incorporates the resulting Jacobian-corrected
   factors `(1 + C_σ)` and `((1 + C_σ) / (1 - C_σ)) ^ 2` under `C_σ < 1`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

/-! ### 1. Positive-Density Helpers and Derivative Bounds -/

section Helpers

private lemma integrable_of_integral_eq_one {p : ℝ → ℝ} (hint : ∫ x, p x = 1) :
    Integrable p volume := by
  by_contra h
  rw [integral_undef h] at hint
  exact zero_ne_one hint

private lemma sq_univariateScore_mul_le_of_abs_deriv_le {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (x : ℝ) :
    (univariateScore p x) ^ 2 * p x ≤ 4 * C * Real.sqrt (2 * C) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  set y : ℝ := (univariateScore p x) ^ 2 / (2 * C)
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hrat := exp_sub_le_density_ratio hp hp' hpos hC x (univariateScore p x / C)
  have hexp_arg : univariateScore p x / C * univariateScore p x -
      (univariateScore p x / C) ^ 2 / 2 * C = y := by
    dsimp [y]; field_simp [hC_pos.ne']; ring
  rw [hexp_arg, le_div_iff₀ (hpos x)] at hrat
  have hp_top := le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
    (x + univariateScore p x / C)
  have hy_exp : y ≤ Real.exp y := (lt_add_one y).le.trans (Real.add_one_le_exp y)
  have hpy : p x * y ≤ 2 * Real.sqrt (2 * C) := by
    calc p x * y ≤ p x * Real.exp y := mul_le_mul_of_nonneg_left hy_exp (hpos x).le
      _ ≤ Real.exp y * p x := by ring_nf; rfl
      _ ≤ p (x + univariateScore p x / C) := hrat
      _ ≤ 2 * Real.sqrt (2 * C) := hp_top
  calc (univariateScore p x) ^ 2 * p x = (2 * C) * (p x * y) := by
        dsimp [y]; field_simp [hC_pos.ne']
    _ ≤ (2 * C) * (2 * Real.sqrt (2 * C)) := mul_le_mul_of_nonneg_left hpy (by positivity)
    _ = 4 * C * Real.sqrt (2 * C) := by ring

/-- Uniform bound `|deriv p x| ≤ 4 * C` on the first derivative of a strictly positive,
unit-integral differentiable density `p` with differentiable `deriv p` whose score
`univariateScore p` satisfies `|deriv (univariateScore p) y| ≤ C` everywhere. -/
theorem abs_deriv_le_of_abs_deriv_univariateScore_le {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (x : ℝ) :
    |deriv p x| ≤ 4 * C := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hdp : deriv p x = univariateScore p x * p x := by
    rw [univariateScore_apply, div_mul_cancel₀ _ (hpos x).ne']
  rw [hdp, abs_mul, abs_of_pos (hpos x)]
  rcases le_or_gt |univariateScore p x| (Real.sqrt (2 * C)) with hle | hgt
  · have hp_x := le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hC x
    calc |univariateScore p x| * p x
        ≤ Real.sqrt (2 * C) * (2 * Real.sqrt (2 * C)) :=
          mul_le_mul hle hp_x (hpos x).le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (2 * C) * Real.sqrt (2 * C)) := by ring
      _ = 2 * (2 * C) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = 4 * C := by ring
  · have hsqrt_pos : 0 < Real.sqrt (2 * C) := Real.sqrt_pos.mpr (by positivity)
    have hsq := sq_univariateScore_mul_le_of_abs_deriv_le hp hp' hpos hint hC x
    have h1 : |univariateScore p x| * p x ≤
        ((univariateScore p x) ^ 2 / Real.sqrt (2 * C)) * p x := by
      refine mul_le_mul_of_nonneg_right ?_ (hpos x).le
      rw [le_div_iff₀ hsqrt_pos, ← sq_abs]
      nlinarith [abs_nonneg (univariateScore p x)]
    calc |univariateScore p x| * p x
        ≤ ((univariateScore p x) ^ 2 * p x) / Real.sqrt (2 * C) := by
          simpa only [div_mul_eq_mul_div] using h1
      _ ≤ (4 * C * Real.sqrt (2 * C)) / Real.sqrt (2 * C) :=
          div_le_div_of_nonneg_right hsq hsqrt_pos.le
      _ = 4 * C := mul_div_cancel_right₀ _ hsqrt_pos.ne'

/-- Uniform bound `|deriv (deriv p) x| ≤ 5 * C * (2 * Real.sqrt (2 * C))` on the second
derivative of a strictly positive, unit-integral differentiable density `p` with differentiable
`deriv p` whose score `univariateScore p` satisfies `|deriv (univariateScore p) y| ≤ C`
everywhere. -/
theorem abs_deriv_deriv_le_of_abs_deriv_univariateScore_le {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (x : ℝ) :
    |deriv (deriv p) x| ≤ 5 * C * (2 * Real.sqrt (2 * C)) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  rw [deriv_deriv_eq_univariateScore hp hp' hpos x, add_mul]
  have hp_x := le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hC x
  have hsq := sq_univariateScore_mul_le_of_abs_deriv_le hp hp' hpos hint hC x
  have h1 : |deriv (univariateScore p) x * p x| ≤ C * (2 * Real.sqrt (2 * C)) := by
    rw [abs_mul, abs_of_pos (hpos x)]
    exact mul_le_mul (hC x) hp_x (hpos x).le hC_pos.le
  have h2 : |(univariateScore p x) ^ 2 * p x| ≤ 4 * C * Real.sqrt (2 * C) := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le)]
    exact hsq
  calc |deriv (univariateScore p) x * p x + (univariateScore p x) ^ 2 * p x|
      ≤ |deriv (univariateScore p) x * p x| + |(univariateScore p x) ^ 2 * p x| := abs_add_le _ _
    _ ≤ C * (2 * Real.sqrt (2 * C)) + 4 * C * Real.sqrt (2 * C) := add_le_add h1 h2
    _ ≤ 5 * C * (2 * Real.sqrt (2 * C)) := by nlinarith [Real.sqrt_nonneg (2 * C)]

end Helpers

/-! ### 2. Jacobian-Corrected Estimated Residual Density and Score -/

section EstimatedResidualDensity

/-- True Jacobian-corrected marginal density of the estimated residual
`\hat\varepsilon = (\varepsilon - u_m(Z)) / (1 + u_σ(Z))` conditional on `D^{(n)}`:
`estResidualDensity μZ p_e u_m u_σ t = ∫ z, (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z) ∂μZ`.
-/
noncomputable def estResidualDensity {𝒵 : Type*} [MeasurableSpace 𝒵] (μZ : Measure 𝒵)
    (p_e : ℝ → ℝ) (u_m u_σ : 𝒵 → ℝ) (t : ℝ) : ℝ :=
  ∫ z, (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z) ∂μZ

/-- Definitional unfolding of `estResidualDensity`. -/
theorem estResidualDensity_def {𝒵 : Type*} [MeasurableSpace 𝒵] (μZ : Measure 𝒵)
    (p_e : ℝ → ℝ) (u_m u_σ : 𝒵 → ℝ) :
    estResidualDensity μZ p_e u_m u_σ =
      fun t ↦ ∫ z, (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z) ∂μZ := by
  rfl

/-- Pointwise evaluation of `estResidualDensity`. -/
@[simp, grind =]
theorem estResidualDensity_apply {𝒵 : Type*} [MeasurableSpace 𝒵] (μZ : Measure 𝒵)
    (p_e : ℝ → ℝ) (u_m u_σ : 𝒵 → ℝ) (t : ℝ) :
    estResidualDensity μZ p_e u_m u_σ t =
      ∫ z, (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z) ∂μZ := by
  rfl

private lemma integrable_estResidualDensity_integrand {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ : ℝ}
    (hp_meas : Measurable p_e) (hp_nonneg : ∀ x, 0 ≤ p_e x) (hp_bdd : ∀ x, p_e x ≤ M₀)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_pos : ∀ z, 0 < 1 + u_σ z)
    (huσ_int : Integrable (fun z ↦ 1 + u_σ z) μZ) (t : ℝ) :
    Integrable (fun z ↦ (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z)) μZ := by
  have hmeas : Measurable (fun z ↦ (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z)) :=
    (measurable_const.add huσ).mul
      (hp_meas.comp (((measurable_const.add huσ).mul_const t).add hum))
  refine Integrable.mono' (huσ_int.const_mul M₀) hmeas.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (huσ_pos z).le (hp_nonneg _)), mul_comm M₀]
  exact mul_le_mul_of_nonneg_left (hp_bdd _) (huσ_pos z).le

/-- Strict positivity `0 < estResidualDensity μZ p_e u_m u_σ t` when `p_e` is positive and bounded,
`1 + u_σ z > 0`, and `1 + u_σ` is `μZ`-integrable on a probability space. -/
theorem estResidualDensity_pos {𝒵 : Type*} [MeasurableSpace 𝒵] {μZ : Measure 𝒵}
    [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ : ℝ}
    (hp_meas : Measurable p_e) (hpos : ∀ x, 0 < p_e x) (hp_bdd : ∀ x, p_e x ≤ M₀)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_pos : ∀ z, 0 < 1 + u_σ z)
    (huσ_int : Integrable (fun z ↦ 1 + u_σ z) μZ) (t : ℝ) :
    0 < estResidualDensity μZ p_e u_m u_σ t := by
  have hint := integrable_estResidualDensity_integrand hp_meas (fun x ↦ (hpos x).le) hp_bdd
    hum huσ huσ_pos huσ_int t
  rw [estResidualDensity_apply, integral_pos_iff_support_of_nonneg
    (fun z ↦ mul_nonneg (huσ_pos z).le (hpos _).le) hint]
  have hsupp : Function.support (fun z ↦ (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z)) = univ := by
    ext z; simp [(huσ_pos z).ne', (hpos _).ne']
  rw [hsupp, measure_univ]
  exact one_pos

/-- Change-of-variables law identity: when `ε ~ volume.withDensity (ENNReal.ofReal ∘ p_e)` and
`Z ~ μZ` are independent, the estimated residual `(ε - u_m Z) / (1 + u_σ Z)` has exact Lebesgue
density `estResidualDensity μZ p_e u_m u_σ`. -/
theorem map_estResidual_eq_withDensity {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ}
    (hp_meas : Measurable p_e) (hp_nonneg : ∀ x, 0 ≤ p_e x) (hint : ∫ x, p_e x = 1)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_pos : ∀ z, 0 < 1 + u_σ z) :
    ((volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))).prod μZ).map
        (fun p : ℝ × 𝒵 ↦ (p.1 - u_m p.2) / (1 + u_σ p.2)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (estResidualDensity μZ p_e u_m u_σ t)) := by
  set μ_e := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
  have hint_p : Integrable p_e volume := integrable_of_integral_eq_one hint
  set T : ℝ × 𝒵 → ℝ := fun p ↦ (p.1 - u_m p.2) / (1 + u_σ p.2)
  have hT_meas : Measurable T :=
    (measurable_fst.sub (hum.comp measurable_snd)).div
      (measurable_const.add (huσ.comp measurable_snd))
  set F : ℝ → 𝒵 → ℝ := fun t z ↦ (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z)
  set madd : ℝ × 𝒵 → ℝ := fun p ↦ (1 + u_σ p.2) * p.1 + u_m p.2
  have hmadd : Measurable madd :=
    ((measurable_const.add (huσ.comp measurable_snd)).mul measurable_fst).add
      (hum.comp measurable_snd)
  have hF_meas : Measurable (Function.uncurry F) :=
    (measurable_const.add (huσ.comp measurable_snd)).mul (hp_meas.comp hmadd)
  have hF_nonneg : ∀ t z, 0 ≤ F t z := fun t z ↦ mul_nonneg (huσ_pos z).le (hp_nonneg _)
  have h_fiber : ∀ z : 𝒵, ∀ {s : Set ℝ}, MeasurableSet s →
      μ_e {e : ℝ | (e - u_m z) / (1 + u_σ z) ∈ s} =
        ∫⁻ t in s, ENNReal.ofReal (F t z) ∂volume := fun z {s} hs ↦ by
    have ha_pos : 0 < 1 + u_σ z := huσ_pos z
    let f : ℝ ≃ᵐ ℝ :=
      { toFun := fun t ↦ (1 + u_σ z) * t + u_m z
        invFun := fun e ↦ (e - u_m z) / (1 + u_σ z)
        left_inv := fun t ↦ by field_simp [ha_pos.ne']; ring
        right_inv := fun e ↦ by field_simp [ha_pos.ne']; ring
        measurable_toFun := (measurable_const.mul measurable_id).add_const _
        measurable_invFun := (measurable_id.sub_const _).div_const _ }
    have hf' : ∀ t, HasDerivAt f (1 + u_σ z) t := fun t ↦ by
      have h0 := ((hasDerivAt_id t).const_mul (1 + u_σ z)).add_const (u_m z)
      exact h0.congr_deriv (by ring)
    have hmap := f.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul' hs hf'
      (.of_forall hp_nonneg) hint_p
    have hset : {e : ℝ | (e - u_m z) / (1 + u_σ z) ∈ s} = f.symm ⁻¹' s := rfl
    have hint_Fz : Integrable (fun t ↦ F t z) volume := by
      have h1 : Integrable (fun t ↦ p_e (t + u_m z)) volume := hint_p.comp_add_right (u_m z)
      have h2 : Integrable (fun t ↦ p_e ((1 + u_σ z) * t + u_m z)) volume :=
        (integrable_comp_mul_left_iff (fun y ↦ p_e (y + u_m z)) ha_pos.ne').mpr h1
      exact h2.const_mul (1 + u_σ z)
    rw [hset, ← Measure.map_apply f.symm.measurable hs]
    change (μ_e.map f.symm) s = _
    rw [hmap]
    simp_rw [abs_of_pos ha_pos]
    have h_eq : (∫ t in s, F t z) = ∫ t in s, (1 + u_σ z) * p_e (f t) := rfl
    rw [← h_eq, ofReal_integral_eq_lintegral_ofReal hint_Fz.integrableOn
      (.of_forall fun t ↦ hF_nonneg t z)]
  have h_total : ∫⁻ t, (∫⁻ z, ENNReal.ofReal (F t z) ∂μZ) ∂volume = 1 := by
    have hswap : ∫⁻ t, (∫⁻ z, ENNReal.ofReal (F t z) ∂μZ) ∂volume =
        ∫⁻ z, (∫⁻ t, ENNReal.ofReal (F t z) ∂volume) ∂μZ :=
      lintegral_lintegral_swap hF_meas.ennreal_ofReal.aemeasurable
    have h_one : ∀ z, ∫⁻ t, ENNReal.ofReal (F t z) ∂volume = 1 := fun z ↦ by
      have h0 := h_fiber z MeasurableSet.univ
      rw [setLIntegral_univ] at h0
      have hpre : {e : ℝ | (e - u_m z) / (1 + u_σ z) ∈ (univ : Set ℝ)} = univ := rfl
      rw [← h0, hpre, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall hp_nonneg), hint,
        ENNReal.ofReal_one]
    simp only [hswap, h_one, lintegral_const, measure_univ, one_mul]
  have hae_fin : ∀ᵐ t ∂volume, ∫⁻ z, ENNReal.ofReal (F t z) ∂μZ < ⊤ := by
    refine ae_lt_top ?_ (by rw [h_total]; exact ENNReal.one_ne_top)
    exact (Measurable.lintegral_prod_right'
      (f := fun p : ℝ × 𝒵 ↦ ENNReal.ofReal (F p.1 p.2)) hF_meas.ennreal_ofReal)
  have hae_eq : (fun t ↦ ∫⁻ z, ENNReal.ofReal (F t z) ∂μZ) =ᵐ[volume]
      fun t ↦ ENNReal.ofReal (estResidualDensity μZ p_e u_m u_σ t) := by
    filter_upwards [hae_fin] with t ht
    have hFt_meas : Measurable (F t) := hF_meas.comp measurable_prodMk_left
    have hFt_int : Integrable (F t) μZ := by
      refine ⟨hFt_meas.aestronglyMeasurable, ?_⟩
      simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (hF_nonneg t _)] using ht
    rw [estResidualDensity_apply,
      ofReal_integral_eq_lintegral_ofReal hFt_int (.of_forall (hF_nonneg t))]
  ext s hs
  rw [Measure.map_apply hT_meas hs, Measure.prod_apply_symm (hT_meas hs)]
  have heq_fub : ∫⁻ z, μ_e {e | (e, z) ∈ T ⁻¹' s} ∂μZ =
      ∫⁻ z, ∫⁻ t in s, ENNReal.ofReal (F t z) ∂volume ∂μZ :=
    lintegral_congr fun z ↦ h_fiber z hs
  change (∫⁻ z, μ_e {e | (e, z) ∈ T ⁻¹' s} ∂μZ) = _
  rw [heq_fub]
  have hswap_s : ∫⁻ t in s, (∫⁻ z, ENNReal.ofReal (F t z) ∂μZ) ∂volume =
      ∫⁻ z, (∫⁻ t in s, ENNReal.ofReal (F t z) ∂volume) ∂μZ :=
    lintegral_lintegral_swap (μ := volume.restrict s) (ν := μZ)
      (f := fun t z ↦ ENNReal.ofReal (F t z))
      (hF_meas.ennreal_ofReal.aemeasurable.mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl))
  rw [← hswap_s, withDensity_apply _ hs]
  exact lintegral_congr_ae (ae_restrict_of_ae hae_eq)

/-- Unit normalization `∫ t, estResidualDensity μZ p_e u_m u_σ t = 1`. -/
theorem integral_estResidualDensity_eq_one {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ}
    (hp_meas : Measurable p_e) (hp_nonneg : ∀ x, 0 ≤ p_e x) (hint : ∫ x, p_e x = 1)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_pos : ∀ z, 0 < 1 + u_σ z) :
    ∫ t, estResidualDensity μZ p_e u_m u_σ t = 1 := by
  have hint_p : Integrable p_e volume := integrable_of_integral_eq_one hint
  set μ_e : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
  have hmap := map_estResidual_eq_withDensity (μZ := μZ) hp_meas hp_nonneg hint hum huσ huσ_pos
  have huniv : (volume.withDensity (fun t ↦ ENNReal.ofReal (estResidualDensity μZ p_e u_m u_σ t)))
      univ = 1 := by
    have hpre : (fun p : ℝ × 𝒵 ↦ (p.1 - u_m p.2) / (1 + u_σ p.2)) ⁻¹' univ = univ := rfl
    have hμe_univ : μ_e univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall hp_nonneg), hint,
        ENNReal.ofReal_one]
    have hT_meas : Measurable (fun p : ℝ × 𝒵 ↦ (p.1 - u_m p.2) / (1 + u_σ p.2)) :=
      (measurable_fst.sub (hum.comp measurable_snd)).div
        (measurable_const.add (huσ.comp measurable_snd))
    rw [← hmap, Measure.map_apply hT_meas MeasurableSet.univ, hpre,
      ← Set.univ_prod_univ, Measure.prod_prod, hμe_univ, measure_univ, mul_one]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hnonneg : ∀ t, 0 ≤ estResidualDensity μZ p_e u_m u_σ t := fun t ↦
    integral_nonneg fun z ↦ mul_nonneg (huσ_pos z).le (hp_nonneg _)
  have haesm : AEStronglyMeasurable (estResidualDensity μZ p_e u_m u_σ) volume := by
    have hm : StronglyMeasurable (fun tz : ℝ × 𝒵 ↦
        (1 + u_σ tz.2) * p_e ((1 + u_σ tz.2) * tz.1 + u_m tz.2)) :=
      ((measurable_const.add (huσ.comp measurable_snd)).mul
        (hp_meas.comp
          (((measurable_const.add (huσ.comp measurable_snd)).mul measurable_fst).add
            (hum.comp measurable_snd)))).stronglyMeasurable
    exact hm.integral_prod_right'.aestronglyMeasurable
  have hint_est : Integrable (estResidualDensity μZ p_e u_m u_σ) volume := by
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hnonneg), huniv]
    exact ENNReal.one_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint_est (.of_forall hnonneg),
    ← ENNReal.ofReal_one] at huniv
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) zero_le_one).mp huniv

private lemma hasDerivAt_estResidualDensity {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsFiniteMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ M₁ C_σ : ℝ}
    (hp : Differentiable ℝ p_e) (hp_bdd : ∀ x, |p_e x| ≤ M₀) (hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_bdd : ∀ z, |u_σ z| ≤ C_σ) (t₀ : ℝ) :
    HasDerivAt (estResidualDensity μZ p_e u_m u_σ)
      (∫ z, (1 + u_σ z) ^ 2 * deriv p_e ((1 + u_σ z) * t₀ + u_m z) ∂μZ) t₀ := by
  set B_σ : ℝ := max 0 (1 + C_σ)
  have hCσ0 : 0 ≤ B_σ := le_max_left 0 (1 + C_σ)
  have h1u_le : ∀ z, |1 + u_σ z| ≤ B_σ := fun z ↦
    (abs_add_le 1 (u_σ z)).trans
      (by rw [abs_one]; exact (add_le_add_right (huσ_bdd z) 1).trans (le_max_right _ _))
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hp_bdd 0)
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans (hp'_bdd 0)
  set F : ℝ → 𝒵 → ℝ := fun t z ↦ (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z)
  set F' : ℝ → 𝒵 → ℝ := fun t z ↦ (1 + u_σ z) ^ 2 * deriv p_e ((1 + u_σ z) * t + u_m z)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μZ := Eventually.of_forall fun t ↦
    ((measurable_const.add huσ).mul
      (hp.continuous.measurable.comp (((measurable_const.add huσ).mul_const t).add hum))
      ).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μZ := by
    refine Integrable.mono' ((integrable_const (B_σ * M₀)))
      (((measurable_const.add huσ).mul
        (hp.continuous.measurable.comp (((measurable_const.add huσ).mul_const t₀).add hum))
        ).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [F]
    rw [abs_mul]
    exact mul_le_mul (h1u_le z) (hp_bdd _) (abs_nonneg _) hCσ0
  have hF'_meas : AEStronglyMeasurable (F' t₀) μZ :=
    (((measurable_const.add huσ).pow_const 2).mul
      ((measurable_deriv p_e).comp (((measurable_const.add huσ).mul_const t₀).add hum))
      ).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂μZ, ∀ t ∈ univ, ‖F' t z‖ ≤ B_σ ^ 2 * M₁ := .of_forall fun z t _ ↦ by
    rw [Real.norm_eq_abs]; dsimp only [F']
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h1u_le z) 2) (hp'_bdd _) (abs_nonneg _)
      (sq_nonneg _)
  have h_diff : ∀ᵐ z ∂μZ, ∀ t ∈ univ, HasDerivAt (F · z) (F' t z) t := .of_forall fun z t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 + u_σ z) * s + u_m z) (1 + u_σ z) t := by
      have h0 := ((hasDerivAt_id t).const_mul (1 + u_σ z)).add_const (u_m z)
      exact h0.congr_deriv (by ring)
    have hcomp := ((hp ((1 + u_σ z) * t + u_m z)).hasDerivAt.comp t hlin).const_mul (1 + u_σ z)
    exact hcomp.congr_deriv (by dsimp only [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem hF_meas hF_int hF'_meas
    h_bound (integrable_const _) h_diff).2

/-- Differentiability of `estResidualDensity μZ p_e u_m u_σ` when `p_e` is differentiable and
bounded with bounded derivative and `u_σ` is bounded. -/
theorem differentiable_estResidualDensity {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsFiniteMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ M₁ C_σ : ℝ}
    (hp : Differentiable ℝ p_e) (hp_bdd : ∀ x, |p_e x| ≤ M₀) (hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_bdd : ∀ z, |u_σ z| ≤ C_σ) :
    Differentiable ℝ (estResidualDensity μZ p_e u_m u_σ) := fun t ↦
  (hasDerivAt_estResidualDensity hp hp_bdd hp'_bdd hum huσ huσ_bdd t).differentiableAt

/-- Derivative under the integral sign for `estResidualDensity`:
`deriv (estResidualDensity μZ p_e u_m u_σ) t =`
`∫ z, (1 + u_σ z) ^ 2 * deriv p_e ((1 + u_σ z) * t + u_m z) ∂μZ`. -/
theorem deriv_estResidualDensity {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsFiniteMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ M₁ C_σ : ℝ}
    (hp : Differentiable ℝ p_e) (hp_bdd : ∀ x, |p_e x| ≤ M₀) (hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_bdd : ∀ z, |u_σ z| ≤ C_σ) (t : ℝ) :
    deriv (estResidualDensity μZ p_e u_m u_σ) t =
      ∫ z, (1 + u_σ z) ^ 2 * deriv p_e ((1 + u_σ z) * t + u_m z) ∂μZ :=
  (hasDerivAt_estResidualDensity hp hp_bdd hp'_bdd hum huσ huσ_bdd t).deriv

private lemma hasDerivAt_deriv_estResidualDensity {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsFiniteMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ M₁ M₂ C_σ : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hp_bdd : ∀ x, |p_e x| ≤ M₀) (hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁)
    (hp''_bdd : ∀ x, |deriv (deriv p_e) x| ≤ M₂)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_bdd : ∀ z, |u_σ z| ≤ C_σ) (t₀ : ℝ) :
    HasDerivAt (deriv (estResidualDensity μZ p_e u_m u_σ))
      (∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) ((1 + u_σ z) * t₀ + u_m z) ∂μZ) t₀ := by
  have heq : deriv (estResidualDensity μZ p_e u_m u_σ) = fun t ↦
      ∫ z, (1 + u_σ z) ^ 2 * deriv p_e ((1 + u_σ z) * t + u_m z) ∂μZ :=
    funext (deriv_estResidualDensity hp hp_bdd hp'_bdd hum huσ huσ_bdd)
  rw [heq]
  set B_σ : ℝ := max 0 (1 + C_σ)
  have hCσ0 : 0 ≤ B_σ := le_max_left 0 (1 + C_σ)
  have h1u_le : ∀ z, |1 + u_σ z| ≤ B_σ := fun z ↦
    (abs_add_le 1 (u_σ z)).trans
      (by rw [abs_one]; exact (add_le_add_right (huσ_bdd z) 1).trans (le_max_right _ _))
  have hM1 : 0 ≤ M₁ := (abs_nonneg _).trans (hp'_bdd 0)
  have hM2 : 0 ≤ M₂ := (abs_nonneg _).trans (hp''_bdd 0)
  set F : ℝ → 𝒵 → ℝ := fun t z ↦ (1 + u_σ z) ^ 2 * deriv p_e ((1 + u_σ z) * t + u_m z)
  set F' : ℝ → 𝒵 → ℝ := fun t z ↦ (1 + u_σ z) ^ 3 * deriv (deriv p_e) ((1 + u_σ z) * t + u_m z)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μZ := Eventually.of_forall fun t ↦
    (((measurable_const.add huσ).pow_const 2).mul
      (hp'.continuous.measurable.comp (((measurable_const.add huσ).mul_const t).add hum))
      ).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μZ := by
    refine Integrable.mono' (integrable_const (B_σ ^ 2 * M₁))
      (((measurable_const.add huσ).pow_const 2).mul
        (hp'.continuous.measurable.comp (((measurable_const.add huσ).mul_const t₀).add hum))
        ).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [F]
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h1u_le z) 2) (hp'_bdd _) (abs_nonneg _)
      (sq_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t₀) μZ :=
    (((measurable_const.add huσ).pow_const 3).mul
      ((measurable_deriv (deriv p_e)).comp
        (((measurable_const.add huσ).mul_const t₀).add hum))).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂μZ, ∀ t ∈ univ, ‖F' t z‖ ≤ B_σ ^ 3 * M₂ := .of_forall fun z t _ ↦ by
    rw [Real.norm_eq_abs]; dsimp only [F']
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h1u_le z) 3) (hp''_bdd _) (abs_nonneg _)
      (pow_nonneg hCσ0 3)
  have h_diff : ∀ᵐ z ∂μZ, ∀ t ∈ univ, HasDerivAt (F · z) (F' t z) t := .of_forall fun z t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 + u_σ z) * s + u_m z) (1 + u_σ z) t := by
      have h0 := ((hasDerivAt_id t).const_mul (1 + u_σ z)).add_const (u_m z)
      exact h0.congr_deriv (by ring)
    have hcomp := ((hp' ((1 + u_σ z) * t + u_m z)).hasDerivAt.comp t hlin).const_mul
      ((1 + u_σ z) ^ 2)
    exact hcomp.congr_deriv (by dsimp only [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem hF_meas hF_int hF'_meas
    h_bound (integrable_const _) h_diff).2

/-- Differentiability of `deriv (estResidualDensity μZ p_e u_m u_σ)`. -/
theorem differentiable_deriv_estResidualDensity {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsFiniteMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ M₁ M₂ C_σ : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hp_bdd : ∀ x, |p_e x| ≤ M₀) (hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁)
    (hp''_bdd : ∀ x, |deriv (deriv p_e) x| ≤ M₂)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_bdd : ∀ z, |u_σ z| ≤ C_σ) :
    Differentiable ℝ (deriv (estResidualDensity μZ p_e u_m u_σ)) := fun t ↦
  (hasDerivAt_deriv_estResidualDensity hp hp' hp_bdd hp'_bdd hp''_bdd hum huσ huσ_bdd t
    ).differentiableAt

/-- Second derivative under the integral sign for `estResidualDensity`:
`deriv (deriv (estResidualDensity μZ p_e u_m u_σ)) t =`
`∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) ((1 + u_σ z) * t + u_m z) ∂μZ`. -/
theorem deriv_deriv_estResidualDensity {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsFiniteMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ M₁ M₂ C_σ : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hp_bdd : ∀ x, |p_e x| ≤ M₀) (hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁)
    (hp''_bdd : ∀ x, |deriv (deriv p_e) x| ≤ M₂)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_bdd : ∀ z, |u_σ z| ≤ C_σ) (t : ℝ) :
    deriv (deriv (estResidualDensity μZ p_e u_m u_σ)) t =
      ∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) ((1 + u_σ z) * t + u_m z) ∂μZ :=
  (hasDerivAt_deriv_estResidualDensity hp hp' hp_bdd hp'_bdd hp''_bdd hum huσ huσ_bdd t).deriv

/-- Score function `ρ_{\hat\varepsilon} = univariateScore (estResidualDensity μZ p_e u_m u_σ)` of
the estimated residual density. -/
noncomputable def estResidualScore {𝒵 : Type*} [MeasurableSpace 𝒵] (μZ : Measure 𝒵)
    (p_e : ℝ → ℝ) (u_m u_σ : 𝒵 → ℝ) (t : ℝ) : ℝ :=
  univariateScore (estResidualDensity μZ p_e u_m u_σ) t

/-- Definitional unfolding of `estResidualScore`. -/
theorem estResidualScore_def {𝒵 : Type*} [MeasurableSpace 𝒵] (μZ : Measure 𝒵)
    (p_e : ℝ → ℝ) (u_m u_σ : 𝒵 → ℝ) :
    estResidualScore μZ p_e u_m u_σ = univariateScore (estResidualDensity μZ p_e u_m u_σ) := by
  rfl

/-- Pointwise evaluation of `estResidualScore`. -/
@[simp, grind =]
theorem estResidualScore_apply {𝒵 : Type*} [MeasurableSpace 𝒵] (μZ : Measure 𝒵)
    (p_e : ℝ → ℝ) (u_m u_σ : 𝒵 → ℝ) (t : ℝ) :
    estResidualScore μZ p_e u_m u_σ t = univariateScore (estResidualDensity μZ p_e u_m u_σ) t := by
  rfl

/-- Ratio-of-integrals formula for `estResidualScore`. -/
theorem estResidualScore_eq_div {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsFiniteMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ M₁ C_σ : ℝ}
    (hp : Differentiable ℝ p_e) (hp_bdd : ∀ x, |p_e x| ≤ M₀) (hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_bdd : ∀ z, |u_σ z| ≤ C_σ) (t : ℝ) :
    estResidualScore μZ p_e u_m u_σ t =
      (∫ z, (1 + u_σ z) ^ 2 * deriv p_e ((1 + u_σ z) * t + u_m z) ∂μZ) /
        (∫ z, (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z) ∂μZ) := by
  rw [estResidualScore_apply, univariateScore_apply,
    deriv_estResidualDensity hp hp_bdd hp'_bdd hum huσ huσ_bdd t, estResidualDensity_apply]

/-- Differentiability of `estResidualScore μZ p_e u_m u_σ` on `ℝ` when `C_σ < 1` and `p_e` is
strictly positive, `C²`, bounded with bounded first and second derivatives. -/
theorem differentiable_estResidualScore {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ}
    {M₀ M₁ M₂ C_σ : ℝ} (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hp_bdd : ∀ x, |p_e x| ≤ M₀) (hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁)
    (hp''_bdd : ∀ x, |deriv (deriv p_e) x| ≤ M₂)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_bdd : ∀ z, |u_σ z| ≤ C_σ)
    (hCσ_lt : C_σ < 1) :
    Differentiable ℝ (estResidualScore μZ p_e u_m u_σ) := by
  rw [estResidualScore_def]
  have huσ_pos : ∀ z, 0 < 1 + u_σ z := fun z ↦ by
    have h1 := neg_le_of_abs_le (huσ_bdd z)
    linarith
  have huσ_int : Integrable (fun z ↦ 1 + u_σ z) μZ :=
    (integrable_const (1 : ℝ)).add (Integrable.of_bound huσ.aestronglyMeasurable C_σ
      (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using huσ_bdd z))
  exact differentiable_univariateScore
    (differentiable_estResidualDensity hp hp_bdd hp'_bdd hum huσ huσ_bdd)
    (differentiable_deriv_estResidualDensity hp hp' hp_bdd hp'_bdd hp''_bdd hum huσ huσ_bdd)
    (estResidualDensity_pos hp.continuous.measurable hpos (fun x ↦ (le_abs_self _).trans (hp_bdd x))
      hum huσ huσ_pos huσ_int)

/-- Derivative formula for `estResidualScore μZ p_e u_m u_σ`. -/
theorem deriv_estResidualScore_eq {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ}
    {M₀ M₁ M₂ C_σ : ℝ} (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hp_bdd : ∀ x, |p_e x| ≤ M₀) (hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁)
    (hp''_bdd : ∀ x, |deriv (deriv p_e) x| ≤ M₂)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (huσ_bdd : ∀ z, |u_σ z| ≤ C_σ)
    (hCσ_lt : C_σ < 1) (t : ℝ) :
    deriv (estResidualScore μZ p_e u_m u_σ) t =
      (∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) ((1 + u_σ z) * t + u_m z) ∂μZ) /
          estResidualDensity μZ p_e u_m u_σ t -
        (estResidualScore μZ p_e u_m u_σ t) ^ 2 := by
  have huσ_pos : ∀ z, 0 < 1 + u_σ z := fun z ↦ by linarith [neg_le_of_abs_le (huσ_bdd z)]
  have huσ_int : Integrable (fun z ↦ 1 + u_σ z) μZ :=
    (integrable_const (1 : ℝ)).add (Integrable.of_bound huσ.aestronglyMeasurable C_σ
      (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using huσ_bdd z))
  rw [estResidualScore_def, deriv_univariateScore
    (differentiable_estResidualDensity hp hp_bdd hp'_bdd hum huσ huσ_bdd)
    (differentiable_deriv_estResidualDensity hp hp' hp_bdd hp'_bdd hp''_bdd hum huσ huσ_bdd)
    (estResidualDensity_pos hp.continuous.measurable hpos (fun x ↦ (le_abs_self _).trans (hp_bdd x))
      hum huσ huσ_pos huσ_int) t,
    deriv_deriv_estResidualDensity hp hp' hp_bdd hp'_bdd hp''_bdd hum huσ huσ_bdd t]

/-- Pointwise derivative bound for `estResidualScore` under a `C_ρ`-Lipschitz score assumption on
`p_e` and `C_σ < 1`. -/
theorem abs_deriv_estResidualScore_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ}
    {C_ρ C_m C_σ : ℝ} (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hum : Measurable u_m) (huσ : Measurable u_σ)
    (hCm : ∀ z, |u_m z| ≤ C_m) (hCσ : ∀ z, |u_σ z| ≤ C_σ) (hCσ_lt : C_σ < 1) (t : ℝ) :
    |deriv (estResidualScore μZ p_e u_m u_σ) t| ≤
      (1 + C_σ) ^ 2 * (C_ρ + 2 * (|univariateScore p_e t| + C_ρ * C_σ * |t| + C_ρ * C_m) ^ 2) := by
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have hne : Nonempty 𝒵 := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact absurd (measure_univ (μ := μZ)) (by simp [Measure.eq_zero_of_isEmpty μZ])
  obtain ⟨z₀⟩ := hne
  have hCm0 : 0 ≤ C_m := (abs_nonneg _).trans (hCm z₀)
  have hCσ0 : 0 ≤ C_σ := (abs_nonneg _).trans (hCσ z₀)
  set M₀ := 2 * Real.sqrt (2 * C_ρ)
  set M₁ := 4 * C_ρ
  set M₂ := 5 * C_ρ * (2 * Real.sqrt (2 * C_ρ))
  have hp_bdd : ∀ x, |p_e x| ≤ M₀ := fun x ↦ by
    rw [abs_of_pos (hpos x)]
    exact le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ x
  have hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁ :=
    abs_deriv_le_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have hp''_bdd : ∀ x, |deriv (deriv p_e) x| ≤ M₂ :=
    abs_deriv_deriv_le_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have huσ_pos : ∀ z, 0 < 1 + u_σ z := fun z ↦ by linarith [neg_le_of_abs_le (hCσ z)]
  have huσ_le : ∀ z, 1 + u_σ z ≤ 1 + C_σ := fun z ↦ by linarith [le_of_abs_le (hCσ z)]
  have huσ_int : Integrable (fun z ↦ 1 + u_σ z) μZ :=
    (integrable_const (1 : ℝ)).add (Integrable.of_bound huσ.aestronglyMeasurable C_σ
      (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hCσ z))
  have hden_pos : 0 < estResidualDensity μZ p_e u_m u_σ t :=
    estResidualDensity_pos hp.continuous.measurable hpos
      (fun x ↦ (le_abs_self _).trans (hp_bdd x)) hum huσ huσ_pos huσ_int t
  set g : 𝒵 → ℝ := fun z ↦ (1 + u_σ z) * t + u_m z
  set w : 𝒵 → ℝ := fun z ↦ (1 + u_σ z) * p_e (g z)
  have hw_pos : ∀ z, 0 < w z := fun z ↦ mul_pos (huσ_pos z) (hpos (g z))
  have hw_int : Integrable w μZ :=
    integrable_estResidualDensity_integrand hp.continuous.measurable (fun x ↦ (hpos x).le)
      (fun x ↦ (le_abs_self _).trans (hp_bdd x)) hum huσ huσ_pos huσ_int t
  have hw_eq : ∫ z, w z ∂μZ = estResidualDensity μZ p_e u_m u_σ t := rfl
  set S : ℝ := |univariateScore p_e t| + C_ρ * C_σ * |t| + C_ρ * C_m
  have hS_nonneg : 0 ≤ S := by dsimp [S]; positivity
  have hρ_g : ∀ z, |univariateScore p_e (g z)| ≤ S := fun z ↦ by
    have hdiff := abs_univariateScore_sub_le hp hp' hpos hCρ (g z) t
    have hgt : g z - t = u_σ z * t + u_m z := by dsimp [g]; ring
    rw [hgt] at hdiff
    have htri1 : |univariateScore p_e (g z)| ≤
        |univariateScore p_e (g z) - univariateScore p_e t| + |univariateScore p_e t| := by
      simpa using abs_add_le (univariateScore p_e (g z) - univariateScore p_e t)
        (univariateScore p_e t)
    have htri2 : |u_σ z * t + u_m z| ≤ C_σ * |t| + C_m := by
      calc |u_σ z * t + u_m z| ≤ |u_σ z| * |t| + |u_m z| := by
            simpa only [abs_mul] using abs_add_le (u_σ z * t) (u_m z)
        _ ≤ C_σ * |t| + C_m := add_le_add (mul_le_mul_of_nonneg_right (hCσ z) (abs_nonneg t))
            (hCm z)
    have hCρ_tri : C_ρ * |u_σ z * t + u_m z| ≤ C_ρ * (C_σ * |t| + C_m) :=
      mul_le_mul_of_nonneg_left htri2 hCρ_pos.le
    dsimp [S]; linarith
  have hnum2_int : Integrable (fun z ↦ (1 + u_σ z) ^ 3 * deriv (deriv p_e) (g z)) μZ :=
    Integrable.of_bound
      ((((measurable_const.add huσ).pow_const 3).mul ((measurable_deriv (deriv p_e)).comp
        (((measurable_const.add huσ).mul_const t).add hum))).aestronglyMeasurable)
      ((1 + C_σ) ^ 3 * M₂) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (huσ_pos z)]
        exact mul_le_mul (pow_le_pow_left₀ (huσ_pos z).le (huσ_le z) 3) (hp''_bdd _)
          (abs_nonneg _) (by positivity))
  have hnum1_int : Integrable (fun z ↦ (1 + u_σ z) ^ 2 * deriv p_e (g z)) μZ :=
    Integrable.of_bound
      ((((measurable_const.add huσ).pow_const 2).mul (hp'.continuous.measurable.comp
        (((measurable_const.add huσ).mul_const t).add hum))).aestronglyMeasurable)
      ((1 + C_σ) ^ 2 * M₁) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (huσ_pos z)]
        exact mul_le_mul (pow_le_pow_left₀ (huσ_pos z).le (huσ_le z) 2) (hp'_bdd _)
          (abs_nonneg _) (by positivity))
  have hterm1 : |∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) (g z) ∂μZ| /
      estResidualDensity μZ p_e u_m u_σ t ≤ (1 + C_σ) ^ 2 * (C_ρ + S ^ 2) := by
    rw [div_le_iff₀ hden_pos, ← hw_eq, mul_comm ((1 + C_σ) ^ 2 * (C_ρ + S ^ 2)),
      ← integral_mul_const]
    calc |∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) (g z) ∂μZ|
        ≤ ∫ z, |(1 + u_σ z) ^ 3 * deriv (deriv p_e) (g z)| ∂μZ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, w z * ((1 + C_σ) ^ 2 * (C_ρ + S ^ 2)) ∂μZ := by
          refine integral_mono hnum2_int.abs (hw_int.mul_const _) fun z ↦ ?_
          rw [deriv_deriv_eq_univariateScore hp hp' hpos (g z)]
          have heq_w : (1 + u_σ z) ^ 3 * ((deriv (univariateScore p_e) (g z) +
              (univariateScore p_e (g z)) ^ 2) * p_e (g z)) =
              w z * ((1 + u_σ z) ^ 2 * (deriv (univariateScore p_e) (g z) +
                (univariateScore p_e (g z)) ^ 2)) := by
            dsimp [w]; ring
          rw [heq_w, abs_mul, abs_of_pos (hw_pos z)]
          refine mul_le_mul_of_nonneg_left ?_ (hw_pos z).le
          rw [abs_mul, abs_pow, abs_of_pos (huσ_pos z)]
          have h1u2 : (1 + u_σ z) ^ 2 ≤ (1 + C_σ) ^ 2 :=
            pow_le_pow_left₀ (huσ_pos z).le (huσ_le z) 2
          have hsq : (univariateScore p_e (g z)) ^ 2 ≤ S ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hρ_g z) 2
          have hsum : |deriv (univariateScore p_e) (g z) + (univariateScore p_e (g z)) ^ 2| ≤
              C_ρ + S ^ 2 :=
            (abs_add_le _ _).trans (by
              rw [abs_of_nonneg (sq_nonneg (univariateScore p_e (g z)))]
              exact add_le_add (hCρ (g z)) hsq)
          exact mul_le_mul h1u2 hsum (abs_nonneg _) (by positivity)
  have hterm2 : (estResidualScore μZ p_e u_m u_σ t) ^ 2 ≤ (1 + C_σ) ^ 2 * S ^ 2 := by
    have habs : |estResidualScore μZ p_e u_m u_σ t| ≤ (1 + C_σ) * S := by
      have hden_abs : |∫ z, (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z) ∂μZ| =
          estResidualDensity μZ p_e u_m u_σ t := by
        rw [← estResidualDensity_apply, abs_of_pos hden_pos]
      rw [estResidualScore_eq_div hp hp_bdd hp'_bdd hum huσ hCσ t, abs_div, hden_abs,
        div_le_iff₀ hden_pos, ← hw_eq, mul_comm ((1 + C_σ) * S), ← integral_mul_const]
      calc |∫ z, (1 + u_σ z) ^ 2 * deriv p_e (g z) ∂μZ|
          ≤ ∫ z, |(1 + u_σ z) ^ 2 * deriv p_e (g z)| ∂μZ := abs_integral_le_integral_abs
        _ ≤ ∫ z, w z * ((1 + C_σ) * S) ∂μZ := by
            refine integral_mono hnum1_int.abs (hw_int.mul_const _) fun z ↦ ?_
            have hdp : deriv p_e (g z) = univariateScore p_e (g z) * p_e (g z) := by
              rw [univariateScore_apply, div_mul_cancel₀ _ (hpos (g z)).ne']
            have heq_w : (1 + u_σ z) ^ 2 * deriv p_e (g z) =
                w z * ((1 + u_σ z) * univariateScore p_e (g z)) := by
              rw [hdp]; dsimp [w]; ring
            rw [heq_w, abs_mul, abs_of_pos (hw_pos z)]
            refine mul_le_mul_of_nonneg_left ?_ (hw_pos z).le
            rw [abs_mul, abs_of_pos (huσ_pos z)]
            exact mul_le_mul (huσ_le z) (hρ_g z) (abs_nonneg _) (by linarith)
    calc (estResidualScore μZ p_e u_m u_σ t) ^ 2
        = |estResidualScore μZ p_e u_m u_σ t| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 + C_σ) * S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (1 + C_σ) ^ 2 * S ^ 2 := by ring
  rw [deriv_estResidualScore_eq hp hp' hpos hp_bdd hp'_bdd hp''_bdd hum huσ hCσ hCσ_lt t]
  have htri : |(∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) (g z) ∂μZ) /
      estResidualDensity μZ p_e u_m u_σ t - (estResidualScore μZ p_e u_m u_σ t) ^ 2| ≤
      |∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) (g z) ∂μZ| /
        estResidualDensity μZ p_e u_m u_σ t + (estResidualScore μZ p_e u_m u_σ t) ^ 2 := by
    calc |(∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) (g z) ∂μZ) /
            estResidualDensity μZ p_e u_m u_σ t - (estResidualScore μZ p_e u_m u_σ t) ^ 2|
        ≤ |(∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) (g z) ∂μZ) /
            estResidualDensity μZ p_e u_m u_σ t| + |(estResidualScore μZ p_e u_m u_σ t) ^ 2| :=
          abs_sub _ _
      _ = |∫ z, (1 + u_σ z) ^ 3 * deriv (deriv p_e) (g z) ∂μZ| /
            estResidualDensity μZ p_e u_m u_σ t + (estResidualScore μZ p_e u_m u_σ t) ^ 2 := by
          rw [abs_div, abs_of_pos hden_pos,
            abs_of_nonneg (sq_nonneg (estResidualScore μZ p_e u_m u_σ t))]
  linarith

end EstimatedResidualDensity

/-! ### 3. Known-Family Conditional Score Error Bound -/

section KnownFamily

private lemma sq_knownScore_term1 {ρ_e : ℝ → ℝ} {c_σ σ_P u_m C_ρ e : ℝ}
    (hcσ : 0 < c_σ) (hσ_ge : c_σ ≤ σ_P) (hCρ0 : 0 ≤ C_ρ)
    (hρ_lip : ∀ x y, |ρ_e x - ρ_e y| ≤ C_ρ * |x - y|) :
    (σ_P⁻¹ * (ρ_e e - ρ_e (e - u_m))) ^ 2 ≤ (C_ρ / c_σ) ^ 2 * u_m ^ 2 := by
  have hσ_pos : 0 < σ_P := hcσ.trans_le hσ_ge
  have habs : |σ_P⁻¹ * (ρ_e e - ρ_e (e - u_m))| ≤ (C_ρ / c_σ) * |u_m| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
    have hlip := hρ_lip e (e - u_m)
    rw [show e - (e - u_m) = u_m by ring] at hlip
    calc σ_P⁻¹ * |ρ_e e - ρ_e (e - u_m)|
        ≤ σ_P⁻¹ * (C_ρ * |u_m|) := mul_le_mul_of_nonneg_left hlip (inv_pos.mpr hσ_pos).le
      _ = (C_ρ / σ_P) * |u_m| := by ring
      _ ≤ (C_ρ / c_σ) * |u_m| :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hCρ0 hcσ hσ_ge) (abs_nonneg _)
  calc (σ_P⁻¹ * (ρ_e e - ρ_e (e - u_m))) ^ 2
      = |σ_P⁻¹ * (ρ_e e - ρ_e (e - u_m))| ^ 2 := (sq_abs _).symm
    _ ≤ ((C_ρ / c_σ) * |u_m|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (C_ρ / c_σ) ^ 2 * u_m ^ 2 := by rw [mul_pow, sq_abs]

private lemma sq_knownScore_term2 {ρ_e : ℝ → ℝ} {c_σ σ_P hatσ u_m u_σ M C_ρ e : ℝ}
    (hcσ : 0 < c_σ) (hσ_ge : c_σ ≤ σ_P) (hhatσ_pos : 0 < hatσ) (hhatσ_inv : hatσ⁻¹ ≤ M / c_σ)
    (hum_bdd : |u_m| ≤ M) (huσ_eq : u_σ = (hatσ - σ_P) / σ_P) (hCρ0 : 0 ≤ C_ρ)
    (hρ_lip : ∀ x y, |ρ_e x - ρ_e y| ≤ C_ρ * |x - y|) :
    (σ_P⁻¹ * (ρ_e (e - u_m) - ρ_e ((σ_P / hatσ) * (e - u_m)))) ^ 2 ≤
      2 * C_ρ ^ 2 * (M / c_σ) ^ 2 * (e ^ 2 + M ^ 2) * u_σ ^ 2 := by
  have hσ_pos : 0 < σ_P := hcσ.trans_le hσ_ge
  have hdiff_arg : (e - u_m) - (σ_P / hatσ) * (e - u_m) =
      (u_σ * (σ_P / hatσ)) * (e - u_m) := by
    rw [huσ_eq]; field_simp [hσ_pos.ne', hhatσ_pos.ne']
  have hlip := hρ_lip (e - u_m) ((σ_P / hatσ) * (e - u_m))
  rw [hdiff_arg, abs_mul, abs_mul, abs_of_pos (div_pos hσ_pos hhatσ_pos)] at hlip
  have habs : |σ_P⁻¹ * (ρ_e (e - u_m) - ρ_e ((σ_P / hatσ) * (e - u_m)))| ≤
      C_ρ * (M / c_σ) * |e - u_m| * |u_σ| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
    have h1 : σ_P⁻¹ * (C_ρ * (|u_σ| * (σ_P / hatσ) * |e - u_m|)) =
        C_ρ * hatσ⁻¹ * |e - u_m| * |u_σ| := by
      field_simp [hσ_pos.ne', hhatσ_pos.ne']
    calc σ_P⁻¹ * |ρ_e (e - u_m) - ρ_e ((σ_P / hatσ) * (e - u_m))|
        ≤ σ_P⁻¹ * (C_ρ * (|u_σ| * (σ_P / hatσ) * |e - u_m|)) :=
          mul_le_mul_of_nonneg_left hlip (inv_pos.mpr hσ_pos).le
      _ = C_ρ * hatσ⁻¹ * |e - u_m| * |u_σ| := h1
      _ ≤ C_ρ * (M / c_σ) * |e - u_m| * |u_σ| := by gcongr
  have heu_sq : (e - u_m) ^ 2 ≤ 2 * (e ^ 2 + M ^ 2) := by
    have hum_sq : u_m ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hum_bdd 2
    nlinarith [sq_nonneg (e + u_m)]
  calc (σ_P⁻¹ * (ρ_e (e - u_m) - ρ_e ((σ_P / hatσ) * (e - u_m)))) ^ 2
      = |σ_P⁻¹ * (ρ_e (e - u_m) - ρ_e ((σ_P / hatσ) * (e - u_m)))| ^ 2 := (sq_abs _).symm
    _ ≤ (C_ρ * (M / c_σ) * |e - u_m| * |u_σ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = C_ρ ^ 2 * (M / c_σ) ^ 2 * (e - u_m) ^ 2 * u_σ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    _ ≤ C_ρ ^ 2 * (M / c_σ) ^ 2 * (2 * (e ^ 2 + M ^ 2)) * u_σ ^ 2 := by gcongr
    _ = 2 * C_ρ ^ 2 * (M / c_σ) ^ 2 * (e ^ 2 + M ^ 2) * u_σ ^ 2 := by ring

private lemma sq_knownScore_term3 {ρ_e : ℝ → ℝ} {c_σ σ_P hatσ u_m u_σ M C_ρ e : ℝ}
    (hcσ : 0 < c_σ) (hσ_ge : c_σ ≤ σ_P) (hhatσ_pos : 0 < hatσ) (hhatσ_inv : hatσ⁻¹ ≤ M / c_σ)
    (hσ_ratio : σ_P / hatσ ≤ M) (hum_bdd : |u_m| ≤ M) (huσ_eq : u_σ = (hatσ - σ_P) / σ_P)
    (hCρ0 : 0 ≤ C_ρ) (hρ_lip : ∀ x y, |ρ_e x - ρ_e y| ≤ C_ρ * |x - y|) :
    ((σ_P⁻¹ - hatσ⁻¹) * ρ_e ((σ_P / hatσ) * (e - u_m))) ^ 2 ≤
      (M / c_σ) ^ 2 * (2 * ρ_e e ^ 2 + 4 * C_ρ ^ 2 * (M + 1) ^ 2 * (e ^ 2 + M ^ 2)) *
        u_σ ^ 2 := by
  have hσ_pos : 0 < σ_P := hcσ.trans_le hσ_ge
  have hcoeff : σ_P⁻¹ - hatσ⁻¹ = u_σ / hatσ := by
    rw [huσ_eq]; field_simp [hσ_pos.ne', hhatσ_pos.ne']
  have hcoeff_abs : |σ_P⁻¹ - hatσ⁻¹| ≤ (M / c_σ) * |u_σ| := by
    rw [hcoeff, abs_div, abs_of_pos hhatσ_pos, div_eq_mul_inv, mul_comm |u_σ|]
    exact mul_le_mul_of_nonneg_right hhatσ_inv (abs_nonneg _)
  have harg_diff : |(σ_P / hatσ) * (e - u_m) - e| ≤ (M + 1) * (|e| + M) := by
    have hr0 : 0 ≤ σ_P / hatσ := (div_pos hσ_pos hhatσ_pos).le
    have h1 : (σ_P / hatσ) * (e - u_m) - e = (σ_P / hatσ - 1) * e - (σ_P / hatσ) * u_m := by ring
    rw [h1]
    have hr1 : |σ_P / hatσ - 1| ≤ M + 1 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hr0, abs_one]; linarith)
    calc |(σ_P / hatσ - 1) * e - (σ_P / hatσ) * u_m|
        ≤ |(σ_P / hatσ - 1) * e| + |(σ_P / hatσ) * u_m| := abs_sub _ _
      _ = |σ_P / hatσ - 1| * |e| + (σ_P / hatσ) * |u_m| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hr0]
      _ ≤ (M + 1) * |e| + (M + 1) * M := by
          have hM0 : 0 ≤ M := hr0.trans hσ_ratio
          exact add_le_add
            (mul_le_mul_of_nonneg_right hr1 (abs_nonneg _))
            (mul_le_mul (hσ_ratio.trans (by linarith)) hum_bdd (abs_nonneg _) (by positivity))
      _ = (M + 1) * (|e| + M) := by ring
  have hρ_abs : |ρ_e ((σ_P / hatσ) * (e - u_m))| ≤ |ρ_e e| + C_ρ * (M + 1) * (|e| + M) := by
    have htri : |ρ_e ((σ_P / hatσ) * (e - u_m))| ≤
        |ρ_e ((σ_P / hatσ) * (e - u_m)) - ρ_e e| + |ρ_e e| := by
      simpa using abs_add_le (ρ_e ((σ_P / hatσ) * (e - u_m)) - ρ_e e) (ρ_e e)
    have hlip : |ρ_e ((σ_P / hatσ) * (e - u_m)) - ρ_e e| ≤ C_ρ * (M + 1) * (|e| + M) :=
      calc |ρ_e ((σ_P / hatσ) * (e - u_m)) - ρ_e e|
          ≤ C_ρ * |(σ_P / hatσ) * (e - u_m) - e| := hρ_lip _ e
        _ ≤ C_ρ * ((M + 1) * (|e| + M)) := mul_le_mul_of_nonneg_left harg_diff hCρ0
        _ = C_ρ * (M + 1) * (|e| + M) := by ring
    linarith
  have hρ_sq : (ρ_e ((σ_P / hatσ) * (e - u_m))) ^ 2 ≤
      2 * ρ_e e ^ 2 + 4 * C_ρ ^ 2 * (M + 1) ^ 2 * (e ^ 2 + M ^ 2) := by
    have hsq1 : (|ρ_e e| + C_ρ * (M + 1) * (|e| + M)) ^ 2 ≤
        2 * ρ_e e ^ 2 + 2 * (C_ρ * (M + 1) * (|e| + M)) ^ 2 := by
      nlinarith [sq_nonneg (|ρ_e e| - C_ρ * (M + 1) * (|e| + M)), sq_abs (ρ_e e)]
    have hsq2 : (|e| + M) ^ 2 ≤ 2 * (e ^ 2 + M ^ 2) := by
      nlinarith [sq_nonneg (|e| - M), sq_abs e]
    calc (ρ_e ((σ_P / hatσ) * (e - u_m))) ^ 2
        = |ρ_e ((σ_P / hatσ) * (e - u_m))| ^ 2 := (sq_abs _).symm
      _ ≤ (|ρ_e e| + C_ρ * (M + 1) * (|e| + M)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hρ_abs 2
      _ ≤ 2 * ρ_e e ^ 2 + 2 * (C_ρ * (M + 1) * (|e| + M)) ^ 2 := hsq1
      _ = 2 * ρ_e e ^ 2 + 2 * C_ρ ^ 2 * (M + 1) ^ 2 * (|e| + M) ^ 2 := by ring
      _ ≤ 2 * ρ_e e ^ 2 + 2 * C_ρ ^ 2 * (M + 1) ^ 2 * (2 * (e ^ 2 + M ^ 2)) := by gcongr
      _ = 2 * ρ_e e ^ 2 + 4 * C_ρ ^ 2 * (M + 1) ^ 2 * (e ^ 2 + M ^ 2) := by ring
  calc ((σ_P⁻¹ - hatσ⁻¹) * ρ_e ((σ_P / hatσ) * (e - u_m))) ^ 2
      = (σ_P⁻¹ - hatσ⁻¹) ^ 2 * (ρ_e ((σ_P / hatσ) * (e - u_m))) ^ 2 := by rw [mul_pow]
    _ = |σ_P⁻¹ - hatσ⁻¹| ^ 2 * (ρ_e ((σ_P / hatσ) * (e - u_m))) ^ 2 := by rw [sq_abs]
    _ ≤ ((M / c_σ) * |u_σ|) ^ 2 *
          (2 * ρ_e e ^ 2 + 4 * C_ρ ^ 2 * (M + 1) ^ 2 * (e ^ 2 + M ^ 2)) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcoeff_abs 2) hρ_sq (sq_nonneg _)
          (by positivity)
    _ = (M / c_σ) ^ 2 * (2 * ρ_e e ^ 2 + 4 * C_ρ ^ 2 * (M + 1) ^ 2 * (e ^ 2 + M ^ 2)) *
          u_σ ^ 2 := by rw [mul_pow, sq_abs]; ring

private lemma sq_knownScore_sub_le {ρ_e : ℝ → ℝ} {m_P σ_P hatm hatσ : ℝ} {c_σ M C_ρ : ℝ}
    (hcσ : 0 < c_σ) (hσ_ge : c_σ ≤ σ_P) (hhatσ_pos : 0 < hatσ) (hσ_ratio : σ_P / hatσ ≤ M)
    (hum_bdd : |(hatm - m_P) / σ_P| ≤ M) (hρ_lip : ∀ x y, |ρ_e x - ρ_e y| ≤ C_ρ * |x - y|)
    (e : ℝ) :
    (σ_P⁻¹ * ρ_e e - hatσ⁻¹ * ρ_e ((m_P + σ_P * e - hatm) / hatσ)) ^ 2 ≤
      2 * (C_ρ / c_σ) ^ 2 * ((hatm - m_P) / σ_P) ^ 2 +
        (M / c_σ) ^ 2 * (8 * ρ_e e ^ 2 +
          (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (e ^ 2 + M ^ 2)) *
          ((hatσ - σ_P) / σ_P) ^ 2 := by
  have hCρ0 : 0 ≤ C_ρ := by simpa using (abs_nonneg (ρ_e 1 - ρ_e 0)).trans (hρ_lip 1 0)
  have hσ_pos : 0 < σ_P := hcσ.trans_le hσ_ge
  have hM0 : 0 ≤ M := (div_pos hσ_pos hhatσ_pos).le.trans hσ_ratio
  have hhatσ_inv : hatσ⁻¹ ≤ M / c_σ := by
    calc hatσ⁻¹ = (σ_P / hatσ) / σ_P := by field_simp [hσ_pos.ne', hhatσ_pos.ne']
      _ ≤ M / c_σ := div_le_div₀ hM0 hσ_ratio hcσ hσ_ge
  have harg : (m_P + σ_P * e - hatm) / hatσ = (σ_P / hatσ) * (e - (hatm - m_P) / σ_P) := by
    field_simp [hσ_pos.ne', hhatσ_pos.ne']; ring
  rw [harg]
  have hT1 := sq_knownScore_term1 (u_m := (hatm - m_P) / σ_P) (e := e) hcσ hσ_ge hCρ0 hρ_lip
  have hT2 := sq_knownScore_term2 (u_σ := (hatσ - σ_P) / σ_P) (e := e)
    hcσ hσ_ge hhatσ_pos hhatσ_inv hum_bdd rfl hCρ0 hρ_lip
  have hT3 := sq_knownScore_term3 (u_σ := (hatσ - σ_P) / σ_P) (e := e)
    hcσ hσ_ge hhatσ_pos hhatσ_inv hσ_ratio hum_bdd rfl hCρ0 hρ_lip
  have hsplit : σ_P⁻¹ * ρ_e e - hatσ⁻¹ * ρ_e ((σ_P / hatσ) * (e - (hatm - m_P) / σ_P)) =
      σ_P⁻¹ * (ρ_e e - ρ_e (e - (hatm - m_P) / σ_P)) +
        (σ_P⁻¹ * (ρ_e (e - (hatm - m_P) / σ_P) -
            ρ_e ((σ_P / hatσ) * (e - (hatm - m_P) / σ_P))) +
          (σ_P⁻¹ - hatσ⁻¹) * ρ_e ((σ_P / hatσ) * (e - (hatm - m_P) / σ_P))) := by ring
  rw [hsplit]
  have hcomb : ∀ a b c : ℝ, (a + (b + c)) ^ 2 ≤ 2 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 := fun a b c ↦ by
    nlinarith [sq_nonneg (a - (b + c)), sq_nonneg (b - c)]
  calc (σ_P⁻¹ * (ρ_e e - ρ_e (e - (hatm - m_P) / σ_P)) +
          (σ_P⁻¹ * (ρ_e (e - (hatm - m_P) / σ_P) -
              ρ_e ((σ_P / hatσ) * (e - (hatm - m_P) / σ_P))) +
            (σ_P⁻¹ - hatσ⁻¹) * ρ_e ((σ_P / hatσ) * (e - (hatm - m_P) / σ_P)))) ^ 2
      ≤ 2 * (σ_P⁻¹ * (ρ_e e - ρ_e (e - (hatm - m_P) / σ_P))) ^ 2 +
          4 * (σ_P⁻¹ * (ρ_e (e - (hatm - m_P) / σ_P) -
            ρ_e ((σ_P / hatσ) * (e - (hatm - m_P) / σ_P)))) ^ 2 +
          4 * ((σ_P⁻¹ - hatσ⁻¹) * ρ_e ((σ_P / hatσ) * (e - (hatm - m_P) / σ_P))) ^ 2 :=
        hcomb _ _ _
    _ ≤ 2 * ((C_ρ / c_σ) ^ 2 * ((hatm - m_P) / σ_P) ^ 2) +
          4 * (2 * C_ρ ^ 2 * (M / c_σ) ^ 2 * (e ^ 2 + M ^ 2) * ((hatσ - σ_P) / σ_P) ^ 2) +
          4 * ((M / c_σ) ^ 2 * (2 * ρ_e e ^ 2 + 4 * C_ρ ^ 2 * (M + 1) ^ 2 * (e ^ 2 + M ^ 2)) *
            ((hatσ - σ_P) / σ_P) ^ 2) := by gcongr
    _ = 2 * (C_ρ / c_σ) ^ 2 * ((hatm - m_P) / σ_P) ^ 2 +
          (M / c_σ) ^ 2 * (8 * ρ_e e ^ 2 +
            (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (e ^ 2 + M ^ 2)) *
            ((hatσ - σ_P) / σ_P) ^ 2 := by ring

/-- Deterministic conditional-on-`D^{(n)}` mean-squared score error bound for the known-family
estimator (`\label{thm:knownscoreestimation}` core). -/
theorem knownScore_sq_error_le {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Ω → ℝ} {Z : Ω → 𝒵}
    {ρ_e : ℝ → ℝ} {m_P σ_P hatm hatσ : 𝒵 → ℝ} {c_σ M C_ρ E₂ R₂ : ℝ}
    (hcσ : 0 < c_σ) (hσ_ge : ∀ z, c_σ ≤ σ_P z) (hhatσ_pos : ∀ z, 0 < hatσ z)
    (hσ_ratio : ∀ z, σ_P z / hatσ z ≤ M)
    (hum_bdd : ∀ z, |(hatm z - m_P z) / σ_P z| ≤ M)
    (hρ_lip : ∀ x y, |ρ_e x - ρ_e y| ≤ C_ρ * |x - y|)
    (hmP_meas : Measurable m_P) (hσP_meas : Measurable σ_P)
    (hhatm_meas : Measurable hatm) (hhatσ_meas : Measurable hatσ)
    (hε_meas : AEMeasurable ε μ) (hZ_meas : AEMeasurable Z μ) (hIndep : IndepFun ε Z μ)
    (hε_sq : Integrable (fun ω ↦ ε ω ^ 2) μ) (hε_sq_le : ∫ ω, ε ω ^ 2 ∂μ ≤ E₂)
    (hρ_sq : Integrable (fun ω ↦ ρ_e (ε ω) ^ 2) μ) (hρ_sq_le : ∫ ω, ρ_e (ε ω) ^ 2 ∂μ ≤ R₂)
    (huσ_sq : Integrable (fun ω ↦ ((hatσ (Z ω) - σ_P (Z ω)) / σ_P (Z ω)) ^ 2) μ) :
    Integrable (fun ω ↦
      ((σ_P (Z ω))⁻¹ * ρ_e (ε ω) -
        (hatσ (Z ω))⁻¹ * ρ_e ((m_P (Z ω) + σ_P (Z ω) * ε ω - hatm (Z ω)) / hatσ (Z ω))) ^ 2)
      μ ∧
    ∫ ω, ((σ_P (Z ω))⁻¹ * ρ_e (ε ω) -
        (hatσ (Z ω))⁻¹ * ρ_e ((m_P (Z ω) + σ_P (Z ω) * ε ω - hatm (Z ω)) / hatσ (Z ω))) ^ 2 ∂μ ≤
      (2 * (C_ρ / c_σ) ^ 2 + (M / c_σ) ^ 2 *
        (8 * R₂ + (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (E₂ + M ^ 2))) *
        (∫ ω, ((hatm (Z ω) - m_P (Z ω)) / σ_P (Z ω)) ^ 2 ∂μ +
          ∫ ω, ((hatσ (Z ω) - σ_P (Z ω)) / σ_P (Z ω)) ^ 2 ∂μ) := by
  have hCρ0 : 0 ≤ C_ρ := by simpa using (abs_nonneg (ρ_e 1 - ρ_e 0)).trans (hρ_lip 1 0)
  have hρ_cont : Continuous ρ_e := continuous_iff_continuousAt.mpr fun x ↦
    Metric.continuousAt_iff.mpr fun δ hδ ↦ ⟨δ / (C_ρ + 1), by positivity, fun {y} hy ↦ by
      rw [Real.dist_eq] at hy ⊢
      calc |ρ_e y - ρ_e x| ≤ C_ρ * |y - x| := hρ_lip y x
        _ ≤ (C_ρ + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (C_ρ + 1) * (δ / (C_ρ + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
        _ = δ := mul_div_cancel₀ _ (by positivity)⟩
  have hρ_meas : Measurable ρ_e := hρ_cont.measurable
  set u_m : 𝒵 → ℝ := fun z ↦ (hatm z - m_P z) / σ_P z
  set u_σ : 𝒵 → ℝ := fun z ↦ (hatσ z - σ_P z) / σ_P z
  have hum_meas : Measurable u_m := (hhatm_meas.sub hmP_meas).div hσP_meas
  have huσ_meas : Measurable u_σ := (hhatσ_meas.sub hσP_meas).div hσP_meas
  have hE2_nonneg : 0 ≤ E₂ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hε_sq_le
  have hR2_nonneg : 0 ≤ R₂ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hρ_sq_le
  set K_ε : ℝ → ℝ := fun e ↦
    (M / c_σ) ^ 2 * (8 * ρ_e e ^ 2 + (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (e ^ 2 + M ^ 2))
  have hKε_meas : Measurable K_ε := by
    dsimp [K_ε]; fun_prop
  have hKε_int : Integrable (fun ω ↦ K_ε (ε ω)) μ := by
    have h1 : Integrable (fun ω ↦ 8 * ρ_e (ε ω) ^ 2 +
        (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (ε ω ^ 2 + M ^ 2)) μ :=
      (hρ_sq.const_mul 8).add ((hε_sq.add (integrable_const _)).const_mul _)
    exact h1.const_mul ((M / c_σ) ^ 2)
  have hKε_le : ∫ ω, K_ε (ε ω) ∂μ ≤
      (M / c_σ) ^ 2 * (8 * R₂ + (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (E₂ + M ^ 2)) := by
    have heq : (fun ω ↦ K_ε (ε ω)) = fun ω ↦ (M / c_σ) ^ 2 * (8 * ρ_e (ε ω) ^ 2 +
        (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (ε ω ^ 2 + M ^ 2)) := rfl
    rw [heq, integral_const_mul,
      integral_add (f := fun ω ↦ 8 * ρ_e (ε ω) ^ 2)
        (g := fun ω ↦ (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (ε ω ^ 2 + M ^ 2))
        (hρ_sq.const_mul 8) ((hε_sq.add (integrable_const _)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (f := fun ω ↦ ε ω ^ 2) (g := fun _ ↦ M ^ 2) hε_sq (integrable_const _),
      integral_const, probReal_univ, one_smul]
    gcongr
  have hKε_nonneg : 0 ≤ ∫ ω, K_ε (ε ω) ∂μ := integral_nonneg fun ω ↦ by
    dsimp [K_ε]; positivity
  have hum_sq_int : Integrable (fun ω ↦ u_m (Z ω) ^ 2) μ := by
    refine Integrable.of_bound
      ((hum_meas.pow_const 2).comp_aemeasurable hZ_meas).aestronglyMeasurable (M ^ 2)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hum_bdd (Z ω)) 2
  have hprod_indep : (fun ω ↦ K_ε (ε ω)) ⟂ᵢ[μ] (fun ω ↦ u_σ (Z ω) ^ 2) :=
    hIndep.comp hKε_meas (huσ_meas.pow_const 2)
  have hprod_int : Integrable (fun ω ↦ K_ε (ε ω) * u_σ (Z ω) ^ 2) μ :=
    hprod_indep.integrable_mul hKε_int huσ_sq
  have hprod_eq : ∫ ω, K_ε (ε ω) * u_σ (Z ω) ^ 2 ∂μ =
      (∫ ω, K_ε (ε ω) ∂μ) * ∫ ω, u_σ (Z ω) ^ 2 ∂μ :=
    hIndep.integral_fun_comp_mul_comp hε_meas hZ_meas hKε_meas.aestronglyMeasurable
      (huσ_meas.pow_const 2).aestronglyMeasurable
  have hmaj_int : Integrable (fun ω ↦
      2 * (C_ρ / c_σ) ^ 2 * u_m (Z ω) ^ 2 + K_ε (ε ω) * u_σ (Z ω) ^ 2) μ :=
    (hum_sq_int.const_mul _).add hprod_int
  have hlhs_aem : AEStronglyMeasurable (fun ω ↦
      ((σ_P (Z ω))⁻¹ * ρ_e (ε ω) -
        (hatσ (Z ω))⁻¹ * ρ_e ((m_P (Z ω) + σ_P (Z ω) * ε ω - hatm (Z ω)) / hatσ (Z ω))) ^ 2) μ := by
    have h1 : AEMeasurable (fun ω ↦ (σ_P (Z ω))⁻¹ * ρ_e (ε ω)) μ :=
      ((hσP_meas.inv.comp_aemeasurable hZ_meas)).mul (hρ_meas.comp_aemeasurable hε_meas)
    have harg_aem : AEMeasurable (fun ω ↦
        (m_P (Z ω) + σ_P (Z ω) * ε ω - hatm (Z ω)) / hatσ (Z ω)) μ :=
      (((hmP_meas.comp_aemeasurable hZ_meas).add
        ((hσP_meas.comp_aemeasurable hZ_meas).mul hε_meas)).sub
        (hhatm_meas.comp_aemeasurable hZ_meas)).div (hhatσ_meas.comp_aemeasurable hZ_meas)
    have h2 : AEMeasurable (fun ω ↦ (hatσ (Z ω))⁻¹ *
        ρ_e ((m_P (Z ω) + σ_P (Z ω) * ε ω - hatm (Z ω)) / hatσ (Z ω))) μ :=
      (hhatσ_meas.inv.comp_aemeasurable hZ_meas).mul (hρ_meas.comp_aemeasurable harg_aem)
    exact ((h1.sub h2).pow_const 2).aestronglyMeasurable
  have hlhs_int : Integrable (fun ω ↦
      ((σ_P (Z ω))⁻¹ * ρ_e (ε ω) -
        (hatσ (Z ω))⁻¹ * ρ_e ((m_P (Z ω) + σ_P (Z ω) * ε ω - hatm (Z ω)) / hatσ (Z ω))) ^ 2)
      μ := by
    refine Integrable.mono' hmaj_int hlhs_aem (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_knownScore_sub_le hcσ (hσ_ge (Z ω)) (hhatσ_pos (Z ω)) (hσ_ratio (Z ω))
      (hum_bdd (Z ω)) hρ_lip (ε ω)
  refine ⟨hlhs_int, ?_⟩
  have hmono : ∫ ω, ((σ_P (Z ω))⁻¹ * ρ_e (ε ω) -
        (hatσ (Z ω))⁻¹ * ρ_e ((m_P (Z ω) + σ_P (Z ω) * ε ω - hatm (Z ω)) / hatσ (Z ω))) ^ 2 ∂μ ≤
      ∫ ω, (2 * (C_ρ / c_σ) ^ 2 * u_m (Z ω) ^ 2 + K_ε (ε ω) * u_σ (Z ω) ^ 2) ∂μ :=
    integral_mono hlhs_int hmaj_int fun ω ↦
      sq_knownScore_sub_le hcσ (hσ_ge (Z ω)) (hhatσ_pos (Z ω)) (hσ_ratio (Z ω))
        (hum_bdd (Z ω)) hρ_lip (ε ω)
  have hrhs_eq : ∫ ω, (2 * (C_ρ / c_σ) ^ 2 * u_m (Z ω) ^ 2 + K_ε (ε ω) * u_σ (Z ω) ^ 2) ∂μ =
      2 * (C_ρ / c_σ) ^ 2 * ∫ ω, u_m (Z ω) ^ 2 ∂μ +
        (∫ ω, K_ε (ε ω) ∂μ) * ∫ ω, u_σ (Z ω) ^ 2 ∂μ := by
    rw [integral_add (f := fun ω ↦ 2 * (C_ρ / c_σ) ^ 2 * u_m (Z ω) ^ 2)
        (g := fun ω ↦ K_ε (ε ω) * u_σ (Z ω) ^ 2) (hum_sq_int.const_mul _) hprod_int,
      integral_const_mul, hprod_eq]
  have hum0 : 0 ≤ ∫ ω, u_m (Z ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have huσ0 : 0 ≤ ∫ ω, u_σ (Z ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  set C₁ : ℝ := 2 * (C_ρ / c_σ) ^ 2
  set C₂ : ℝ := (M / c_σ) ^ 2 *
    (8 * R₂ + (8 * C_ρ ^ 2 + 16 * C_ρ ^ 2 * (M + 1) ^ 2) * (E₂ + M ^ 2))
  have hC1 : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC2 : 0 ≤ C₂ := by dsimp [C₂]; positivity
  calc ∫ ω, ((σ_P (Z ω))⁻¹ * ρ_e (ε ω) -
          (hatσ (Z ω))⁻¹ * ρ_e ((m_P (Z ω) + σ_P (Z ω) * ε ω - hatm (Z ω)) / hatσ (Z ω))) ^ 2 ∂μ
      ≤ C₁ * ∫ ω, u_m (Z ω) ^ 2 ∂μ + (∫ ω, K_ε (ε ω) ∂μ) * ∫ ω, u_σ (Z ω) ^ 2 ∂μ :=
        hmono.trans_eq hrhs_eq
    _ ≤ C₁ * ∫ ω, u_m (Z ω) ^ 2 ∂μ + C₂ * ∫ ω, u_σ (Z ω) ^ 2 ∂μ := by gcongr
    _ ≤ (C₁ + C₂) * (∫ ω, u_m (Z ω) ^ 2 ∂μ + ∫ ω, u_σ (Z ω) ^ 2 ∂μ) := by
        nlinarith

end KnownFamily

/-! ### 4. Pointwise Estimated Residual Score Approximation -/

section EstimatedResidualScore

private lemma integrable_estResidualDensity_sq_integrand {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ} {M₀ C_σ : ℝ}
    (hp_meas : Measurable p_e) (hpos : ∀ x, 0 < p_e x) (hp_bdd : ∀ x, p_e x ≤ M₀)
    (hum : Measurable u_m) (huσ : Measurable u_σ) (hCσ : ∀ z, |u_σ z| ≤ C_σ)
    (hCσ_lt : C_σ < 1) (t : ℝ) :
    Integrable (fun z ↦ ((1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z)) ^ 2) μZ := by
  have hCσ0 : 0 ≤ 1 + C_σ := by
    by_contra! h
    have hne : Nonempty 𝒵 := by
      by_contra h0; rw [not_nonempty_iff] at h0
      exact absurd (measure_univ (μ := μZ)) (by simp [Measure.eq_zero_of_isEmpty μZ])
    obtain ⟨z₀⟩ := hne
    linarith [(abs_nonneg _).trans (hCσ z₀)]
  have hM0 : 0 ≤ M₀ := (hpos 0).le.trans (hp_bdd 0)
  have huσ_pos : ∀ z, 0 < 1 + u_σ z := fun z ↦ by linarith [neg_le_of_abs_le (hCσ z)]
  have huσ_le : ∀ z, 1 + u_σ z ≤ 1 + C_σ := fun z ↦ by linarith [le_of_abs_le (hCσ z)]
  have hmeas : Measurable (fun z ↦ ((1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z)) ^ 2) :=
    ((measurable_const.add huσ).mul
      (hp_meas.comp (((measurable_const.add huσ).mul_const t).add hum))).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable (((1 + C_σ) * M₀) ^ 2)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z) ≤ (1 + C_σ) * M₀ :=
    mul_le_mul (huσ_le z) (hp_bdd _) (hpos _).le hCσ0
  exact pow_le_pow_left₀ (mul_nonneg (huσ_pos z).le (hpos _).le) h1 2

/-- Pointwise squared score error bound between `univariateScore p_e t` and the Jacobian-corrected
estimated residual score `estResidualScore μZ p_e u_m u_σ t`. Holds for any probability measure
`μZ`, strictly positive unit-integral differentiable density `p_e` with differentiable `deriv p_e`
and score derivative uniformly bounded by `C_ρ`, and measurable perturbation functions `u_m`,
`u_σ` uniformly bounded by `C_m` and `C_σ < 1` respectively. -/
theorem pointwise_score_sub_estResidualScore_sq_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ}
    {C_ρ C_m C_σ : ℝ} (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hum : Measurable u_m) (huσ : Measurable u_σ)
    (hCm : ∀ z, |u_m z| ≤ C_m) (hCσ : ∀ z, |u_σ z| ≤ C_σ) (hCσ_lt : C_σ < 1) (t : ℝ) :
    (univariateScore p_e t - estResidualScore μZ p_e u_m u_σ t) ^ 2 ≤
      (4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ) * t ^ 2 +
        4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_m z ^ 2 ∂μZ) +
        2 * univariateScore p_e t ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ)) *
      (((1 + C_σ) / (1 - C_σ)) ^ 2 *
        Real.exp (4 * (C_m + C_σ * |t|) * |univariateScore p_e t| +
          2 * C_ρ * (C_m + C_σ * |t|) ^ 2)) := by
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have hne : Nonempty 𝒵 := by
    by_contra h; rw [not_nonempty_iff] at h
    exact absurd (measure_univ (μ := μZ)) (by simp [Measure.eq_zero_of_isEmpty μZ])
  obtain ⟨z₀⟩ := hne
  have hCm0 : 0 ≤ C_m := (abs_nonneg _).trans (hCm z₀)
  have hCσ0 : 0 ≤ C_σ := (abs_nonneg _).trans (hCσ z₀)
  set M₀ := 2 * Real.sqrt (2 * C_ρ)
  set M₁ := 4 * C_ρ
  have hp_bdd : ∀ x, |p_e x| ≤ M₀ := fun x ↦ by
    rw [abs_of_pos (hpos x)]
    exact le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ x
  have hp'_bdd : ∀ x, |deriv p_e x| ≤ M₁ :=
    abs_deriv_le_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have huσ_pos : ∀ z, 0 < 1 + u_σ z := fun z ↦ by linarith [neg_le_of_abs_le (hCσ z)]
  have huσ_le : ∀ z, 1 + u_σ z ≤ 1 + C_σ := fun z ↦ by linarith [le_of_abs_le (hCσ z)]
  have huσ_ge : ∀ z, 1 - C_σ ≤ 1 + u_σ z := fun z ↦ by linarith [neg_le_of_abs_le (hCσ z)]
  have huσ_int : Integrable (fun z ↦ 1 + u_σ z) μZ :=
    (integrable_const (1 : ℝ)).add (Integrable.of_bound huσ.aestronglyMeasurable C_σ
      (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hCσ z))
  have hden_pos : 0 < estResidualDensity μZ p_e u_m u_σ t :=
    estResidualDensity_pos hp.continuous.measurable hpos
      (fun x ↦ (le_abs_self _).trans (hp_bdd x)) hum huσ huσ_pos huσ_int t
  set g : 𝒵 → ℝ := fun z ↦ (1 + u_σ z) * t + u_m z
  set w : 𝒵 → ℝ := fun z ↦ (1 + u_σ z) * p_e (g z)
  have hw_pos : ∀ z, 0 < w z := fun z ↦ mul_pos (huσ_pos z) (hpos (g z))
  have hw_int : Integrable w μZ :=
    integrable_estResidualDensity_integrand hp.continuous.measurable (fun x ↦ (hpos x).le)
      (fun x ↦ (le_abs_self _).trans (hp_bdd x)) hum huσ huσ_pos huσ_int t
  have hw_eq : ∫ z, w z ∂μZ = estResidualDensity μZ p_e u_m u_σ t := rfl
  set f₁ : 𝒵 → ℝ := fun z ↦ (1 + u_σ z) * (univariateScore p_e (g z) - univariateScore p_e t)
  set f₂ : 𝒵 → ℝ := fun z ↦ u_σ z * univariateScore p_e t
  have hf1_meas : Measurable f₁ := (measurable_const.add huσ).mul
    (((continuous_univariateScore hp hp' hpos).measurable.comp
      (((measurable_const.add huσ).mul_const t).add hum)).sub measurable_const)
  have hf2_meas : Measurable f₂ := huσ.mul measurable_const
  have hw_meas : Measurable w := (measurable_const.add huσ).mul
    (hp.continuous.measurable.comp (((measurable_const.add huσ).mul_const t).add hum))
  have hf1w_int : Integrable (fun z ↦ f₁ z * w z) μZ := by
    refine Integrable.of_bound (hf1_meas.mul hw_meas).aestronglyMeasurable
      ((1 + C_σ) * (C_ρ * (C_σ * |t| + C_m)) * ((1 + C_σ) * M₀)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hdiff := abs_univariateScore_sub_le hp hp' hpos hCρ (g z) t
    rw [show g z - t = u_σ z * t + u_m z by dsimp [g]; ring] at hdiff
    have hgt : |u_σ z * t + u_m z| ≤ C_σ * |t| + C_m := by
      calc |u_σ z * t + u_m z| ≤ |u_σ z| * |t| + |u_m z| := by
            simpa only [abs_mul] using abs_add_le (u_σ z * t) (u_m z)
        _ ≤ C_σ * |t| + C_m :=
            add_le_add (mul_le_mul_of_nonneg_right (hCσ z) (abs_nonneg t)) (hCm z)
    have hf1_le : |f₁ z| ≤ (1 + C_σ) * (C_ρ * (C_σ * |t| + C_m)) := by
      dsimp [f₁]; rw [abs_mul, abs_of_pos (huσ_pos z)]
      exact mul_le_mul (huσ_le z) (hdiff.trans (mul_le_mul_of_nonneg_left hgt hCρ_pos.le))
        (abs_nonneg _) (by linarith)
    have hw_le : |w z| ≤ (1 + C_σ) * M₀ := by
      dsimp [w]; rw [abs_of_pos (mul_pos (huσ_pos z) (hpos _))]
      exact mul_le_mul (huσ_le z) (by simpa [abs_of_pos (hpos _)] using hp_bdd (g z))
        (hpos _).le (by linarith)
    exact mul_le_mul hf1_le hw_le (abs_nonneg _) (by positivity)
  have hf2w_int : Integrable (fun z ↦ f₂ z * w z) μZ := by
    refine Integrable.of_bound (hf2_meas.mul hw_meas).aestronglyMeasurable
      (C_σ * |univariateScore p_e t| * ((1 + C_σ) * M₀)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hf2_le : |f₂ z| ≤ C_σ * |univariateScore p_e t| := by
      dsimp [f₂]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hCσ z) (abs_nonneg _)
    have hw_le : |w z| ≤ (1 + C_σ) * M₀ := by
      dsimp [w]; rw [abs_of_pos (mul_pos (huσ_pos z) (hpos _))]
      exact mul_le_mul (huσ_le z) (by simpa [abs_of_pos (hpos _)] using hp_bdd (g z))
        (hpos _).le (by linarith)
    exact mul_le_mul hf2_le hw_le (abs_nonneg _) (by positivity)
  have hum_sq_int : Integrable (fun z ↦ u_m z ^ 2) μZ :=
    Integrable.of_bound ((hum.pow_const 2).aestronglyMeasurable) (C_m ^ 2) (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCm z) 2)
  have huσ_sq_int : Integrable (fun z ↦ u_σ z ^ 2) μZ :=
    Integrable.of_bound ((huσ.pow_const 2).aestronglyMeasurable) (C_σ ^ 2) (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCσ z) 2)
  have hf1_sq_int : Integrable (fun z ↦ f₁ z ^ 2) μZ := by
    refine Integrable.of_bound (hf1_meas.pow_const 2).aestronglyMeasurable
      (((1 + C_σ) * (C_ρ * (C_σ * |t| + C_m))) ^ 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hdiff := abs_univariateScore_sub_le hp hp' hpos hCρ (g z) t
    rw [show g z - t = u_σ z * t + u_m z by dsimp [g]; ring] at hdiff
    have hgt : |u_σ z * t + u_m z| ≤ C_σ * |t| + C_m := by
      calc |u_σ z * t + u_m z| ≤ |u_σ z| * |t| + |u_m z| := by
            simpa only [abs_mul] using abs_add_le (u_σ z * t) (u_m z)
        _ ≤ C_σ * |t| + C_m :=
            add_le_add (mul_le_mul_of_nonneg_right (hCσ z) (abs_nonneg t)) (hCm z)
    have hf1_le : |f₁ z| ≤ (1 + C_σ) * (C_ρ * (C_σ * |t| + C_m)) := by
      dsimp [f₁]; rw [abs_mul, abs_of_pos (huσ_pos z)]
      exact mul_le_mul (huσ_le z) (hdiff.trans (mul_le_mul_of_nonneg_left hgt hCρ_pos.le))
        (abs_nonneg _) (by linarith)
    exact pow_le_pow_left₀ (abs_nonneg _) hf1_le 2
  have hf2_sq_int : Integrable (fun z ↦ f₂ z ^ 2) μZ :=
    (huσ_sq_int.const_mul (univariateScore p_e t ^ 2)).congr (.of_forall fun z ↦ by
      dsimp [f₂]; ring)
  have hw_sq_int : Integrable (fun z ↦ w z ^ 2) μZ :=
    integrable_estResidualDensity_sq_integrand hp.continuous.measurable hpos
      (fun x ↦ (le_abs_self _).trans (hp_bdd x)) hum huσ hCσ hCσ_lt t
  have hnum_split : estResidualScore μZ p_e u_m u_σ t - univariateScore p_e t =
      ((∫ z, f₁ z * w z ∂μZ) + ∫ z, f₂ z * w z ∂μZ) / estResidualDensity μZ p_e u_m u_σ t := by
    rw [estResidualScore_eq_div hp hp_bdd hp'_bdd hum huσ hCσ t]
    have hnum_id : (fun z ↦ (1 + u_σ z) ^ 2 * deriv p_e (g z)) =
        fun z ↦ (f₁ z * w z + f₂ z * w z) + univariateScore p_e t * w z := by
      ext z
      have hdp : deriv p_e (g z) = univariateScore p_e (g z) * p_e (g z) := by
        rw [univariateScore_apply, div_mul_cancel₀ _ (hpos (g z)).ne']
      rw [hdp]; dsimp [f₁, f₂, w]; ring
    have hden_eq : (∫ z, (1 + u_σ z) * p_e ((1 + u_σ z) * t + u_m z) ∂μZ) =
        estResidualDensity μZ p_e u_m u_σ t := rfl
    rw [hnum_id, hden_eq,
      integral_add (f := fun z ↦ f₁ z * w z + f₂ z * w z)
        (g := fun z ↦ univariateScore p_e t * w z) (hf1w_int.add hf2w_int) (hw_int.const_mul _),
      integral_add (f := fun z ↦ f₁ z * w z) (g := fun z ↦ f₂ z * w z) hf1w_int hf2w_int,
      integral_const_mul, hw_eq, add_div, mul_div_cancel_right₀ _ hden_pos.ne']
    ring
  have hcs1 : (∫ z, f₁ z * w z ∂μZ) ^ 2 ≤ (∫ z, f₁ z ^ 2 ∂μZ) * ∫ z, w z ^ 2 ∂μZ := by
    have hf1_lp : MemLp f₁ (ENNReal.ofReal 2) μZ := by
      rw [ENNReal.ofReal_ofNat]
      exact (memLp_two_iff_integrable_sq hf1_meas.aestronglyMeasurable).mpr hf1_sq_int
    have hw_lp : MemLp w (ENNReal.ofReal 2) μZ := by
      rw [ENNReal.ofReal_ofNat]
      exact (memLp_two_iff_integrable_sq hw_meas.aestronglyMeasurable).mpr hw_sq_int
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf1_lp hw_lp
    have h1 : |∫ z, f₁ z * w z ∂μZ| ≤ ∫ z, ‖f₁ z‖ * ‖w z‖ ∂μZ :=
      abs_integral_le_integral_abs.trans_eq
        (integral_congr_ae (.of_forall fun z ↦ by simp [Real.norm_eq_abs, abs_mul]))
    have h2 : (∫ z, ‖f₁ z‖ ^ (2 : ℝ) ∂μZ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z, f₁ z ^ 2 ∂μZ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun z ↦ by simp [Real.norm_eq_abs])
    have h3 : (∫ z, ‖w z‖ ^ (2 : ℝ) ∂μZ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z, w z ^ 2 ∂μZ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun z ↦ by simp [Real.norm_eq_abs])
    rw [h2, h3] at hcs
    have habs : |∫ z, f₁ z * w z ∂μZ| ≤
        Real.sqrt (∫ z, f₁ z ^ 2 ∂μZ) * Real.sqrt (∫ z, w z ^ 2 ∂μZ) := h1.trans hcs
    calc (∫ z, f₁ z * w z ∂μZ) ^ 2 = |∫ z, f₁ z * w z ∂μZ| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (∫ z, f₁ z ^ 2 ∂μZ) * Real.sqrt (∫ z, w z ^ 2 ∂μZ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (∫ z, f₁ z ^ 2 ∂μZ) * ∫ z, w z ^ 2 ∂μZ := by
          rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hcs2 : (∫ z, f₂ z * w z ∂μZ) ^ 2 ≤ (∫ z, f₂ z ^ 2 ∂μZ) * ∫ z, w z ^ 2 ∂μZ := by
    have hf2_lp : MemLp f₂ (ENNReal.ofReal 2) μZ := by
      rw [ENNReal.ofReal_ofNat]
      exact (memLp_two_iff_integrable_sq hf2_meas.aestronglyMeasurable).mpr hf2_sq_int
    have hw_lp : MemLp w (ENNReal.ofReal 2) μZ := by
      rw [ENNReal.ofReal_ofNat]
      exact (memLp_two_iff_integrable_sq hw_meas.aestronglyMeasurable).mpr hw_sq_int
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf2_lp hw_lp
    have h1 : |∫ z, f₂ z * w z ∂μZ| ≤ ∫ z, ‖f₂ z‖ * ‖w z‖ ∂μZ :=
      abs_integral_le_integral_abs.trans_eq
        (integral_congr_ae (.of_forall fun z ↦ by simp [Real.norm_eq_abs, abs_mul]))
    have h2 : (∫ z, ‖f₂ z‖ ^ (2 : ℝ) ∂μZ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z, f₂ z ^ 2 ∂μZ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun z ↦ by simp [Real.norm_eq_abs])
    have h3 : (∫ z, ‖w z‖ ^ (2 : ℝ) ∂μZ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z, w z ^ 2 ∂μZ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun z ↦ by simp [Real.norm_eq_abs])
    rw [h2, h3] at hcs
    have habs : |∫ z, f₂ z * w z ∂μZ| ≤
        Real.sqrt (∫ z, f₂ z ^ 2 ∂μZ) * Real.sqrt (∫ z, w z ^ 2 ∂μZ) := h1.trans hcs
    calc (∫ z, f₂ z * w z ∂μZ) ^ 2 = |∫ z, f₂ z * w z ∂μZ| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (∫ z, f₂ z ^ 2 ∂μZ) * Real.sqrt (∫ z, w z ^ 2 ∂μZ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (∫ z, f₂ z ^ 2 ∂μZ) * ∫ z, w z ^ 2 ∂μZ := by
          rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hf1_int_le : ∫ z, f₁ z ^ 2 ∂μZ ≤
      2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ) * t ^ 2 +
        2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_m z ^ 2 ∂μZ) := by
    have hpt : ∀ z, f₁ z ^ 2 ≤
        2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * t ^ 2 * u_σ z ^ 2 +
          2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * u_m z ^ 2 := fun z ↦ by
      have hdiff := abs_univariateScore_sub_le hp hp' hpos hCρ (g z) t
      rw [show g z - t = u_σ z * t + u_m z by dsimp [g]; ring] at hdiff
      have h1 : f₁ z ^ 2 =
          (1 + u_σ z) ^ 2 * (univariateScore p_e (g z) - univariateScore p_e t) ^ 2 := by
        dsimp [f₁]; ring
      have h2 : (univariateScore p_e (g z) - univariateScore p_e t) ^ 2 ≤
          C_ρ ^ 2 * (u_σ z * t + u_m z) ^ 2 := by
        rw [← sq_abs, ← sq_abs (u_σ z * t + u_m z), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have h3 : (u_σ z * t + u_m z) ^ 2 ≤ 2 * (t ^ 2 * u_σ z ^ 2 + u_m z ^ 2) := by
        nlinarith [sq_nonneg (u_σ z * t - u_m z)]
      have h4 : (1 + u_σ z) ^ 2 ≤ (1 + C_σ) ^ 2 :=
        pow_le_pow_left₀ (huσ_pos z).le (huσ_le z) 2
      calc f₁ z ^ 2
          ≤ (1 + C_σ) ^ 2 * (C_ρ ^ 2 * (2 * (t ^ 2 * u_σ z ^ 2 + u_m z ^ 2))) := by
            rw [h1]
            exact mul_le_mul h4 (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg C_ρ)))
              (sq_nonneg _) (by positivity)
        _ = 2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * t ^ 2 * u_σ z ^ 2 +
              2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * u_m z ^ 2 := by ring
    calc ∫ z, f₁ z ^ 2 ∂μZ
        ≤ ∫ z, (2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * t ^ 2 * u_σ z ^ 2 +
            2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * u_m z ^ 2) ∂μZ :=
          integral_mono hf1_sq_int
            ((huσ_sq_int.const_mul _).add (hum_sq_int.const_mul _)) hpt
      _ = 2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ) * t ^ 2 +
            2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_m z ^ 2 ∂μZ) := by
          rw [integral_add (f := fun z ↦ 2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * t ^ 2 * u_σ z ^ 2)
              (g := fun z ↦ 2 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * u_m z ^ 2)
              (huσ_sq_int.const_mul _) (hum_sq_int.const_mul _),
            integral_const_mul, integral_const_mul]
          ring
  have hf2_int_eq : ∫ z, f₂ z ^ 2 ∂μZ = univariateScore p_e t ^ 2 * ∫ z, u_σ z ^ 2 ∂μZ := by
    have heq : (fun z ↦ f₂ z ^ 2) = fun z ↦ univariateScore p_e t ^ 2 * u_σ z ^ 2 := by
      ext z; dsimp [f₂]; ring
    rw [heq, integral_const_mul]
  have hratio_le : (∫ z, w z ^ 2 ∂μZ) / estResidualDensity μZ p_e u_m u_σ t ^ 2 ≤
      ((1 + C_σ) / (1 - C_σ)) ^ 2 *
        Real.exp (4 * (C_m + C_σ * |t|) * |univariateScore p_e t| +
          2 * C_ρ * (C_m + C_σ * |t|) ^ 2) := by
    set R : ℝ := Real.exp (2 * (C_m + C_σ * |t|) * |univariateScore p_e t| +
      C_ρ * (C_m + C_σ * |t|) ^ 2)
    have hR_pos : 0 < R := Real.exp_pos _
    have hR_sq : R ^ 2 = Real.exp (4 * (C_m + C_σ * |t|) * |univariateScore p_e t| +
        2 * C_ρ * (C_m + C_σ * |t|) ^ 2) := by
      dsimp [R]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hpt_ratio : ∀ z, p_e (g z) ≤ Real.exp ((C_m + C_σ * |t|) * |univariateScore p_e t| +
        (C_m + C_σ * |t|) ^ 2 / 2 * C_ρ) * p_e t ∧
        Real.exp (-((C_m + C_σ * |t|) * |univariateScore p_e t| +
          (C_m + C_σ * |t|) ^ 2 / 2 * C_ρ)) * p_e t ≤ p_e (g z) := fun z ↦ by
      set u : ℝ := g z - t
      have hu_abs : |u| ≤ C_m + C_σ * |t| := by
        have hu_eq : u = u_σ z * t + u_m z := by dsimp [u, g]; ring
        rw [hu_eq]
        calc |u_σ z * t + u_m z| ≤ |u_σ z| * |t| + |u_m z| := by
              simpa only [abs_mul] using abs_add_le (u_σ z * t) (u_m z)
          _ ≤ C_σ * |t| + C_m :=
              add_le_add (mul_le_mul_of_nonneg_right (hCσ z) (abs_nonneg _)) (hCm z)
          _ = C_m + C_σ * |t| := add_comm _ _
      have hrat := exp_sub_le_div_and_div_le_exp_add_of_univariateScore hp hp' hpos hCρ t u
      rw [show t + u = g z by dsimp [u]; ring, le_div_iff₀ (hpos t), div_le_iff₀ (hpos t)] at hrat
      have hu_rho : |u * univariateScore p_e t| ≤ (C_m + C_σ * |t|) * |univariateScore p_e t| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _)
      have hu_sq : u ^ 2 ≤ (C_m + C_σ * |t|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      constructor
      · refine hrat.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hpos t).le)
        have h1 : u * univariateScore p_e t ≤ (C_m + C_σ * |t|) * |univariateScore p_e t| :=
          (le_abs_self _).trans hu_rho
        nlinarith [hCρ_pos]
      · refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hpos t).le).trans hrat.1
        have h1 : -((C_m + C_σ * |t|) * |univariateScore p_e t|) ≤ u * univariateScore p_e t :=
          neg_le_of_abs_le hu_rho
        nlinarith [hCρ_pos]
    set a_up : ℝ := Real.exp ((C_m + C_σ * |t|) * |univariateScore p_e t| +
      (C_m + C_σ * |t|) ^ 2 / 2 * C_ρ)
    set a_lo : ℝ := Real.exp (-((C_m + C_σ * |t|) * |univariateScore p_e t| +
      (C_m + C_σ * |t|) ^ 2 / 2 * C_ρ))
    have ha_ratio : a_up / a_lo = R := by
      dsimp [a_up, a_lo, R]
      rw [← Real.exp_sub]; congr 1; ring
    have hw_up : ∫ z, w z ^ 2 ∂μZ ≤ ((1 + C_σ) * a_up * p_e t) ^ 2 := by
      have hpt : ∀ z, w z ^ 2 ≤ ((1 + C_σ) * a_up * p_e t) ^ 2 := fun z ↦ by
        have h1 : w z ≤ (1 + C_σ) * (a_up * p_e t) :=
          mul_le_mul (huσ_le z) (hpt_ratio z).1 (hpos _).le (by linarith)
        exact (pow_le_pow_left₀ (hw_pos z).le h1 2).trans_eq (by ring)
      calc ∫ z, w z ^ 2 ∂μZ ≤ ∫ _z, ((1 + C_σ) * a_up * p_e t) ^ 2 ∂μZ :=
            integral_mono hw_sq_int (integrable_const _) hpt
        _ = ((1 + C_σ) * a_up * p_e t) ^ 2 := by simp
    have hw_lo : (1 - C_σ) * a_lo * p_e t ≤ estResidualDensity μZ p_e u_m u_σ t := by
      have hpt : ∀ z, (1 - C_σ) * a_lo * p_e t ≤ w z := fun z ↦ by
        dsimp [w]
        calc (1 - C_σ) * a_lo * p_e t = (1 - C_σ) * (a_lo * p_e t) := by ring
          _ ≤ (1 + u_σ z) * p_e (g z) :=
              mul_le_mul (huσ_ge z) (hpt_ratio z).2 (mul_nonneg (Real.exp_pos _).le (hpos t).le)
                (huσ_pos z).le
      calc (1 - C_σ) * a_lo * p_e t = ∫ _z, (1 - C_σ) * a_lo * p_e t ∂μZ := by simp
        _ ≤ ∫ z, w z ∂μZ := integral_mono (integrable_const _) hw_int hpt
        _ = estResidualDensity μZ p_e u_m u_σ t := hw_eq
    have hlo_pos : 0 < (1 - C_σ) * a_lo * p_e t :=
      mul_pos (mul_pos (sub_pos.mpr hCσ_lt) (Real.exp_pos _)) (hpos t)
    have hden_sq : ((1 - C_σ) * a_lo * p_e t) ^ 2 ≤ estResidualDensity μZ p_e u_m u_σ t ^ 2 :=
      pow_le_pow_left₀ hlo_pos.le hw_lo 2
    calc (∫ z, w z ^ 2 ∂μZ) / estResidualDensity μZ p_e u_m u_σ t ^ 2
        ≤ ((1 + C_σ) * a_up * p_e t) ^ 2 / ((1 - C_σ) * a_lo * p_e t) ^ 2 :=
          div_le_div₀ (by positivity) hw_up (sq_pos_of_pos hlo_pos) hden_sq
      _ = ((1 + C_σ) / (1 - C_σ)) ^ 2 * (a_up / a_lo) ^ 2 := by
          field_simp [(sub_pos.mpr hCσ_lt).ne', (Real.exp_pos _).ne', (hpos t).ne']
      _ = ((1 + C_σ) / (1 - C_σ)) ^ 2 * R ^ 2 := by rw [ha_ratio]
      _ = ((1 + C_σ) / (1 - C_σ)) ^ 2 *
            Real.exp (4 * (C_m + C_σ * |t|) * |univariateScore p_e t| +
              2 * C_ρ * (C_m + C_σ * |t|) ^ 2) := by rw [hR_sq]
  rw [show (univariateScore p_e t - estResidualScore μZ p_e u_m u_σ t) ^ 2 =
      (estResidualScore μZ p_e u_m u_σ t - univariateScore p_e t) ^ 2 by ring, hnum_split,
    div_pow]
  have hsq2 : ((∫ z, f₁ z * w z ∂μZ) + ∫ z, f₂ z * w z ∂μZ) ^ 2 ≤
      2 * (∫ z, f₁ z * w z ∂μZ) ^ 2 + 2 * (∫ z, f₂ z * w z ∂μZ) ^ 2 := by
    nlinarith [sq_nonneg ((∫ z, f₁ z * w z ∂μZ) - ∫ z, f₂ z * w z ∂μZ)]
  have h2f_le : 2 * ∫ z, f₁ z ^ 2 ∂μZ + 2 * ∫ z, f₂ z ^ 2 ∂μZ ≤
      4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ) * t ^ 2 +
        4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_m z ^ 2 ∂μZ) +
        2 * univariateScore p_e t ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ) := by
    rw [hf2_int_eq]; linarith
  calc ((∫ z, f₁ z * w z ∂μZ) + ∫ z, f₂ z * w z ∂μZ) ^ 2 /
        estResidualDensity μZ p_e u_m u_σ t ^ 2
      ≤ (2 * ((∫ z, f₁ z ^ 2 ∂μZ) * ∫ z, w z ^ 2 ∂μZ) +
            2 * ((∫ z, f₂ z ^ 2 ∂μZ) * ∫ z, w z ^ 2 ∂μZ)) /
          estResidualDensity μZ p_e u_m u_σ t ^ 2 := by
          gcongr; exact hsq2.trans (add_le_add (mul_le_mul_of_nonneg_left hcs1 zero_le_two)
            (mul_le_mul_of_nonneg_left hcs2 zero_le_two))
    _ = (2 * ∫ z, f₁ z ^ 2 ∂μZ + 2 * ∫ z, f₂ z ^ 2 ∂μZ) *
          ((∫ z, w z ^ 2 ∂μZ) / estResidualDensity μZ p_e u_m u_σ t ^ 2) := by ring
    _ ≤ (4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ) * t ^ 2 +
          4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_m z ^ 2 ∂μZ) +
          2 * univariateScore p_e t ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ)) *
          (((1 + C_σ) / (1 - C_σ)) ^ 2 *
            Real.exp (4 * (C_m + C_σ * |t|) * |univariateScore p_e t| +
              2 * C_ρ * (C_m + C_σ * |t|) ^ 2)) := by
          have h1 : 0 ≤ (4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ) * t ^ 2 +
              4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (∫ z, u_m z ^ 2 ∂μZ) +
              2 * univariateScore p_e t ^ 2 * (∫ z, u_σ z ^ 2 ∂μZ)) := by
            have huσ0 : 0 ≤ ∫ z, u_σ z ^ 2 ∂μZ := integral_nonneg fun _ ↦ sq_nonneg _
            have hum0 : 0 ≤ ∫ z, u_m z ^ 2 ∂μZ := integral_nonneg fun _ ↦ sq_nonneg _
            positivity
          exact mul_le_mul h2f_le hratio_le
            (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) h1

end EstimatedResidualScore

end Papers.arxiv_2308_09207
