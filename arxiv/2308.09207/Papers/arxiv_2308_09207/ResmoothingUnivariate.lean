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

public import Papers.arxiv_2308_09207.IntegrationByParts
public import Papers.arxiv_2308_09207.ResmoothingCore

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Univariate Gaussian Kernel Resmoothing Inequalities

Complete formalization of Section 3.1 and Appendix B of Harvey Klyne and Rajen D. Shah,
*Average partial effect estimation using double machine learning*
(`main_aos.tex`).

## Main declarations

- **Univariate shifted-moment and score-weighted resmoothing bounds**:
  - `resmooth_univariate_sq_and_deriv_le`: deterministic shifted-moment Taylor bounds
    `∫ (Δ * K_h)^2 p ≤ A + C_A h^2 B` and `∫ ((Δ * K_h)')^2 p ≤ h⁻² A + C_D B` for bounded
    measurable `Δ` (with no smoothness assumed on `Δ`) and small bandwidth `h`.
  - `resmooth_univariate_score_sq_le`: sharp integration-by-parts + Young's-inequality bound
    `∫ ρ^2 (Δ * K_h)^2 p ≤ 2 C ∫ (Δ * K_h)^2 p + 4 ∫ ((Δ * K_h)')^2 p`.
- **Main theorem**:
  - `resmooth_hrate_theorem`: proves `A_f^{(n)} = O_𝒫(n^{-α})` and
    `E_f^{(n)} = O_𝒫(n^{2γ - α}) = o_𝒫(1)` for `h_n = c n^{-γ}` with `γ ∈ [α/4, α/2)`.
- **Non-vacuity witness**:
  - `exists_resmooth_hrate_witness`: joint witness for `resmooth_hrate_theorem` with a
    discontinuous (jump-perturbed) regression estimator on a two-parameter quadratic Gaussian
    model.

## Source correspondence

- `main_aos.tex`:
  - Section 3.1 (`\label{thm:hrate}`, lines 486–519) and Appendix B (lines 1388–1567):
    `resmooth_univariate_sq_and_deriv_le`, `resmooth_univariate_score_sq_le`,
    `resmooth_hrate_theorem`.

## Formalization Notes

- Appendix B (line 1463): the source proof bounds the cross term
  `∫ ρ (Δ * K_h) (Δ * K_h)' p` by pulling out `sup |Δ|`, which only gives `O_𝒫(n^{γ - α/2})`
  rather than the claimed `O_𝒫(n^{2γ - α})`. In `resmooth_univariate_score_sq_le` we apply
  pointwise Young's inequality `-2 (ρ u) u' ≤ (1/2) (ρ u)^2 + 2 (u')^2` inside the IBP identity,
  recovering the sharp bound `∫ ρ^2 (Δ * K_h)^2 p ≤ 2 C ∫ (Δ * K_h)^2 p + 4 ∫ ((Δ * K_h)')^2 p`
  and proving the exact stated rate `E_f^{(n)} = O_𝒫(n^{2γ - α}) = o_𝒫(1)`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

/-! ### 1. Elementary Helpers: 1D Taylor Upper Bound and Gaussian Exponential Moments -/

section Helpers

private lemma integrable_of_integral_eq_one_rs {p : ℝ → ℝ} (hint : ∫ x, p x = 1) :
    Integrable p volume := by
  by_contra h
  rw [integral_undef h] at hint
  exact zero_ne_one hint

private lemma isProbabilityMeasure_withDensity_rs {p : ℝ → ℝ} (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  have hint_p := integrable_of_integral_eq_one_rs hint
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall fun x ↦ (hpos x).le), hint,
    ENNReal.ofReal_one]

private lemma integrable_withDensity_rs_iff {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) {g : ℝ → ℝ} :
    Integrable g (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) ↔
      Integrable (fun x ↦ g x * p x) volume := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm])

private lemma integral_withDensity_rs_eq {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) = ∫ x, g x * p x := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm])

private lemma taylor_upper_of_abs_deriv_deriv_le {f : ℝ → ℝ} {M x : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hM : ∀ s, |s| ≤ |x| → |deriv (deriv f) s| ≤ M) :
    f x ≤ f 0 + x * deriv f 0 + (x ^ 2 / 2) * M := by
  set q : ℝ → ℝ := fun t ↦ f 0 + t * deriv f 0 + (M / 2) * t ^ 2 - f t
  have hq_deriv : ∀ t, HasDerivAt q (deriv f 0 + M * t - deriv f t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ f 0 + s * deriv f 0) (deriv f 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (deriv f 0)).const_add (f 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2) (M * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2)
          ((M / 2) * ((2 : ℕ) * t ^ (2 - 1) * 1)) t := by
        simpa only [id_eq, Pi.pow_apply] using ((hasDerivAt_id t).pow 2).const_mul (M / 2)
      exact hsq.congr_deriv (by ring)
    exact (h1.add h2).sub (hf t).hasDerivAt
  have hq'_eq : deriv q = fun t ↦ deriv f 0 + M * t - deriv f t := funext fun t ↦ (hq_deriv t).deriv
  have hq''_deriv : ∀ t, HasDerivAt (deriv q) (M - deriv (deriv f) t) t := fun t ↦ by
    rw [hq'_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ deriv f 0 + M * s) M t := by
      simpa using ((hasDerivAt_id t).const_mul M).const_add (deriv f 0)
    exact h1.sub (hf' t).hasDerivAt
  have hq'_diff : Differentiable ℝ (deriv q) := fun t ↦ (hq''_deriv t).differentiableAt
  have hq_diff : Differentiable ℝ q := fun t ↦ (hq_deriv t).differentiableAt
  have hq0 : q 0 = 0 := by dsimp [q]; ring
  have hq'0 : deriv q 0 = 0 := by rw [hq'_eq]; ring
  have hq'_mono : MonotoneOn (deriv q) (Icc (-|x|) |x|) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-|x|) |x|)
      hq'_diff.continuous.continuousOn hq'_diff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hq''_deriv t).deriv]
    have habs : |t| ≤ |x| := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    linarith [le_of_abs_le (hM t habs)]
  have hq_nn : 0 ≤ q x := by
    rcases le_total 0 x with hx | hx
    · have hm : MonotoneOn q (Icc 0 |x|) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 |x|)
          hq_diff.continuous.continuousOn hq_diff.differentiableOn fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [← hq'0]
        exact hq'_mono ⟨by linarith [abs_nonneg x], abs_nonneg x⟩
          ⟨by linarith [ht.1, abs_nonneg x], ht.2.le⟩ ht.1.le
      have hxmem : x ∈ Icc 0 |x| := ⟨hx, le_abs_self x⟩
      exact hq0 ▸ hm ⟨le_rfl, abs_nonneg x⟩ hxmem hx
    · have ha : AntitoneOn q (Icc (-|x|) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-|x|) 0)
          hq_diff.continuous.continuousOn hq_diff.differentiableOn fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [← hq'0]
        exact hq'_mono ⟨ht.1.le, by linarith [ht.2, abs_nonneg x]⟩
          ⟨by linarith [abs_nonneg x], abs_nonneg x⟩ ht.2.le
      have hxmem : x ∈ Icc (-|x|) 0 := ⟨neg_abs_le x, hx⟩
      exact hq0 ▸ ha hxmem ⟨by linarith [abs_nonneg x], le_rfl⟩ hx
  dsimp only [q] at hq_nn
  linarith

private lemma integral_pow_two_mul_exp_quarter_gaussianReal (k : ℕ) :
    Integrable (fun w : ℝ ↦ w ^ (2 * k) * Real.exp (w ^ 2 / 4)) (gaussianReal 0 1) ∧
    ∫ w : ℝ, w ^ (2 * k) * Real.exp (w ^ 2 / 4) ∂gaussianReal 0 1 =
      Real.sqrt 2 * ((2 : ℝ) ^ k * ((2 * k - 1)‼ : ℝ)) := by
  have hpdf_eq (w : ℝ) :
      gaussianPDFReal 0 1 w * (w ^ (2 * k) * Real.exp (w ^ 2 / 4)) =
        Real.sqrt 2 * (gaussianPDFReal 0 2 w * w ^ (2 * k)) := by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, NNReal.coe_ofNat, mul_one]
    have hsqrt : Real.sqrt (2 * Real.pi * 2) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
      rw [mul_comm (2 * Real.pi) 2, Real.sqrt_mul zero_le_two]
    have hexp : Real.exp (-(w ^ 2 / 2)) * Real.exp (w ^ 2 / 4) =
        Real.exp (-(w ^ 2 / (2 * 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsqrt, mul_inv]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) * (w ^ (2 * k) * Real.exp (w ^ 2 / 4))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(w ^ 2 / 2)) * Real.exp (w ^ 2 / 4)) *
            w ^ (2 * k) := by rw [neg_div]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / (2 * 2))) * w ^ (2 * k) := by
            rw [hexp]
      _ = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-w ^ 2 / (2 * 2)) * w ^ (2 * k)) := by
            rw [neg_div]; field_simp [hs2, hpi]
  have hpow2_int : Integrable (fun w : ℝ ↦ w ^ (2 * k)) (gaussianReal 0 2) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hlp := memLp_id_gaussianReal' (μ := 0) (v := 2) (2 * k : ℕ) (ENNReal.natCast_ne_top _)
      have habs := hlp.integrable_norm_pow (by omega)
      refine habs.mono' (measurable_id.pow_const _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      simp [Real.norm_eq_abs]
  have hpow2_vol : Integrable (fun w : ℝ ↦ gaussianPDFReal 0 2 w * w ^ (2 * k)) volume := by
    have h2 : gaussianReal 0 2 =
        volume.withDensity (fun w ↦ ENNReal.ofReal (gaussianPDFReal 0 2 w)) :=
      gaussianReal_of_var_ne_zero 0 (by norm_num)
    rw [h2] at hpow2_int
    have hsm := (integrable_withDensity_iff_integrable_smul'
      (f := fun w ↦ ENNReal.ofReal (gaussianPDFReal 0 2 w))
      (measurable_gaussianPDFReal 0 2).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hpow2_int
    exact hsm.congr (.of_forall fun w ↦ by
      simp only [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 2 w), smul_eq_mul])
  have hint_vol : Integrable (fun w : ℝ ↦
      gaussianPDFReal 0 1 w * (w ^ (2 * k) * Real.exp (w ^ 2 / 4))) volume := by
    simp_rw [hpdf_eq]
    exact hpow2_vol.const_mul (Real.sqrt 2)
  have hint_g1 : Integrable (fun w : ℝ ↦ w ^ (2 * k) * Real.exp (w ^ 2 / 4))
      (gaussianReal 0 1) := by
    have h1 : gaussianReal 0 1 =
        volume.withDensity (fun w ↦ ENNReal.ofReal (gaussianPDFReal 0 1 w)) :=
      gaussianReal_of_var_ne_zero 0 one_ne_zero
    rw [h1, integrable_withDensity_iff_integrable_smul'
        (f := fun w ↦ ENNReal.ofReal (gaussianPDFReal 0 1 w))
        (measurable_gaussianPDFReal 0 1).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hint_vol.congr (.of_forall fun w ↦ by
      simp only [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 w), smul_eq_mul])
  refine ⟨hint_g1, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  simp_rw [hpdf_eq]
  rw [integral_const_mul]
  have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (m := 0) (v := 2) k
  simp only [sub_zero, NNReal.coe_ofNat] at hmom
  have hmom_vol : ∫ w : ℝ, gaussianPDFReal 0 2 w * w ^ (2 * k) =
      (2 : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) := by
    rw [← hmom, integral_gaussianReal_eq_integral_smul (by norm_num : (2 : ℝ≥0) ≠ 0)]
    simp only [smul_eq_mul]
  rw [hmom_vol]

private lemma integral_pow_odd_gaussianReal (k : ℕ) :
    ∫ w : ℝ, w ^ (2 * k + 1) ∂gaussianReal 0 1 = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal (m := 0) (v := 1) k
  simpa [centralMoment] using h

end Helpers

/-! ### 2. Univariate Shifted-Moment Taylor and Score-Weighted IBP Bounds -/

section UnivariateResmoothing

private lemma hasDerivAt_shifted_sq_integral {p Δ : ℝ → ℝ} {C M : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hΔ_meas : Measurable Δ) (hΔ_bdd : ∀ x, |Δ x| ≤ M) :
    (∀ t, HasDerivAt (fun s ↦ ∫ u, Δ u ^ 2 * p (u - s))
      (∫ u, -(Δ u ^ 2 * deriv p (u - t))) t) ∧
    (∀ t, HasDerivAt (deriv (fun s ↦ ∫ u, Δ u ^ 2 * p (u - s)))
      (∫ u, Δ u ^ 2 * deriv (deriv p) (u - t)) t) := by
  have hint_p : Integrable p volume := integrable_of_integral_eq_one_rs hint
  have hΔ2_le (u : ℝ) : Δ u ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd u) 2
  have hfirst (t₀ : ℝ) : HasDerivAt (fun s ↦ ∫ u, Δ u ^ 2 * p (u - s))
      (∫ u, -(Δ u ^ 2 * deriv p (u - t₀))) t₀ := by
    obtain ⟨g, hg_int, hg_bound⟩ :=
      exists_integrable_bound_deriv_and_deriv_deriv_sub hp hp' hpos hint hC t₀
    have hnbhd : Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
    have hF_meas : ∀ᶠ s in 𝓝 t₀,
        AEStronglyMeasurable (fun u ↦ Δ u ^ 2 * p (u - s)) volume :=
      Eventually.of_forall fun s ↦
        ((hΔ_meas.pow_const 2).mul (hp.continuous.measurable.comp
          (measurable_id.sub_const s))).aestronglyMeasurable
    have hF_int : Integrable (fun u ↦ Δ u ^ 2 * p (u - t₀)) volume := by
      refine (hint_p.comp_sub_right t₀ |>.const_mul (M ^ 2)).mono'
        (((hΔ_meas.pow_const 2).mul (hp.continuous.measurable.comp
          (measurable_id.sub_const t₀))).aestronglyMeasurable) (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos _).le)]
      exact mul_le_mul_of_nonneg_right (hΔ2_le u) (hpos _).le
    have hF'_meas : AEStronglyMeasurable (fun u ↦ -(Δ u ^ 2 * deriv p (u - t₀))) volume :=
      (((hΔ_meas.pow_const 2).mul ((measurable_deriv p).comp
        (measurable_id.sub_const t₀))).neg).aestronglyMeasurable
    have h_dom : ∀ᵐ u ∂volume, ∀ s ∈ Icc (t₀ - 1) (t₀ + 1),
        ‖-(Δ u ^ 2 * deriv p (u - s))‖ ≤ M ^ 2 * g u := .of_forall fun u s hs ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hΔ2_le u) (hg_bound u s hs).1 (abs_nonneg _) (sq_nonneg M)
    have h_diff : ∀ᵐ u ∂volume, ∀ s ∈ Icc (t₀ - 1) (t₀ + 1),
        HasDerivAt (fun r ↦ Δ u ^ 2 * p (u - r)) (-(Δ u ^ 2 * deriv p (u - s))) s :=
      .of_forall fun u s _ ↦ by
        have hsub : HasDerivAt (fun r : ℝ ↦ u - r) (-1) s := (hasDerivAt_id s).const_sub u
        have hcomp := ((hp (u - s)).hasDerivAt.comp s hsub).const_mul (Δ u ^ 2)
        exact hcomp.congr_deriv (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnbhd hF_meas hF_int hF'_meas
      h_dom (hg_int.const_mul (M ^ 2)) h_diff).2
  refine ⟨hfirst, fun t₀ ↦ ?_⟩
  have hderiv_eq : deriv (fun s ↦ ∫ u, Δ u ^ 2 * p (u - s)) =
      fun s ↦ ∫ u, -(Δ u ^ 2 * deriv p (u - s)) := funext fun s ↦ (hfirst s).deriv
  rw [hderiv_eq]
  obtain ⟨g, hg_int, hg_bound⟩ :=
    exists_integrable_bound_deriv_and_deriv_deriv_sub hp hp' hpos hint hC t₀
  have hnbhd : Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ s in 𝓝 t₀,
      AEStronglyMeasurable (fun u ↦ -(Δ u ^ 2 * deriv p (u - s))) volume :=
    Eventually.of_forall fun s ↦
      (((hΔ_meas.pow_const 2).mul ((measurable_deriv p).comp
        (measurable_id.sub_const s))).neg).aestronglyMeasurable
  have hF_int : Integrable (fun u ↦ -(Δ u ^ 2 * deriv p (u - t₀))) volume := by
    refine (hg_int.const_mul (M ^ 2)).mono'
      ((((hΔ_meas.pow_const 2).mul ((measurable_deriv p).comp
        (measurable_id.sub_const t₀))).neg).aestronglyMeasurable) (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hΔ2_le u)
      (hg_bound u t₀ ⟨by linarith, by linarith⟩).1 (abs_nonneg _) (sq_nonneg M)
  have hF'_meas : AEStronglyMeasurable (fun u ↦ Δ u ^ 2 * deriv (deriv p) (u - t₀)) volume :=
    ((hΔ_meas.pow_const 2).mul ((measurable_deriv (deriv p)).comp
      (measurable_id.sub_const t₀))).aestronglyMeasurable
  have h_dom : ∀ᵐ u ∂volume, ∀ s ∈ Icc (t₀ - 1) (t₀ + 1),
      ‖Δ u ^ 2 * deriv (deriv p) (u - s)‖ ≤ M ^ 2 * g u := .of_forall fun u s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hΔ2_le u) (hg_bound u s hs).2 (abs_nonneg _) (sq_nonneg M)
  have h_diff : ∀ᵐ u ∂volume, ∀ s ∈ Icc (t₀ - 1) (t₀ + 1),
      HasDerivAt (fun r ↦ -(Δ u ^ 2 * deriv p (u - r)))
        (Δ u ^ 2 * deriv (deriv p) (u - s)) s := .of_forall fun u s _ ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ u - r) (-1) s := (hasDerivAt_id s).const_sub u
    have hcomp := (((hp' (u - s)).hasDerivAt.comp s hsub).const_mul (Δ u ^ 2)).neg
    exact hcomp.congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnbhd hF_meas hF_int hF'_meas
    h_dom (hg_int.const_mul (M ^ 2)) h_diff).2

private lemma abs_deriv_deriv_shifted_sq_integral_le {p Δ : ℝ → ℝ} {C M : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hΔ_meas : Measurable Δ) (hΔ_bdd : ∀ x, |Δ x| ≤ M) (t : ℝ) :
    |deriv (deriv (fun s ↦ ∫ u, Δ u ^ 2 * p (u - s))) t| ≤
      (9 * C + 2 * C ^ 2) * (1 + t ^ 2) * Real.exp ((9 * C / 2) * t ^ 2) *
        Real.sqrt (∫ u, Δ u ^ 4 * p u) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hp_meas : Measurable p := hp.continuous.measurable
  set μ_p := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have _ : IsProbabilityMeasure μ_p := isProbabilityMeasure_withDensity_rs hpos hint
  have hsub := hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hC
  have hsecond := (hasDerivAt_shifted_sq_integral hp hp' hpos hint hC hΔ_meas hΔ_bdd).2 t
  rw [hsecond.deriv]
  set ρ := univariateScore p
  have hρ_cont : Continuous ρ := continuous_univariateScore hp hp' hpos
  have hpt (u : ℝ) : |Δ u ^ 2 * deriv (deriv p) (u - t)| ≤
      ((C + 2 * C ^ 2 * t ^ 2) * Real.exp ((C / 2) * t ^ 2) * (Δ u ^ 2 * Real.exp (-t * ρ u)) +
        2 * Real.exp ((C / 2) * t ^ 2) * (Δ u ^ 2 * (ρ u ^ 2 * Real.exp (-t * ρ u)))) * p u := by
    rw [deriv_deriv_eq_univariateScore hp hp' hpos (u - t), abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_mul, abs_of_pos (hpos _)]
    have hdiff := abs_univariateScore_sub_le hp hp' hpos hC (u - t) u
    rw [show (u - t) - u = -t by ring, abs_neg] at hdiff
    have hρ_sq : ρ (u - t) ^ 2 ≤ 2 * C ^ 2 * t ^ 2 + 2 * ρ u ^ 2 := by
      have htri : |ρ (u - t)| ≤ C * |t| + |ρ u| := by
        have h1 := abs_add_le (ρ (u - t) - ρ u) (ρ u)
        rw [sub_add_cancel] at h1; linarith
      have hsq1 : ρ (u - t) ^ 2 ≤ (C * |t| + |ρ u|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      nlinarith [sq_nonneg (C * |t| - |ρ u|), sq_abs t, sq_abs (ρ u)]
    have hcoef : |deriv ρ (u - t) + ρ (u - t) ^ 2| ≤ C + 2 * C ^ 2 * t ^ 2 + 2 * ρ u ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg (ρ (u - t)))]
      linarith [hC (u - t), hρ_sq]
    have hrat := density_ratio_le_exp_add hp hp' hpos hC u (-t)
    rw [show u + -t = u - t by ring, div_le_iff₀ (hpos u)] at hrat
    have hexp_eq : Real.exp (-t * ρ u + (-t) ^ 2 / 2 * C) =
        Real.exp ((C / 2) * t ^ 2) * Real.exp (-t * ρ u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq] at hrat
    calc Δ u ^ 2 * (|deriv ρ (u - t) + ρ (u - t) ^ 2| * p (u - t))
        ≤ Δ u ^ 2 * ((C + 2 * C ^ 2 * t ^ 2 + 2 * ρ u ^ 2) *
            (Real.exp ((C / 2) * t ^ 2) * Real.exp (-t * ρ u) * p u)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hcoef hrat (hpos _).le (by positivity))
            (sq_nonneg _)
      _ = ((C + 2 * C ^ 2 * t ^ 2) * Real.exp ((C / 2) * t ^ 2) * (Δ u ^ 2 * Real.exp (-t * ρ u)) +
            2 * Real.exp ((C / 2) * t ^ 2) * (Δ u ^ 2 * (ρ u ^ 2 * Real.exp (-t * ρ u)))) *
            p u := by ring
  have hΔ2_lp : MemLp (fun u ↦ Δ u ^ 2) (ENNReal.ofReal 2) μ_p := by
    rw [ENNReal.ofReal_ofNat]
    refine MemLp.of_bound (hΔ_meas.pow_const 2).aestronglyMeasurable (M ^ 2) (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd u) 2
  have hexp_lp (a : ℝ) : MemLp (fun u ↦ Real.exp (a * ρ u)) (ENNReal.ofReal 2) μ_p := by
    rw [show ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num]
    exact hsub.memLp_exp_mul a 2
  have hρ4_lp : MemLp (fun u ↦ ρ u ^ 4) (ENNReal.ofReal 2) μ_p := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq (hρ_cont.pow 4).aestronglyMeasurable).mpr ?_
    rw [integrable_withDensity_rs_iff hp_meas hpos]
    have h8 := integrable_univariateScore_pow_two_mul_mul hp hp' hpos hint hC 4
    exact h8.congr (.of_forall fun u ↦ by dsimp [ρ]; ring)
  have hρ2exp_lp : MemLp (fun u ↦ ρ u ^ 2 * Real.exp (-t * ρ u)) (ENNReal.ofReal 2) μ_p := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq
      (((hρ_cont.pow 2).mul ((continuous_const.mul hρ_cont).rexp)).aestronglyMeasurable)).mpr ?_
    have h1 := hρ4_lp; rw [ENNReal.ofReal_ofNat] at h1
    have h2 := hexp_lp (-2 * t); rw [ENNReal.ofReal_ofNat] at h2
    refine (h1.integrable_mul h2).congr (.of_forall fun u ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]; ring_nf
  have ht1_int : Integrable (fun u ↦ Δ u ^ 2 * Real.exp (-t * ρ u)) μ_p := by
    have h1 := hΔ2_lp; rw [ENNReal.ofReal_ofNat] at h1
    have h2 := hexp_lp (-t); rw [ENNReal.ofReal_ofNat] at h2
    exact h1.integrable_mul h2
  have ht2_int : Integrable (fun u ↦ Δ u ^ 2 * (ρ u ^ 2 * Real.exp (-t * ρ u))) μ_p := by
    have h1 := hΔ2_lp; rw [ENNReal.ofReal_ofNat] at h1
    have h2 := hρ2exp_lp; rw [ENNReal.ofReal_ofNat] at h2
    exact h1.integrable_mul h2
  have hrhs_int_vol : Integrable (fun u ↦
      ((C + 2 * C ^ 2 * t ^ 2) * Real.exp ((C / 2) * t ^ 2) * (Δ u ^ 2 * Real.exp (-t * ρ u)) +
        2 * Real.exp ((C / 2) * t ^ 2) * (Δ u ^ 2 * (ρ u ^ 2 * Real.exp (-t * ρ u)))) * p u)
      volume :=
    (integrable_withDensity_rs_iff hp_meas hpos).mp
      ((ht1_int.const_mul _).add (ht2_int.const_mul _))
  have hlhs_int_vol : Integrable (fun u ↦ |Δ u ^ 2 * deriv (deriv p) (u - t)|) volume :=
    hrhs_int_vol.mono'
      ((continuous_abs.measurable.comp ((hΔ_meas.pow_const 2).mul ((measurable_deriv (deriv p)).comp
        (measurable_id.sub_const t)))).aestronglyMeasurable)
      (.of_forall fun u ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt u)
  set B : ℝ := Real.sqrt (∫ u, Δ u ^ 4 * p u)
  have hB_eq : (∫ u, (Δ u ^ 2) ^ (2 : ℝ) ∂μ_p) ^ (1 / (2 : ℝ)) = B := by
    rw [← Real.sqrt_eq_rpow, integral_withDensity_rs_eq hp_meas hpos]
    congr 1; exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [Real.rpow_two]; ring)
  have hterm1 : ∫ u, Δ u ^ 2 * Real.exp (-t * ρ u) ∂μ_p ≤ B * Real.exp (4 * C * t ^ 2) := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun _ ↦ (Real.exp_pos _).le) hΔ2_lp (hexp_lp (-t))
    rw [hB_eq] at hcs
    have hexp_le : (∫ u, (Real.exp (-t * ρ u)) ^ (2 : ℝ) ∂μ_p) ^ (1 / (2 : ℝ)) ≤
        Real.exp (4 * C * t ^ 2) := by
      have heq : (fun u ↦ (Real.exp (-t * ρ u)) ^ (2 : ℝ)) = fun u ↦ Real.exp ((-2 * t) * ρ u) :=
        funext fun u ↦ by rw [← Real.exp_mul]; congr 1; ring
      rw [heq]
      have hmgf := hsub.mgf_le (-2 * t)
      simp only [mgf] at hmgf
      have hmgf' : ∫ u, Real.exp ((-2 * t) * ρ u) ∂μ_p ≤ Real.exp ((2 * C) * (-2 * t) ^ 2 / 2) := by
        simpa [mgf, μ_p] using
          (show ∫ u, Real.exp ((-2 * t) * ρ u) ∂μ_p ≤ Real.exp ((2 * C) * (-2 * t) ^ 2 / 2) from
            hmgf)
      calc (∫ u, Real.exp ((-2 * t) * ρ u) ∂μ_p) ^ (1 / (2 : ℝ))
          ≤ (Real.exp ((2 * C) * (-2 * t) ^ 2 / 2)) ^ (1 / (2 : ℝ)) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf' (by norm_num)
        _ = Real.exp (2 * C * t ^ 2) := by rw [← Real.exp_mul]; congr 1; ring
        _ ≤ Real.exp (4 * C * t ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    exact hcs.trans (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _))
  have hterm2 : ∫ u, Δ u ^ 2 * (ρ u ^ 2 * Real.exp (-t * ρ u)) ∂μ_p ≤
      B * (4 * C * Real.exp (4 * C * t ^ 2)) := by
    have hcs1 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hΔ2_lp hρ2exp_lp
    rw [hB_eq] at hcs1
    have hcs2 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun u ↦ by positivity)
      (.of_forall fun _ ↦ (Real.exp_pos _).le) hρ4_lp (hexp_lp (-2 * t))
    have hsq_eq : ∫ u, (ρ u ^ 2 * Real.exp (-t * ρ u)) ^ (2 : ℝ) ∂μ_p =
        ∫ u, ρ u ^ 4 * Real.exp ((-2 * t) * ρ u) ∂μ_p :=
      integral_congr_ae (.of_forall fun u ↦ by
        dsimp only; rw [Real.rpow_two, mul_pow, ← pow_mul, ← Real.exp_nat_mul]; ring_nf)
    have hρ8_le : (∫ u, (ρ u ^ 4) ^ (2 : ℝ) ∂μ_p) ^ (1 / (2 : ℝ)) ≤ 16 * C ^ 2 := by
      have heq : ∫ u, (ρ u ^ 4) ^ (2 : ℝ) ∂μ_p = ∫ u, ρ u ^ (2 * 4) * p u := by
        rw [integral_withDensity_rs_eq hp_meas hpos]
        exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [Real.rpow_two]; ring)
      rw [heq, ← Real.sqrt_eq_rpow]
      have h8 := integral_univariateScore_pow_two_mul_mul_le hp hp' hpos hint hC 4
      have hdf : ((2 * 4 - 1)‼ : ℝ) = 105 := by norm_num [Nat.doubleFactorial]
      rw [hdf] at h8
      calc Real.sqrt (∫ u, ρ u ^ (2 * 4) * p u)
          ≤ Real.sqrt (C ^ 4 * 105) := Real.sqrt_le_sqrt h8
        _ ≤ Real.sqrt ((16 * C ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (C ^ 2)])
        _ = 16 * C ^ 2 := Real.sqrt_sq (by positivity)
    have hexp4_le : (∫ u, (Real.exp ((-2 * t) * ρ u)) ^ (2 : ℝ) ∂μ_p) ^ (1 / (2 : ℝ)) ≤
        Real.exp (8 * C * t ^ 2) := by
      have heq : (fun u ↦ (Real.exp ((-2 * t) * ρ u)) ^ (2 : ℝ)) =
          fun u ↦ Real.exp ((-4 * t) * ρ u) :=
        funext fun u ↦ by rw [← Real.exp_mul]; congr 1; ring
      rw [heq]
      have hmgf := hsub.mgf_le (-4 * t)
      simp only [mgf] at hmgf
      have hmgf' : ∫ u, Real.exp ((-4 * t) * ρ u) ∂μ_p ≤ Real.exp ((2 * C) * (-4 * t) ^ 2 / 2) := by
        simpa [mgf, μ_p] using
          (show ∫ u, Real.exp ((-4 * t) * ρ u) ∂μ_p ≤ Real.exp ((2 * C) * (-4 * t) ^ 2 / 2) from
            hmgf)
      calc (∫ u, Real.exp ((-4 * t) * ρ u) ∂μ_p) ^ (1 / (2 : ℝ))
          ≤ (Real.exp ((2 * C) * (-4 * t) ^ 2 / 2)) ^ (1 / (2 : ℝ)) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf' (by norm_num)
        _ = Real.exp (8 * C * t ^ 2) := by rw [← Real.exp_mul]; congr 1; ring
    have hprod_le : ∫ u, (ρ u ^ 2 * Real.exp (-t * ρ u)) ^ (2 : ℝ) ∂μ_p ≤
        (4 * C * Real.exp (4 * C * t ^ 2)) ^ 2 := by
      rw [hsq_eq]
      calc ∫ u, ρ u ^ 4 * Real.exp ((-2 * t) * ρ u) ∂μ_p
          ≤ (16 * C ^ 2) * Real.exp (8 * C * t ^ 2) :=
            hcs2.trans (mul_le_mul hρ8_le hexp4_le (Real.rpow_nonneg
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.exp_pos _).le _) _) (by positivity))
        _ = (4 * C * Real.exp (4 * C * t ^ 2)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hroot : (∫ u, (ρ u ^ 2 * Real.exp (-t * ρ u)) ^ (2 : ℝ) ∂μ_p) ^ (1 / (2 : ℝ)) ≤
        4 * C * Real.exp (4 * C * t ^ 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (∫ u, (ρ u ^ 2 * Real.exp (-t * ρ u)) ^ (2 : ℝ) ∂μ_p)
          ≤ Real.sqrt ((4 * C * Real.exp (4 * C * t ^ 2)) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = 4 * C * Real.exp (4 * C * t ^ 2) := Real.sqrt_sq (by positivity)
    exact hcs1.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))
  calc |∫ u, Δ u ^ 2 * deriv (deriv p) (u - t)|
      ≤ ∫ u, |Δ u ^ 2 * deriv (deriv p) (u - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ u, ((C + 2 * C ^ 2 * t ^ 2) * Real.exp ((C / 2) * t ^ 2) *
          (Δ u ^ 2 * Real.exp (-t * ρ u)) +
          2 * Real.exp ((C / 2) * t ^ 2) * (Δ u ^ 2 * (ρ u ^ 2 * Real.exp (-t * ρ u)))) * p u :=
        integral_mono hlhs_int_vol hrhs_int_vol hpt
    _ = (C + 2 * C ^ 2 * t ^ 2) * Real.exp ((C / 2) * t ^ 2) *
          ∫ u, Δ u ^ 2 * Real.exp (-t * ρ u) ∂μ_p +
        2 * Real.exp ((C / 2) * t ^ 2) *
          ∫ u, Δ u ^ 2 * (ρ u ^ 2 * Real.exp (-t * ρ u)) ∂μ_p := by
        rw [← integral_withDensity_rs_eq hp_meas hpos,
          integral_add (ht1_int.const_mul _) (ht2_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (C + 2 * C ^ 2 * t ^ 2) * Real.exp ((C / 2) * t ^ 2) * (B * Real.exp (4 * C * t ^ 2)) +
        2 * Real.exp ((C / 2) * t ^ 2) * (B * (4 * C * Real.exp (4 * C * t ^ 2))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hterm1 (by positivity))
          (mul_le_mul_of_nonneg_left hterm2 (by positivity))
    _ = (9 * C + 2 * C ^ 2 * t ^ 2) * Real.exp ((9 * C / 2) * t ^ 2) * B := by
        have hexp : Real.exp ((C / 2) * t ^ 2) * Real.exp (4 * C * t ^ 2) =
            Real.exp ((9 * C / 2) * t ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (C + 2 * C ^ 2 * t ^ 2) * Real.exp ((C / 2) * t ^ 2) * (B * Real.exp (4 * C * t ^ 2)) +
              2 * Real.exp ((C / 2) * t ^ 2) * (B * (4 * C * Real.exp (4 * C * t ^ 2)))
            = (9 * C + 2 * C ^ 2 * t ^ 2) *
                (Real.exp ((C / 2) * t ^ 2) * Real.exp (4 * C * t ^ 2)) * B := by ring
          _ = (9 * C + 2 * C ^ 2 * t ^ 2) * Real.exp ((9 * C / 2) * t ^ 2) * B := by rw [hexp]
    _ ≤ (9 * C + 2 * C ^ 2) * (1 + t ^ 2) * Real.exp ((9 * C / 2) * t ^ 2) * B := by
        have hpoly : 9 * C + 2 * C ^ 2 * t ^ 2 ≤ (9 * C + 2 * C ^ 2) * (1 + t ^ 2) := by
          nlinarith [sq_nonneg t, sq_nonneg C]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (Real.sqrt_nonneg _)

/-- **Univariate Shifted-Moment Resmoothing Bounds**: for a twice-differentiable positive
unit-integral density `p` with `C`-Lipschitz score, any bounded measurable `Δ` (`|Δ| ≤ M`, with no
smoothness assumed), and any bandwidth `0 < h` satisfying `(9 * C / 2) * h ^ 2 ≤ 1 / 4`, the
Gaussian resmoothed error `resmoothEst h Δ` and its derivative satisfy explicit `L²` bounds in
terms of `A = ∫ Δ^2 p` and `B = √(∫ Δ^4 p)`. -/
theorem resmooth_univariate_sq_and_deriv_le {p Δ : ℝ → ℝ} {C M h : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hΔ_meas : Measurable Δ) (hM : 0 ≤ M) (hΔ_bdd : ∀ x, |Δ x| ≤ M)
    (hh : 0 < h) (hh_small : (9 * C / 2) * h ^ 2 ≤ 1 / 4) :
    ∫ x, resmoothEst h Δ x ^ 2 * p x ≤
      (∫ x, Δ x ^ 2 * p x) +
        h ^ 2 * ((9 * C + 2 * C ^ 2) * Real.sqrt 2 * (1 + 6 / (18 * C))) *
          Real.sqrt (∫ x, Δ x ^ 4 * p x) ∧
    ∫ x, deriv (resmoothEst h Δ) x ^ 2 * p x ≤
      h⁻¹ ^ 2 * (∫ x, Δ x ^ 2 * p x) +
        ((9 * C + 2 * C ^ 2) * Real.sqrt 2 * (6 + 60 / (18 * C))) *
          Real.sqrt (∫ x, Δ x ^ 4 * p x) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hint_p : Integrable p volume := integrable_of_integral_eq_one_rs hint
  have hp_meas : Measurable p := hp.continuous.measurable
  set ψ : ℝ → ℝ := fun t ↦ ∫ u, Δ u ^ 2 * p (u - t)
  set c₁ : ℝ := 9 * C + 2 * C ^ 2
  set c₂ : ℝ := 9 * C / 2
  set B : ℝ := Real.sqrt (∫ x, Δ x ^ 4 * p x)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hh2_le : h ^ 2 ≤ 1 / (18 * C) := by
    dsimp [c₂] at hh_small; rw [le_div_iff₀ (by positivity)]; linarith
  have hψ_shift (t : ℝ) : ∫ x, Δ (x + t) ^ 2 * p x = ψ t := by
    dsimp only [ψ]
    rw [← integral_add_right_eq_self (fun u ↦ Δ u ^ 2 * p (u - t)) t]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [add_sub_cancel_right])
  have hψ_0 : ψ 0 = ∫ x, Δ x ^ 2 * p x := by simp [ψ]
  have hψ_bdd (t : ℝ) : |ψ t| ≤ M ^ 2 := by
    rw [← hψ_shift t]
    calc |∫ x, Δ (x + t) ^ 2 * p x|
        ≤ ∫ x, |Δ (x + t) ^ 2 * p x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, M ^ 2 * p x := by
          refine integral_mono ?_ (hint_p.const_mul (M ^ 2)) fun x ↦ ?_
          · refine (hint_p.const_mul (M ^ 2)).mono'
              ((continuous_abs.measurable.comp
                (((hΔ_meas.comp (measurable_id.add_const t)).pow_const 2).mul hp_meas)
                ).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg _),
              abs_of_pos (hpos x), ← sq_abs]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd _) 2)
              (hpos x).le
          · rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (hpos x), ← sq_abs]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd _) 2)
              (hpos x).le
      _ = M ^ 2 := by rw [integral_const_mul, hint, mul_one]
  have hψ_diff := hasDerivAt_shifted_sq_integral hp hp' hpos hint hC hΔ_meas hΔ_bdd
  have hψ_taylor (w : ℝ) :
      ψ (h * w) ≤ ψ 0 + (h * w) * deriv ψ 0 +
        (h ^ 2 / 2) * c₁ * B * (w ^ 2 + (1 / (18 * C)) * w ^ 4) * Real.exp (w ^ 2 / 4) := by
    have hM_bound (s : ℝ) (hs : |s| ≤ |h * w|) :
        |deriv (deriv ψ) s| ≤ c₁ * (1 + (h * w) ^ 2) * Real.exp (c₂ * (h * w) ^ 2) * B := by
      have hs2 : s ^ 2 ≤ (h * w) ^ 2 := by
        rw [← sq_abs s, ← sq_abs (h * w)]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      have hbase := abs_deriv_deriv_shifted_sq_integral_le hp hp' hpos hint hC hΔ_meas hΔ_bdd s
      refine hbase.trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
        (Real.sqrt_nonneg _)
      · exact mul_le_mul_of_nonneg_left (by linarith) hc₁_pos.le
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs2 hc₂_pos.le)
    have ht := taylor_upper_of_abs_deriv_deriv_le (fun s ↦ (hψ_diff.1 s).differentiableAt)
      (fun s ↦ (hψ_diff.2 s).differentiableAt) hM_bound
    refine ht.trans ?_
    have hexp_le : Real.exp (c₂ * (h * w) ^ 2) ≤ Real.exp (w ^ 2 / 4) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : c₂ * (h * w) ^ 2 = (c₂ * h ^ 2) * w ^ 2 := by ring
      rw [h1]; nlinarith [sq_nonneg w]
    have hpoly_le : 1 + (h * w) ^ 2 ≤ 1 + (1 / (18 * C)) * w ^ 2 := by
      have h1 : (h * w) ^ 2 = h ^ 2 * w ^ 2 := by ring
      rw [h1]; nlinarith [sq_nonneg w]
    have hrem : ((h * w) ^ 2 / 2) * (c₁ * (1 + (h * w) ^ 2) * Real.exp (c₂ * (h * w) ^ 2) * B) ≤
        (h ^ 2 / 2) * c₁ * B * (w ^ 2 + (1 / (18 * C)) * w ^ 4) * Real.exp (w ^ 2 / 4) := by
      have hstep : (1 + (h * w) ^ 2) * Real.exp (c₂ * (h * w) ^ 2) ≤
          (1 + (1 / (18 * C)) * w ^ 2) * Real.exp (w ^ 2 / 4) :=
        mul_le_mul hpoly_le hexp_le (Real.exp_pos _).le (by positivity)
      calc ((h * w) ^ 2 / 2) * (c₁ * (1 + (h * w) ^ 2) * Real.exp (c₂ * (h * w) ^ 2) * B)
          = (h ^ 2 / 2) * c₁ * B * w ^ 2 * ((1 + (h * w) ^ 2) * Real.exp (c₂ * (h * w) ^ 2)) := by
            ring
        _ ≤ (h ^ 2 / 2) * c₁ * B * w ^ 2 *
              ((1 + (1 / (18 * C)) * w ^ 2) * Real.exp (w ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (h ^ 2 / 2) * c₁ * B * (w ^ 2 + (1 / (18 * C)) * w ^ 4) * Real.exp (w ^ 2 / 4) := by
            ring
    linarith
  have hψ_cont : Continuous ψ :=
    Differentiable.continuous fun s ↦ (hψ_diff.1 s).differentiableAt
  have hψ_hw_int : Integrable (fun w : ℝ ↦ ψ (h * w)) (gaussianReal 0 1) :=
    Integrable.of_bound (hψ_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (M ^ 2) (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd _)
  have hq1 := integral_pow_two_mul_exp_quarter_gaussianReal 1
  have hq2 := integral_pow_two_mul_exp_quarter_gaussianReal 2
  have hq3 := integral_pow_two_mul_exp_quarter_gaussianReal 3
  have hgauss_w1 : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hgauss_w2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hgauss_w3 : Integrable (fun w : ℝ ↦ w ^ 3) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 3 (by simp)).integrable_norm_pow
      (by norm_num)
    refine h.mono' (measurable_id.pow_const 3).aestronglyMeasurable (.of_forall fun w ↦ ?_)
    simp [Real.norm_eq_abs]
  -- Bound 1: ∫ (resmoothEst h Δ x)^2 * p x
  have hbound1 : ∫ x, resmoothEst h Δ x ^ 2 * p x ≤
      ψ 0 + h ^ 2 * (c₁ * Real.sqrt 2 * (1 + 6 / (18 * C))) * B := by
    have hpt_jensen (x : ℝ) :
        resmoothEst h Δ x ^ 2 ≤ ∫ w, Δ (x + h * w) ^ 2 ∂gaussianReal 0 1 := by
      rw [resmoothEst_def]
      have hg_lp : MemLp (fun w ↦ Δ (x + h * w)) (ENNReal.ofReal 2) (gaussianReal 0 1) := by
        rw [ENNReal.ofReal_ofNat]
        exact MemLp.of_bound
          (hΔ_meas.comp (measurable_const.add
            (measurable_const.mul measurable_id))).aestronglyMeasurable
          M (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hΔ_bdd _)
      have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hg_lp
        (memLp_const (1 : ℝ))
      have habs : |∫ w, Δ (x + h * w) ∂gaussianReal 0 1| ≤
          Real.sqrt (∫ w, Δ (x + h * w) ^ 2 ∂gaussianReal 0 1) := by
        calc |∫ w, Δ (x + h * w) ∂gaussianReal 0 1|
            ≤ ∫ w, ‖Δ (x + h * w)‖ * ‖(1 : ℝ)‖ ∂gaussianReal 0 1 :=
              abs_integral_le_integral_abs.trans_eq
                (integral_congr_ae (.of_forall fun w ↦ by simp [Real.norm_eq_abs]))
          _ ≤ (∫ w, ‖Δ (x + h * w)‖ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) *
                (∫ _w, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) := hcs
          _ = Real.sqrt (∫ w, Δ (x + h * w) ^ 2 ∂gaussianReal 0 1) := by
              rw [← Real.sqrt_eq_rpow]
              simp only [norm_one, Real.one_rpow, integral_const, probReal_univ, one_smul, mul_one]
              congr 1; exact integral_congr_ae (.of_forall fun w ↦ by
                dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
      calc (∫ w, Δ (x + h * w) ∂gaussianReal 0 1) ^ 2
          = |∫ w, Δ (x + h * w) ∂gaussianReal 0 1| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (∫ w, Δ (x + h * w) ^ 2 ∂gaussianReal 0 1)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ∫ w, Δ (x + h * w) ^ 2 ∂gaussianReal 0 1 :=
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    have hprod_int : Integrable (fun xw : ℝ × ℝ ↦ Δ (xw.1 + h * xw.2) ^ 2 * p xw.1)
        (volume.prod (gaussianReal 0 1)) := by
      refine ((hint_p.mul_prod (integrable_const (M ^ 2) (μ := gaussianReal 0 1))).congr
        (.of_forall fun xw ↦ mul_comm (p xw.1) (M ^ 2))).mono'
        (((hΔ_meas.comp (measurable_fst.add (measurable_const.mul measurable_snd))).pow_const 2).mul
          (hp_meas.comp measurable_fst) |>.aestronglyMeasurable) (.of_forall fun xw ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos _).le), ← sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd _) 2) (hpos _).le
    have hres_int : Integrable (fun x ↦ resmoothEst h Δ x ^ 2 * p x) volume := by
      have hres_meas : Measurable (resmoothEst h Δ) := by
        have heq : resmoothEst h Δ = fun x ↦ ∫ w, Δ (x + h * w) ∂gaussianReal 0 1 :=
          funext fun x ↦ resmoothEst_def h Δ x
        rw [heq]
        exact ((hΔ_meas.comp (measurable_fst.add (measurable_const.mul measurable_snd))
          ).stronglyMeasurable).integral_prod_right'.measurable
      refine (hint_p.const_mul (M ^ 2)).mono'
        ((hres_meas.pow_const 2).mul hp_meas).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos _).le), ← sq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (abs_resmoothEst_le_of_abs_le hM hΔ_bdd x) 2) (hpos _).le
    have hfub : ∫ x, (∫ w, Δ (x + h * w) ^ 2 ∂gaussianReal 0 1) * p x =
        ∫ w, ψ (h * w) ∂gaussianReal 0 1 := by
      simp_rw [← integral_mul_const]
      rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
      exact integral_congr_ae (.of_forall fun w ↦ hψ_shift (h * w))
    have heq_rem : (fun w : ℝ ↦ (h ^ 2 / 2) * c₁ * B * (w ^ 2 + (1 / (18 * C)) * w ^ 4) *
        Real.exp (w ^ 2 / 4)) = fun w ↦ (h ^ 2 / 2) * c₁ * B *
          (w ^ 2 * Real.exp (w ^ 2 / 4) + (1 / (18 * C)) * (w ^ 4 * Real.exp (w ^ 2 / 4))) :=
      funext fun w ↦ by ring
    have hint_lin : Integrable (fun w : ℝ ↦ ψ 0 + (h * w) * deriv ψ 0) (gaussianReal 0 1) :=
      (integrable_const _).add ((hgauss_w1.const_mul h).mul_const _)
    have hint_rem : Integrable (fun w : ℝ ↦ (h ^ 2 / 2) * c₁ * B *
        (w ^ 2 + (1 / (18 * C)) * w ^ 4) * Real.exp (w ^ 2 / 4)) (gaussianReal 0 1) := by
      rw [heq_rem]; exact (hq1.1.add (hq2.1.const_mul _)).const_mul _
    have hstep1 : ∫ x, resmoothEst h Δ x ^ 2 * p x ≤ ∫ w, ψ (h * w) ∂gaussianReal 0 1 := by
      rw [← hfub]
      refine integral_mono hres_int
        (hprod_int.integral_prod_left.congr (.of_forall fun x ↦ integral_mul_const (p x) _))
        fun x ↦ mul_le_mul_of_nonneg_right (hpt_jensen x) (hpos x).le
    calc ∫ x, resmoothEst h Δ x ^ 2 * p x
        ≤ ∫ w, ψ (h * w) ∂gaussianReal 0 1 := hstep1
      _ ≤ ∫ w, (ψ 0 + (h * w) * deriv ψ 0 +
            (h ^ 2 / 2) * c₁ * B * (w ^ 2 + (1 / (18 * C)) * w ^ 4) * Real.exp (w ^ 2 / 4))
            ∂gaussianReal 0 1 := integral_mono hψ_hw_int (hint_lin.add hint_rem) hψ_taylor
      _ = ψ 0 + h ^ 2 * (c₁ * Real.sqrt 2 * (1 + 6 / (18 * C))) * B := by
          rw [integral_add hint_lin hint_rem,
            integral_add (integrable_const _) ((hgauss_w1.const_mul h).mul_const _),
            integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul]
          have hw1_0 : ∫ w : ℝ, w ∂gaussianReal 0 1 = 0 := by simp
          rw [hw1_0, mul_zero, zero_mul, add_zero, heq_rem, integral_const_mul,
            integral_add hq1.1 (hq2.1.const_mul _), integral_const_mul, hq1.2, hq2.2]
          norm_num [Nat.doubleFactorial]
          ring
  -- Bound 2: ∫ (deriv (resmoothEst h Δ) x)^2 * p x
  have hbound2 : ∫ x, deriv (resmoothEst h Δ) x ^ 2 * p x ≤
      h⁻¹ ^ 2 * ψ 0 + (c₁ * Real.sqrt 2 * (6 + 60 / (18 * C))) * B := by
    have hderiv_id (x : ℝ) : deriv (resmoothEst h Δ) x = resmoothDeriv h Δ x :=
      deriv_resmoothEst_gaussian hh (fun y ↦
        Integrable.of_bound
          (hΔ_meas.comp (measurable_const.add
            (measurable_const.mul measurable_id))).aestronglyMeasurable
          M (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hΔ_bdd _)) x
    simp_rw [hderiv_id]
    have hpt_jensen (x : ℝ) :
        resmoothDeriv h Δ x ^ 2 ≤ h⁻¹ ^ 2 * ∫ w, w ^ 2 * Δ (x + h * w) ^ 2 ∂gaussianReal 0 1 := by
      rw [resmoothDeriv_def, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hwg_lp : MemLp (fun w : ℝ ↦ w * Δ (x + h * w))
          (ENNReal.ofReal 2) (gaussianReal 0 1) := by
        rw [ENNReal.ofReal_ofNat]
        refine (memLp_two_iff_integrable_sq
          (measurable_id.mul (hΔ_meas.comp (measurable_const.add
            (measurable_const.mul measurable_id)))).aestronglyMeasurable).mpr ?_
        refine (hgauss_w2.const_mul (M ^ 2)).mono'
          ((measurable_id.mul (hΔ_meas.comp (measurable_const.add
            (measurable_const.mul measurable_id)))).pow_const 2).aestronglyMeasurable
          (.of_forall fun w ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change (w * Δ (x + h * w)) ^ 2 ≤ M ^ 2 * w ^ 2
        rw [mul_pow, ← sq_abs (Δ _), mul_comm (M ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd _) 2) (sq_nonneg w)
      have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hwg_lp
        (memLp_const (1 : ℝ))
      have habs : |∫ w, w * Δ (x + h * w) ∂gaussianReal 0 1| ≤
          Real.sqrt (∫ w, w ^ 2 * Δ (x + h * w) ^ 2 ∂gaussianReal 0 1) := by
        calc |∫ w, w * Δ (x + h * w) ∂gaussianReal 0 1|
            ≤ ∫ w, ‖w * Δ (x + h * w)‖ * ‖(1 : ℝ)‖ ∂gaussianReal 0 1 :=
              abs_integral_le_integral_abs.trans_eq
                (integral_congr_ae (.of_forall fun w ↦ by simp [Real.norm_eq_abs]))
          _ ≤ (∫ w, ‖w * Δ (x + h * w)‖ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) *
                (∫ _w, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) := hcs
          _ = Real.sqrt (∫ w, w ^ 2 * Δ (x + h * w) ^ 2 ∂gaussianReal 0 1) := by
              rw [← Real.sqrt_eq_rpow]
              simp only [norm_one, Real.one_rpow, integral_const, probReal_univ, one_smul, mul_one]
              congr 1; exact integral_congr_ae (.of_forall fun w ↦ by
                dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, mul_pow])
      calc (∫ w, w * Δ (x + h * w) ∂gaussianReal 0 1) ^ 2
          = |∫ w, w * Δ (x + h * w) ∂gaussianReal 0 1| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (∫ w, w ^ 2 * Δ (x + h * w) ^ 2 ∂gaussianReal 0 1)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ∫ w, w ^ 2 * Δ (x + h * w) ^ 2 ∂gaussianReal 0 1 :=
            Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hprod_int : Integrable (fun xw : ℝ × ℝ ↦ xw.2 ^ 2 * Δ (xw.1 + h * xw.2) ^ 2 * p xw.1)
        (volume.prod (gaussianReal 0 1)) := by
      have hdom : Integrable (fun xw : ℝ × ℝ ↦ xw.2 ^ 2 * M ^ 2 * p xw.1)
          (volume.prod (gaussianReal 0 1)) :=
        (hint_p.mul_prod (hgauss_w2.const_mul (M ^ 2))).congr (.of_forall fun xw ↦ by
          dsimp only; ring)
      refine hdom.mono'
        (((measurable_snd.pow_const 2).mul
          ((hΔ_meas.comp (measurable_fst.add
            (measurable_const.mul measurable_snd))).pow_const 2)).mul
          (hp_meas.comp measurable_fst) |>.aestronglyMeasurable) (.of_forall fun xw ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hpos _).le)]
      have hΔ2 : Δ (xw.1 + h * xw.2) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd _) 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ2 (sq_nonneg _)) (hpos _).le
    have hres'_bdd (x : ℝ) : |resmoothDeriv h Δ x| ≤ h⁻¹ * M := by
      rw [resmoothDeriv_def, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
      have hwabs : Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 1) :=
        TauCeti.Probability.integrable_abs_gaussianReal 0 1
      have hwΔ_int : Integrable (fun w : ℝ ↦ |w * Δ (x + h * w)|) (gaussianReal 0 1) := by
        refine (hwabs.const_mul M).mono'
          ((continuous_abs.measurable.comp (measurable_id.mul (hΔ_meas.comp (measurable_const.add
            (measurable_const.mul measurable_id))))).aestronglyMeasurable)
          (.of_forall fun w ↦ ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hΔ_bdd _) (abs_nonneg w)
      have hwabs_le : ∫ w : ℝ, |w| ∂gaussianReal 0 1 ≤ 1 := by
        have hlp2 : MemLp (id : ℝ → ℝ) (ENNReal.ofReal 2) (gaussianReal 0 1) := by
          rw [ENNReal.ofReal_ofNat]; exact memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
        have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hlp2
          (memLp_const (1 : ℝ))
        have hstep : ∫ w : ℝ, |w| ∂gaussianReal 0 1 ≤
            (∫ w : ℝ, w ^ 2 ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) := by
          calc ∫ w : ℝ, |w| ∂gaussianReal 0 1
              = ∫ w : ℝ, ‖w‖ * ‖(1 : ℝ)‖ ∂gaussianReal 0 1 := by simp [Real.norm_eq_abs]
            _ ≤ (∫ w : ℝ, ‖w‖ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) *
                  (∫ _w : ℝ, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) := hcs
            _ = (∫ w : ℝ, w ^ 2 ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) := by
                simp only [norm_one, Real.one_rpow, integral_const, probReal_univ,
                  one_smul, mul_one]
                congr 1; exact integral_congr_ae (.of_forall fun w ↦ by
                  dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
        have hw2 : ∫ w : ℝ, w ^ 2 ∂gaussianReal 0 1 = 1 := by
          simpa using TauCeti.Probability.integral_sq_gaussianReal (m := 0) (v := 1)
        simpa [hw2] using hstep
      calc |∫ w, w * Δ (x + h * w) ∂gaussianReal 0 1|
          ≤ ∫ w, |w * Δ (x + h * w)| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
        _ ≤ ∫ w, M * |w| ∂gaussianReal 0 1 := integral_mono hwΔ_int (hwabs.const_mul M) fun w ↦ by
            rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hΔ_bdd _) (abs_nonneg w)
        _ = M * ∫ w, |w| ∂gaussianReal 0 1 := integral_const_mul _ _
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hwabs_le hM
        _ = M := mul_one M
    have hres'_int : Integrable (fun x ↦ resmoothDeriv h Δ x ^ 2 * p x) volume := by
      have hmeas : Measurable (resmoothDeriv h Δ) := by
        have heq : resmoothDeriv h Δ =
            fun x ↦ h⁻¹ * ∫ w, w * Δ (x + h * w) ∂gaussianReal 0 1 :=
          funext fun x ↦ resmoothDeriv_def h Δ x
        rw [heq]
        exact measurable_const.mul
          ((measurable_snd.mul (hΔ_meas.comp (measurable_fst.add
            (measurable_const.mul measurable_snd))
            )).stronglyMeasurable.integral_prod_right'.measurable)
      refine (hint_p.const_mul ((h⁻¹ * M) ^ 2)).mono'
        ((hmeas.pow_const 2).mul hp_meas).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos _).le), ← sq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hres'_bdd x) 2) (hpos _).le
    have hfub : ∫ x, (h⁻¹ ^ 2 * ∫ w, w ^ 2 * Δ (x + h * w) ^ 2 ∂gaussianReal 0 1) * p x =
        h⁻¹ ^ 2 * ∫ w, w ^ 2 * ψ (h * w) ∂gaussianReal 0 1 := by
      have heq1 : (fun x ↦ (h⁻¹ ^ 2 * ∫ w, w ^ 2 * Δ (x + h * w) ^ 2 ∂gaussianReal 0 1) * p x) =
          fun x ↦ h⁻¹ ^ 2 * ∫ w, w ^ 2 * Δ (x + h * w) ^ 2 * p x ∂gaussianReal 0 1 :=
        funext fun x ↦ by rw [mul_assoc, ← integral_mul_const]
      rw [heq1, integral_const_mul, ← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
      congr 1
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp_rw [mul_assoc, integral_const_mul, hψ_shift (h * w)]
    have hw2ψ_int : Integrable (fun w : ℝ ↦ w ^ 2 * ψ (h * w)) (gaussianReal 0 1) := by
      refine (hgauss_w2.const_mul (M ^ 2)).mono'
        ((measurable_id.pow_const 2).mul
          (hψ_cont.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
        (.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm (M ^ 2)]
      exact mul_le_mul_of_nonneg_left (hψ_bdd _) (sq_nonneg w)
    have heq_rem : (fun w : ℝ ↦ w ^ 2 * ((h ^ 2 / 2) * c₁ * B *
        (w ^ 2 + (1 / (18 * C)) * w ^ 4) * Real.exp (w ^ 2 / 4))) =
        fun w ↦ (h ^ 2 / 2) * c₁ * B *
          (w ^ 4 * Real.exp (w ^ 2 / 4) + (1 / (18 * C)) * (w ^ 6 * Real.exp (w ^ 2 / 4))) :=
      funext fun w ↦ by ring
    have hint_lin : Integrable (fun w : ℝ ↦ w ^ 2 * (ψ 0 + (h * w) * deriv ψ 0))
        (gaussianReal 0 1) := by
      have heq : (fun w : ℝ ↦ w ^ 2 * (ψ 0 + (h * w) * deriv ψ 0)) =
          fun w ↦ ψ 0 * w ^ 2 + (h * deriv ψ 0) * w ^ 3 := funext fun w ↦ by ring
      rw [heq]
      exact (hgauss_w2.const_mul _).add (hgauss_w3.const_mul _)
    have hint_rem : Integrable (fun w : ℝ ↦ w ^ 2 * ((h ^ 2 / 2) * c₁ * B *
        (w ^ 2 + (1 / (18 * C)) * w ^ 4) * Real.exp (w ^ 2 / 4))) (gaussianReal 0 1) := by
      rw [heq_rem]; exact (hq2.1.add (hq3.1.const_mul _)).const_mul _
    have hstep1 : ∫ x, resmoothDeriv h Δ x ^ 2 * p x ≤
        h⁻¹ ^ 2 * ∫ w, w ^ 2 * ψ (h * w) ∂gaussianReal 0 1 := by
      rw [← hfub]
      refine integral_mono hres'_int ?_ fun x ↦
        mul_le_mul_of_nonneg_right (hpt_jensen x) (hpos x).le
      have h0 := (hprod_int.integral_prod_left.congr
        (.of_forall fun x ↦ integral_mul_const (p x) _)).const_mul (h⁻¹ ^ 2)
      exact h0.congr (.of_forall fun x ↦ by ring)
    have hstep2 : ∫ w, w ^ 2 * ψ (h * w) ∂gaussianReal 0 1 ≤
        ψ 0 + h ^ 2 * (c₁ * Real.sqrt 2 * (6 + 60 / (18 * C))) * B := by
      have hmono : ∫ w, w ^ 2 * ψ (h * w) ∂gaussianReal 0 1 ≤
          ∫ w, (w ^ 2 * (ψ 0 + (h * w) * deriv ψ 0) +
            w ^ 2 * ((h ^ 2 / 2) * c₁ * B * (w ^ 2 + (1 / (18 * C)) * w ^ 4) *
              Real.exp (w ^ 2 / 4))) ∂gaussianReal 0 1 :=
        integral_mono hw2ψ_int (hint_lin.add hint_rem) fun w ↦ by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hψ_taylor w) (sq_nonneg w)
      refine hmono.trans_eq ?_
      rw [integral_add hint_lin hint_rem]
      have hlin_val : ∫ w, w ^ 2 * (ψ 0 + (h * w) * deriv ψ 0) ∂gaussianReal 0 1 = ψ 0 := by
        have heq : (fun w : ℝ ↦ w ^ 2 * (ψ 0 + (h * w) * deriv ψ 0)) =
            fun w ↦ ψ 0 * w ^ 2 + (h * deriv ψ 0) * w ^ 3 := funext fun w ↦ by ring
        rw [heq, integral_add (hgauss_w2.const_mul _) (hgauss_w3.const_mul _),
          integral_const_mul, integral_const_mul]
        have hw2 : ∫ w : ℝ, w ^ 2 ∂gaussianReal 0 1 = 1 := by
          simpa using TauCeti.Probability.integral_sq_gaussianReal (m := 0) (v := 1)
        have hw3 : ∫ w : ℝ, w ^ 3 ∂gaussianReal 0 1 = 0 := integral_pow_odd_gaussianReal 1
        rw [hw2, hw3, mul_one, mul_zero, add_zero]
      rw [hlin_val, heq_rem, integral_const_mul, integral_add hq2.1 (hq3.1.const_mul _),
        integral_const_mul, hq2.2, hq3.2]
      norm_num [Nat.doubleFactorial]
      ring
    calc ∫ x, resmoothDeriv h Δ x ^ 2 * p x
        ≤ h⁻¹ ^ 2 * ∫ w, w ^ 2 * ψ (h * w) ∂gaussianReal 0 1 := hstep1
      _ ≤ h⁻¹ ^ 2 * (ψ 0 + h ^ 2 * (c₁ * Real.sqrt 2 * (6 + 60 / (18 * C))) * B) :=
          mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
      _ = h⁻¹ ^ 2 * ψ 0 + (c₁ * Real.sqrt 2 * (6 + 60 / (18 * C))) * B := by
          field_simp [hh.ne']
  exact ⟨by rw [← hψ_0]; exact hbound1, by rw [← hψ_0]; exact hbound2⟩

/-- **Sharp Score-Weighted Resmoothing Bound (IBP + Young's Inequality)**:
for a twice-differentiable positive unit-integral density `p` with `C`-Lipschitz score, any
bounded measurable `Δ` (`|Δ| ≤ M`), and any `0 < h`,
`∫ ρ^2 (Δ * K_h)^2 p ≤ 2 C ∫ (Δ * K_h)^2 p + 4 ∫ ((Δ * K_h)')^2 p`.
This repairs the `sup |Δ|` step on line 1463 of Appendix B to obtain the sharp `O_𝒫(n^{2γ - α})`
rate stated in Theorem 3. -/
theorem resmooth_univariate_score_sq_le {p Δ : ℝ → ℝ} {C M h : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hΔ_meas : Measurable Δ) (hM : 0 ≤ M) (hΔ_bdd : ∀ x, |Δ x| ≤ M) (hh : 0 < h) :
    ∫ x, univariateScore p x ^ 2 * resmoothEst h Δ x ^ 2 * p x ≤
      2 * C * (∫ x, resmoothEst h Δ x ^ 2 * p x) +
        4 * (∫ x, deriv (resmoothEst h Δ) x ^ 2 * p x) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hint_p : Integrable p volume := integrable_of_integral_eq_one_rs hint
  have hp_meas : Measurable p := hp.continuous.measurable
  set ρ := univariateScore p
  set u := resmoothEst h Δ
  have hρ_diff : Differentiable ℝ ρ := differentiable_univariateScore hp hp' hpos
  have hu_hasDeriv (x : ℝ) : HasDerivAt u (resmoothDeriv h Δ x) x :=
    hasDerivAt_resmoothEst_gaussian hh (fun y ↦
      Integrable.of_bound
        (hΔ_meas.comp (measurable_const.add
          (measurable_const.mul measurable_id))).aestronglyMeasurable
        M (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hΔ_bdd _)) x
  have hu_diff : Differentiable ℝ u := fun x ↦ (hu_hasDeriv x).differentiableAt
  have hu_bdd (x : ℝ) : |u x| ≤ M := abs_resmoothEst_le_of_abs_le hM hΔ_bdd x
  have hu'_bdd (x : ℝ) : |deriv u x| ≤ h⁻¹ * M := by
    rw [(hu_hasDeriv x).deriv, resmoothDeriv_def, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
    have hwabs : Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 1) :=
      TauCeti.Probability.integrable_abs_gaussianReal 0 1
    have hwΔ_int : Integrable (fun w : ℝ ↦ |w * Δ (x + h * w)|) (gaussianReal 0 1) := by
      refine (hwabs.const_mul M).mono'
        ((continuous_abs.measurable.comp (measurable_id.mul (hΔ_meas.comp (measurable_const.add
          (measurable_const.mul measurable_id))))).aestronglyMeasurable)
        (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hΔ_bdd _) (abs_nonneg w)
    have hwabs_le : ∫ w : ℝ, |w| ∂gaussianReal 0 1 ≤ 1 := by
      have hlp2 : MemLp (id : ℝ → ℝ) (ENNReal.ofReal 2) (gaussianReal 0 1) := by
        rw [ENNReal.ofReal_ofNat]; exact memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
      have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hlp2
        (memLp_const (1 : ℝ))
      have hstep : ∫ w : ℝ, |w| ∂gaussianReal 0 1 ≤
          (∫ w : ℝ, w ^ 2 ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) := by
        calc ∫ w : ℝ, |w| ∂gaussianReal 0 1
            = ∫ w : ℝ, ‖w‖ * ‖(1 : ℝ)‖ ∂gaussianReal 0 1 := by simp [Real.norm_eq_abs]
          _ ≤ (∫ w : ℝ, ‖w‖ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) *
                (∫ _w : ℝ, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) := hcs
          _ = (∫ w : ℝ, w ^ 2 ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) := by
              simp only [norm_one, Real.one_rpow, integral_const, probReal_univ, one_smul, mul_one]
              congr 1; exact integral_congr_ae (.of_forall fun w ↦ by
                dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
      have hw2 : ∫ w : ℝ, w ^ 2 ∂gaussianReal 0 1 = 1 := by
        simpa using TauCeti.Probability.integral_sq_gaussianReal (m := 0) (v := 1)
      simpa [hw2] using hstep
    calc |∫ w, w * Δ (x + h * w) ∂gaussianReal 0 1|
        ≤ ∫ w, |w * Δ (x + h * w)| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ w, M * |w| ∂gaussianReal 0 1 := integral_mono hwΔ_int (hwabs.const_mul M) fun w ↦ by
          rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hΔ_bdd _) (abs_nonneg w)
      _ = M * ∫ w, |w| ∂gaussianReal 0 1 := integral_const_mul _ _
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hwabs_le hM
      _ = M := mul_one M
  -- Integrability of all pieces against p
  have hρ1_int : Integrable (fun x ↦ |ρ x| * p x) volume :=
    (integrable_univariateScore_mul hp hp' hpos hint hC).abs.congr (.of_forall fun x ↦ by
      dsimp only; rw [abs_mul, abs_of_pos (hpos x)])
  have hρ2_int : Integrable (fun x ↦ ρ x ^ 2 * p x) volume := by
    have h := integrable_univariateScore_pow_two_mul_mul hp hp' hpos hint hC 1
    exact h.congr (.of_forall fun x ↦ by dsimp [ρ])
  have hu2_int : Integrable (fun x ↦ u x ^ 2 * p x) volume :=
    (hint_p.const_mul (M ^ 2)).mono'
      ((hu_diff.continuous.pow 2).mul hp.continuous).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le), ← sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hu_bdd x) 2) (hpos x).le)
  have hu'2_int : Integrable (fun x ↦ deriv u x ^ 2 * p x) volume :=
    (hint_p.const_mul ((h⁻¹ * M) ^ 2)).mono'
      (((measurable_deriv u).pow_const 2).mul hp_meas).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le), ← sq_abs]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hu'_bdd x) 2) (hpos x).le)
  have hρ2u2_int : Integrable (fun x ↦ ρ x ^ 2 * u x ^ 2 * p x) volume :=
    (hρ2_int.const_mul (M ^ 2)).mono'
      ((((hρ_diff.continuous.pow 2).mul (hu_diff.continuous.pow 2)).mul hp.continuous
        ).aestronglyMeasurable) (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hpos x).le)]
          have h1 : u x ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd x) 2
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ρ x))
          have h3 := mul_le_mul_of_nonneg_right h2 (hpos x).le
          linarith)
  -- Apply 1D IBP to g(x) = ρ(x) * u(x)^2
  set g : ℝ → ℝ := fun x ↦ ρ x * u x ^ 2
  have hg_diff : Differentiable ℝ g := hρ_diff.mul (hu_diff.pow 2)
  have hg_deriv (x : ℝ) : deriv g x = deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x := by
    have hd := (hρ_diff x).hasDerivAt.mul ((hu_diff x).hasDerivAt.pow 2)
    have hd' : HasDerivAt g (deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x) x :=
      hd.congr_deriv (by
        simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    exact hd'.deriv
  have hgp_int : Integrable (fun x ↦ g x * p x) volume :=
    (hρ1_int.const_mul (M ^ 2)).mono' (hg_diff.continuous.mul hp.continuous).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x), show |g x| = |ρ x| * |u x| ^ 2 by
          simp [g, abs_mul, abs_pow]]
        have hu2 : |u x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hu_bdd x) 2
        have h1 : |ρ x| * |u x| ^ 2 * p x ≤ |ρ x| * M ^ 2 * p x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 (abs_nonneg _)) (hpos x).le
        linarith)
  have htail : ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n ↦ g (b n) * p (b n) - g (a n) * p (a n)) atTop (𝓝 0) := by
    obtain ⟨a, b, ha, hb, hfa, hfb⟩ :=
      exists_tendsto_atBot_atTop_nhds_zero_of_continuous_of_integrable
        (hg_diff.continuous.mul hp.continuous) hgp_int
    exact ⟨a, b, ha, hb, by
      simpa only [Function.comp_def, Pi.mul_apply, sub_zero] using hfb.sub hfa⟩
  have hcross_int : Integrable (fun x ↦ (deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x) * p x)
      volume := by
    refine ((hu2_int.const_mul C).add
        ((hρ2u2_int.const_mul (1 / 2)).add (hu'2_int.const_mul 2))).mono'
      (((((measurable_deriv ρ).mul (hu_diff.continuous.measurable.pow_const 2)).add
        (((measurable_const.mul hρ_diff.continuous.measurable).mul
            hu_diff.continuous.measurable).mul
          (measurable_deriv u))).mul hp_meas).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x)]
    have h1 : |deriv ρ x * u x ^ 2| ≤ C * u x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (u x))]
      exact mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)
    have h2 : |2 * ρ x * u x * deriv u x| ≤ (1 / 2) * (ρ x ^ 2 * u x ^ 2) + 2 * deriv u x ^ 2 := by
      rw [abs_le]; constructor <;>
        nlinarith [sq_nonneg (ρ x * u x + 2 * deriv u x), sq_nonneg (ρ x * u x - 2 * deriv u x)]
    have hsum : |deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x| ≤
        C * u x ^ 2 + ((1 / 2) * (ρ x ^ 2 * u x ^ 2) + 2 * deriv u x ^ 2) :=
      (abs_add_le _ _).trans (add_le_add h1 h2)
    have hmul := mul_le_mul_of_nonneg_right hsum (hpos x).le
    dsimp only [Pi.add_apply]
    linarith
  have hibp_int : Integrable (fun x ↦ (deriv g x + ρ x * g x) * p x) volume := by
    have heq : (fun x ↦ (deriv g x + ρ x * g x) * p x) =
        fun x ↦ (deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x) * p x +
          ρ x ^ 2 * u x ^ 2 * p x := funext fun x ↦ by
      rw [hg_deriv x]; dsimp [g]; ring
    rw [heq]; exact hcross_int.add hρ2u2_int
  have hibp_zero : ∫ x, (deriv g x + ρ x * g x) * p x = 0 := by
    rcases htail with ⟨a, b, ha, hb, hlim⟩
    have hderiv_gp (x : ℝ) : HasDerivAt (fun y ↦ g y * p y) ((deriv g x + ρ x * g x) * p x) x := by
      have hmul := (hg_diff x).hasDerivAt.mul (hp x).hasDerivAt
      refine hmul.congr_deriv ?_
      have hρ_mul : ρ x * p x = deriv p x := by
        dsimp [ρ]; rw [univariateScore_apply, div_mul_cancel₀ _ (hpos x).ne']
      calc deriv g x * p x + g x * deriv p x
          = deriv g x * p x + g x * (ρ x * p x) := by rw [hρ_mul]
        _ = (deriv g x + ρ x * g x) * p x := by ring
    have htend1 := MeasureTheory.intervalIntegral_tendsto_integral hibp_int ha hb
    have hftc (n : ℕ) : ∫ x in a n..b n, (deriv g x + ρ x * g x) * p x =
        g (b n) * p (b n) - g (a n) * p (a n) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_gp x)
        hibp_int.intervalIntegrable
    simp_rw [hftc] at htend1
    exact tendsto_nhds_unique htend1 hlim
  have hsplit : ∫ x, ρ x ^ 2 * u x ^ 2 * p x =
      ∫ x, (-(deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x)) * p x := by
    have heq : (fun x ↦ (deriv g x + ρ x * g x) * p x) =
        fun x ↦ (deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x) * p x +
          ρ x ^ 2 * u x ^ 2 * p x := funext fun x ↦ by
      rw [hg_deriv x]; dsimp [g]; ring
    rw [heq, integral_add hcross_int hρ2u2_int] at hibp_zero
    have hneg : ∫ x, (-(deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x)) * p x =
        -(∫ x, (deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x) * p x) := by
      simp_rw [neg_mul, integral_neg]
    linarith
  have hpt_young (x : ℝ) :
      (-(deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x)) * p x ≤
        (C * u x ^ 2 + (1 / 2) * (ρ x ^ 2 * u x ^ 2) + 2 * deriv u x ^ 2) * p x := by
    refine mul_le_mul_of_nonneg_right ?_ (hpos x).le
    have h1 : -deriv ρ x * u x ^ 2 ≤ C * u x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [neg_le_of_abs_le (hC x)]) (sq_nonneg _)
    nlinarith [sq_nonneg (ρ x * u x + 2 * deriv u x)]
  have hle : ∫ x, ρ x ^ 2 * u x ^ 2 * p x ≤
      C * (∫ x, u x ^ 2 * p x) + (1 / 2) * (∫ x, ρ x ^ 2 * u x ^ 2 * p x) +
        2 * (∫ x, deriv u x ^ 2 * p x) := by
    conv_lhs => rw [hsplit]
    have h12_int : Integrable (fun x ↦ C * (u x ^ 2 * p x) +
        (1 / 2) * (ρ x ^ 2 * u x ^ 2 * p x)) volume :=
      (hu2_int.const_mul C).add (hρ2u2_int.const_mul (1 / 2))
    have hrhs_int : Integrable (fun x ↦
        (C * u x ^ 2 + (1 / 2) * (ρ x ^ 2 * u x ^ 2) + 2 * deriv u x ^ 2) * p x) volume := by
      have heq : (fun x ↦ (C * u x ^ 2 + (1 / 2) * (ρ x ^ 2 * u x ^ 2) + 2 * deriv u x ^ 2) * p x) =
          fun x ↦ (C * (u x ^ 2 * p x) + (1 / 2) * (ρ x ^ 2 * u x ^ 2 * p x)) +
            2 * (deriv u x ^ 2 * p x) := funext fun x ↦ by ring
      rw [heq]; exact h12_int.add (hu'2_int.const_mul 2)
    have hneg_int : Integrable (fun x ↦
        (-(deriv ρ x * u x ^ 2 + 2 * ρ x * u x * deriv u x)) * p x) volume := by
      simp_rw [neg_mul]; exact hcross_int.neg
    refine (integral_mono hneg_int hrhs_int hpt_young).trans_eq ?_
    have heq : (fun x ↦ (C * u x ^ 2 + (1 / 2) * (ρ x ^ 2 * u x ^ 2) + 2 * deriv u x ^ 2) * p x) =
        fun x ↦ (C * (u x ^ 2 * p x) + (1 / 2) * (ρ x ^ 2 * u x ^ 2 * p x)) +
          2 * (deriv u x ^ 2 * p x) := funext fun x ↦ by ring
    rw [heq, integral_add h12_int (hu'2_int.const_mul 2),
      integral_add (hu2_int.const_mul C) (hρ2u2_int.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  linarith

end UnivariateResmoothing

end Papers.arxiv_2308_09207
