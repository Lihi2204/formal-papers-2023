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

public import Papers.arxiv_2308_09207.LocationScaleScoreCore

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Estimated-Residual Score Approximation and Shift Lemmas (Appendix C.2–C.5)

Complete formalization of the four conditional estimated-residual score approximation lemmas in
Appendix C of Harvey Klyne and Rajen D. Shah, *Average partial effect estimation using double
machine learning* (`main_aos.tex`), together with a compiling
counterexample demonstrating the sharpness of the `C_σ < 1` repair in Lemma `lem:estimatedresidual`.

## Main declarations

- **Sub-Gaussian location–scale lemmas**:
  - `estResidualScore_approx_sq_le`: bounds
    `E[(ρ_e(ε) - ρ_{\hat ε}(ε))² | D^{(n)}]` by `C(C_ρ, C_m, C_σ, C_ε) * (A_m + A_σ)` under
    `√C_ρ * C_σ * C_ε ≤ 1/18` (with `C_σ ≤ 1/18 < 1` deduced automatically via the Cramér–Rao
    lower bound `one_le_sqrt_mul_of_hasSubgaussianMGF_of_univariateScore`).
  - `estResidualScore_shift_sq_le` (`\label{lem:estimatedresidual}`, repaired with `C_σ < 1`):
    bounds `E[(ρ_{\hat ε}(ε) - ρ_{\hat ε}(\hat ε))² | D^{(n)}]` on the true residual
    `\hat ε = (ε - u_m(Z)) / (1 + u_σ(Z))` by `C(C_ρ, C_m, C_σ, C_ε) * (A_m + A_σ)`.
  - `exists_not_est_residual_shift_approx_of_cSigma_eq_one`: compiling Gaussian counterexample
    showing that the unguarded `C_σ = 1` statement of `\label{lem:estimatedresidual}` fails for
    every constant `C`, even when `1 + u_σ(z) > 0` everywhere.
- **Location-only lemmas (no finite moments required on `ε`)**:
  - `estResidualScore_approx_sq_le_locationOnly`.
  - `estResidualScore_shift_sq_le_locationOnly` (`\label{lem:estimatedresidual_locationonly}`,
    sharp `C * A_m` statement with exact constant `147 * C_ρ ^ 2 + 768 * C_ρ ^ 4 * C_m ^ 4`).

## Source correspondence

- `main_aos.tex`:
  - Appendix C (`\label{lem:estimatedresidualscore}`, lines 1945–2065):
    `estResidualScore_approx_sq_le`.
  - Appendix C (`\label{lem:estimatedresidual}`, lines 2068–2141):
    `estResidualScore_shift_sq_le`, `exists_not_est_residual_shift_approx_of_cSigma_eq_one`.
  - Appendix C (`\label{lem:estimatedresidualscore_locationonly}`, lines 2148–2195):
    `estResidualScore_approx_sq_le_locationOnly`.
  - Appendix C (`\label{lem:estimatedresidual_locationonly}`, lines 2198–2250):
    `estResidualScore_shift_sq_le_locationOnly`.

## Formalization Notes

1. `main_aos.tex` `\label{lem:estimatedresidual}` (lines 2068–2141): the proof evaluates
   `\hat ε` as `ε + U_σ ε + U_m` on line 2110 rather than the true definition
   `(ε - U_m) / (1 + U_σ)` from line 1712, and omits the requirement `C_σ < 1` in the lemma
   statement. `exists_not_est_residual_shift_approx_of_cSigma_eq_one` exhibits a Gaussian
   counterexample at `C_σ = 1` (with `1 + u_σ > 0` everywhere) violating the stated uniform bound
   for every constant `C`, while `estResidualScore_shift_sq_le` proves the repaired inequality
   under `C_σ < 1` on the true residual `(ε - u_m(Z)) / (1 + u_σ(Z))`.
2. `main_aos.tex` `\label{lem:estimatedresidual_locationonly}` (line 2206): the display writes
   `C (A_m^{(n)} + A_σ^{(n)})` although `A_σ^{(n)}` is absent in the location-only model and the
   proof (line 2248) establishes the sharp bound `A_m^{(n)} (147 C_ρ² + 768 C_ρ⁴ C_m⁴)`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

section Helpers

private lemma integrable_of_integral_eq_one_ls {p : ℝ → ℝ} (hint : ∫ x, p x = 1) :
    Integrable p volume := by
  by_contra h
  rw [integral_undef h] at hint
  exact zero_ne_one hint

private lemma isProbabilityMeasure_withDensity_ls {p : ℝ → ℝ} (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  have hint_p := integrable_of_integral_eq_one_ls hint
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall fun x ↦ (hpos x).le), hint,
    ENNReal.ofReal_one]

private lemma integrable_withDensity_ls_iff {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) {g : ℝ → ℝ} :
    Integrable g (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) ↔
      Integrable (fun x ↦ g x * p x) volume := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]

private lemma integral_withDensity_ls_eq {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) = ∫ x, g x * p x := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]

private lemma nonempty_of_isProb {𝒵 : Type*} [MeasurableSpace 𝒵] (μZ : Measure 𝒵)
    [IsProbabilityMeasure μZ] : Nonempty 𝒵 := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact absurd (measure_univ (μ := μZ)) (by simp [Measure.eq_zero_of_isEmpty μZ])

private lemma abs_sub_le_of_abs_deriv_le_on_uIcc {f : ℝ → ℝ} {a b M : ℝ}
    (hf : Differentiable ℝ f) (hderiv : ∀ s ∈ Set.uIcc a b, |deriv f s| ≤ M) :
    |f a - f b| ≤ M * |a - b| := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt
        hf.continuous.continuousOn hf.differentiableOn
      have hc' : c ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hlt.le]; exact Set.Ioo_subset_Icc_self hc
      have hba : 0 < b - a := sub_pos.mpr hlt
      have heq : f b - f a = deriv f c * (b - a) := ((eq_div_iff hba.ne').mp hslope).symm
      calc |f a - f b| = |f b - f a| := abs_sub_comm _ _
        _ = |deriv f c| * |b - a| := by rw [heq, abs_mul]
        _ ≤ M * |b - a| := mul_le_mul_of_nonneg_right (hderiv c hc') (abs_nonneg _)
        _ = M * |a - b| := by rw [abs_sub_comm]
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hgt
        hf.continuous.continuousOn hf.differentiableOn
      have hc' : c ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_ge hgt.le]; exact Set.Ioo_subset_Icc_self hc
      have hab' : 0 < a - b := sub_pos.mpr hgt
      have heq : f a - f b = deriv f c * (a - b) := ((eq_div_iff hab'.ne').mp hslope).symm
      calc |f a - f b| = |deriv f c| * |a - b| := by rw [heq, abs_mul]
        _ ≤ M * |a - b| := mul_le_mul_of_nonneg_right (hderiv c hc') (abs_nonneg _)

private lemma memLp_of_nonneg_integrable_rpow {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ}
    (hp : 0 < p) (hf_meas : AEStronglyMeasurable f μ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable (fun x ↦ f x ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf_meas]
  simp only [ENNReal.toReal_ofReal hp.le]
  have heq : (fun x ↦ ‖f x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (f x ^ p) := by
    ext x
    rw [Real.eNorm_of_nonneg (hf_nn x), ← ENNReal.ofReal_rpow_of_nonneg (hf_nn x) hp.le]
  rw [heq, ← hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) p)]
  exact hf_int.hasFiniteIntegral

private lemma integrable_mul_of_holder_nonneg {μ : Measure ℝ} {f g : ℝ → ℝ} {p q : ℝ}
    (hpq : Real.HolderConjugate p q) (hf_meas : AEStronglyMeasurable f μ)
    (hg_meas : AEStronglyMeasurable g μ) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable (fun x ↦ f x ^ p) μ) (hg_int : Integrable (fun x ↦ g x ^ q) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine ((hf_int.div_const p).add (hg_int.div_const q)).mono' (hf_meas.mul hg_meas)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x) (hg_nn x))]
  exact Real.young_inequality_of_nonneg (hf_nn x) (hg_nn x) hpq

private lemma pow_four_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  have h2 (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
    have h1 : 8 * (x ^ 4 + y ^ 4) - (x + y) ^ 4 =
        (x - y) ^ 2 * (2 * (x ^ 2 + y ^ 2) + 5 * (x + y) ^ 2) := by ring
    nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y, sq_nonneg (x + y)]
  calc (a + b + c + d) ^ 4 = ((a + b) + (c + d)) ^ 4 := by ring
    _ ≤ 8 * ((a + b) ^ 4 + (c + d) ^ 4) := h2 (a + b) (c + d)
    _ ≤ 8 * (8 * (a ^ 4 + b ^ 4) + 8 * (c ^ 4 + d ^ 4)) := by
        linarith [h2 a b, h2 c d]
    _ = 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by ring

private lemma differentiable_estResidualScore_of_lipschitz {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ}
    {C_ρ C_σ : ℝ} (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hum : Measurable u_m) (huσ : Measurable u_σ)
    (hCσ : ∀ z, |u_σ z| ≤ C_σ) (hCσ_lt : C_σ < 1) :
    Differentiable ℝ (estResidualScore μZ p_e u_m u_σ) :=
  have hp_bdd : ∀ x, |p_e x| ≤ 2 * Real.sqrt (2 * C_ρ) := fun x ↦ by
    rw [abs_of_pos (hpos x)]
    exact le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ x
  differentiable_estResidualScore hp hp' hpos hp_bdd
    (abs_deriv_le_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ)
    (abs_deriv_deriv_le_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ)
    hum huσ hCσ hCσ_lt

end Helpers

/-! ### 1. Sub-Gaussian Residual Score Approximation -/

section SubgaussianResidualScore

private lemma estResidualScore_weight_lp_bound {p_e : ℝ → ℝ} {C_ρ C_σ C_ε : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hCσ0 : 0 ≤ C_σ) (hCε : 0 < C_ε)
    (hsub_e : HasSubgaussianMGF (id : ℝ → ℝ) ⟨C_ε ^ 2, sq_nonneg C_ε⟩
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))))
    (hsmall : Real.sqrt C_ρ * C_σ * C_ε ≤ 1 / 18) :
    let μ_e := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    let W : ℝ → ℝ := fun t ↦
      Real.exp (univariateScore p_e t ^ 2 / (9 * C_ρ) + 76 * C_ρ * C_σ ^ 2 * t ^ 2)
    Integrable (fun t ↦ W t ^ (17 / 16 : ℝ)) μ_e ∧
      MemLp W (ENNReal.ofReal (17 / 16)) μ_e ∧
      (∫ t, W t ^ (17 / 16 : ℝ) ∂μ_e) ^ (1 / (17 / 16 : ℝ)) ≤ 18 := by
  intro μ_e W
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_ls hpos hint
  set ρ_e := univariateScore p_e
  have hρ_cont : Continuous ρ_e := continuous_univariateScore hp hp' hpos
  have hW_meas : Measurable W := by
    dsimp [W]
    exact (((hρ_cont.measurable.pow_const 2).div_const _).add
      (measurable_const.mul (measurable_id.pow_const 2))).exp
  have hW_pos (t : ℝ) : 0 < W t := Real.exp_pos _
  have hsub_ρ : HasSubgaussianMGF ρ_e ⟨(Real.sqrt (2 * C_ρ)) ^ 2, sq_nonneg _⟩ μ_e := by
    have h0 := hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hCρ
    have heq : (⟨(Real.sqrt (2 * C_ρ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = ⟨2 * C_ρ, by positivity⟩ :=
      NNReal.eq (by change (Real.sqrt (2 * C_ρ)) ^ 2 = 2 * C_ρ; exact Real.sq_sqrt (by positivity))
    rw [heq]; exact h0
  have hρ_sqmgf := hasSubgaussianMGF_integrable_and_integral_exp_sq_div_le hsub_ρ
    (Real.sqrt_pos.mpr (by positivity))
    (show (17 / 18 : ℝ) ∈ Ico 0 1 by norm_num)
  set lam_e : ℝ := 323 * (C_ρ * C_σ ^ 2 * C_ε ^ 2)
  have hlam_e_le : lam_e ≤ 323 / 324 := by
    have hsq : C_ρ * C_σ ^ 2 * C_ε ^ 2 ≤ 1 / 324 := by
      have h1 : (Real.sqrt C_ρ * C_σ * C_ε) ^ 2 ≤ (1 / 18 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsmall 2
      have h2 : (Real.sqrt C_ρ * C_σ * C_ε) ^ 2 = C_ρ * C_σ ^ 2 * C_ε ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCρ_pos.le]
      linarith
    dsimp [lam_e]; linarith
  have hlam_e_mem : lam_e ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [lam_e]; positivity, by linarith⟩
  have he_sqmgf := hasSubgaussianMGF_integrable_and_integral_exp_sq_div_le hsub_e hCε hlam_e_mem
  set W₁ : ℝ → ℝ := fun t ↦ Real.exp ((17 / (144 * C_ρ)) * ρ_e t ^ 2)
  set W₂ : ℝ → ℝ := fun t ↦ Real.exp ((17 * 76 / 16) * C_ρ * C_σ ^ 2 * t ^ 2)
  have hW_rpow (t : ℝ) : W t ^ (17 / 16 : ℝ) = W₁ t * W₂ t := by
    dsimp only [W, W₁, W₂]
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1; field_simp [hCρ_pos.ne']; ring
  have hW1_sq (t : ℝ) : W₁ t ^ 2 =
      Real.exp ((17 / 18) * ρ_e t ^ 2 / (2 * (Real.sqrt (2 * C_ρ)) ^ 2)) := by
    dsimp only [W₁]
    rw [sq, ← Real.exp_add, Real.sq_sqrt (by positivity)]
    congr 1; field_simp [hCρ_pos.ne']; ring
  have hW2_sq (t : ℝ) : W₂ t ^ 2 = Real.exp (lam_e * (id t) ^ 2 / (2 * C_ε ^ 2)) := by
    dsimp only [W₂, lam_e, id_eq]
    rw [sq, ← Real.exp_add]
    congr 1; field_simp [hCε.ne']; ring
  have hW1_meas : AEStronglyMeasurable W₁ μ_e :=
    ((measurable_const.mul (hρ_cont.measurable.pow_const 2)).exp).aestronglyMeasurable
  have hW2_meas : AEStronglyMeasurable W₂ μ_e :=
    ((measurable_const.mul (measurable_id.pow_const 2)).exp).aestronglyMeasurable
  have hW1_sq_int : Integrable (fun t ↦ W₁ t ^ 2) μ_e := by
    simp_rw [hW1_sq]; exact hρ_sqmgf.1
  have hW2_sq_int : Integrable (fun t ↦ W₂ t ^ 2) μ_e := by
    simp_rw [hW2_sq]; exact he_sqmgf.1
  have hW1_lp : MemLp W₁ (ENNReal.ofReal 2) μ_e := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hW1_meas).mpr hW1_sq_int
  have hW2_lp : MemLp W₂ (ENNReal.ofReal 2) μ_e := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hW2_meas).mpr hW2_sq_int
  have hW_rpow_int : Integrable (fun t ↦ W t ^ (17 / 16 : ℝ)) μ_e := by
    simp_rw [hW_rpow]
    exact integrable_mul_of_holder_nonneg Real.HolderConjugate.two_two hW1_meas hW2_meas
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
      (by simpa [Real.rpow_two] using hW1_sq_int) (by simpa [Real.rpow_two] using hW2_sq_int)
  have hW_lp : MemLp W (ENNReal.ofReal (17 / 16)) μ_e :=
    memLp_of_nonneg_integrable_rpow (by norm_num) hW_meas.aestronglyMeasurable
      (fun t ↦ (hW_pos t).le) hW_rpow_int
  refine ⟨hW_rpow_int, hW_lp, ?_⟩
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hW1_lp hW2_lp
  have hW1_int_le : ∫ t, W₁ t ^ 2 ∂μ_e ≤ Real.sqrt 18 := by
    simp_rw [hW1_sq]
    refine hρ_sqmgf.2.trans_eq ?_
    rw [show (1 : ℝ) - 17 / 18 = 1 / 18 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one,
      one_div_one_div]
  have hW2_int_le : ∫ t, W₂ t ^ 2 ∂μ_e ≤ 18 := by
    simp_rw [hW2_sq]
    refine he_sqmgf.2.trans ?_
    have hge : 1 / 18 ≤ Real.sqrt (1 - lam_e) := by
      rw [show (1 / 18 : ℝ) = Real.sqrt (1 / 324) by
        rw [show (1 / 324 : ℝ) = (1 / 18) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr (by linarith)
  have hW12_le : ∫ t, W t ^ (17 / 16 : ℝ) ∂μ_e ≤ 18 := by
    have heq1 : ∫ t, W t ^ (17 / 16 : ℝ) ∂μ_e = ∫ t, ‖W₁ t‖ * ‖W₂ t‖ ∂μ_e :=
      integral_congr_ae (.of_forall fun t ↦ by
        dsimp only
        rw [hW_rpow, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le])
    have heq2 : (∫ t, ‖W₁ t‖ ^ (2 : ℝ) ∂μ_e) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ t, W₁ t ^ 2 ∂μ_e) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_two])
    have heq3 : (∫ t, ‖W₂ t‖ ^ (2 : ℝ) ∂μ_e) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ t, W₂ t ^ 2 ∂μ_e) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_two])
    rw [heq2, heq3] at hcs
    have hsqrt1 : Real.sqrt (∫ t, W₁ t ^ 2 ∂μ_e) ≤ Real.sqrt 18 := by
      calc Real.sqrt (∫ t, W₁ t ^ 2 ∂μ_e) ≤ Real.sqrt (Real.sqrt 18) :=
            Real.sqrt_le_sqrt hW1_int_le
        _ ≤ Real.sqrt 18 := Real.sqrt_le_sqrt
            (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 18), Real.sqrt_nonneg 18])
    have hsqrt2 : Real.sqrt (∫ t, W₂ t ^ 2 ∂μ_e) ≤ Real.sqrt 18 :=
      Real.sqrt_le_sqrt hW2_int_le
    calc ∫ t, W t ^ (17 / 16 : ℝ) ∂μ_e
        ≤ Real.sqrt (∫ t, W₁ t ^ 2 ∂μ_e) * Real.sqrt (∫ t, W₂ t ^ 2 ∂μ_e) := heq1 ▸ hcs
      _ ≤ Real.sqrt 18 * Real.sqrt 18 :=
          mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 18 := Real.mul_self_sqrt (by norm_num)
  calc (∫ t, W t ^ (17 / 16 : ℝ) ∂μ_e) ^ (1 / (17 / 16 : ℝ))
      ≤ (18 : ℝ) ^ (1 / (17 / 16 : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (hW_pos _).le _)
          hW12_le (by norm_num)
    _ ≤ (18 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 18 := Real.rpow_one 18

/-- **Estimated-Residual Score Approximation (`\label{lem:estimatedresidualscore}`, Appendix C.2)**:
for a `C²` positive unit-integral density `p_e` with `C_ρ`-Lipschitz score whose law is
`C_ε`-sub-Gaussian, and measurable perturbations `|u_m| ≤ C_m`, `|u_σ| ≤ C_σ` satisfying
`√C_ρ * C_σ * C_ε ≤ 1 / 18` (which automatically implies `C_σ ≤ 1 / 18 < 1` via Cramér–Rao),
the squared score approximation error against the Jacobian-corrected estimated-residual score
`estResidualScore μZ p_e u_m u_σ` is integrable and explicitly bounded by a constant depending only
on `(C_ρ, C_m, C_σ, C_ε)` times `A_m + A_σ`. -/
theorem estResidualScore_approx_sq_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ}
    {C_ρ C_m C_σ C_ε : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hCε : 0 < C_ε)
    (hsub_e : HasSubgaussianMGF (id : ℝ → ℝ) ⟨C_ε ^ 2, sq_nonneg C_ε⟩
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))))
    (hum : Measurable u_m) (huσ : Measurable u_σ)
    (hCm : ∀ z, |u_m z| ≤ C_m) (hCσ : ∀ z, |u_σ z| ≤ C_σ)
    (hsmall : Real.sqrt C_ρ * C_σ * C_ε ≤ 1 / 18) :
    let μ_e := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    let A_m := ∫ z, u_m z ^ 2 ∂μZ
    let A_σ := ∫ z, u_σ z ^ 2 ∂μZ
    Integrable (fun t ↦ (univariateScore p_e t - estResidualScore μZ p_e u_m u_σ t) ^ 2) μ_e ∧
      ∫ t, (univariateScore p_e t - estResidualScore μZ p_e u_m u_σ t) ^ 2 ∂μ_e ≤
        18 * ((1 + C_σ) / (1 - C_σ)) ^ 2 * Real.exp (76 * C_ρ * C_m ^ 2) *
          ((4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (32 * C_ε ^ 2) + 2 * (33 * C_ρ)) * A_σ +
            4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m) := by
  intro μ_e A_m A_σ
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  obtain ⟨z₀⟩ := nonempty_of_isProb μZ
  have hCm0 : 0 ≤ C_m := (abs_nonneg _).trans (hCm z₀)
  have hCσ0 : 0 ≤ C_σ := (abs_nonneg _).trans (hCσ z₀)
  have hp_meas : Measurable p_e := hp.continuous.measurable
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_ls hpos hint
  -- Deduce C_σ ≤ 1/18 < 1 automatically from Cramér–Rao (`1 ≤ √C_ρ * C_ε`)
  have hcr : 1 ≤ Real.sqrt C_ρ * C_ε :=
    one_le_sqrt_mul_of_hasSubgaussianMGF_of_univariateScore hp hp' hpos hint hCρ
      ⟨aemeasurable_id, by simp⟩ hsub_e hCε.le
  have hCσ_le : C_σ ≤ 1 / 18 := by
    have h1 : C_σ * 1 ≤ C_σ * (Real.sqrt C_ρ * C_ε) := mul_le_mul_of_nonneg_left hcr hCσ0
    linarith
  have hCσ_lt : C_σ < 1 := by linarith
  -- Regularity of `univariateScore p_e` and `estResidualScore`
  set ρ_e := univariateScore p_e
  set ρ_hat := estResidualScore μZ p_e u_m u_σ
  have hρ_cont : Continuous ρ_e := continuous_univariateScore hp hp' hpos
  have hρhat_cont : Continuous ρ_hat :=
    (differentiable_estResidualScore_of_lipschitz hp hp' hpos hint hCρ hum huσ hCσ
      hCσ_lt).continuous
  have hAm0 : 0 ≤ A_m := integral_nonneg fun _ ↦ sq_nonneg _
  have hAσ0 : 0 ≤ A_σ := integral_nonneg fun _ ↦ sq_nonneg _
  -- Pointwise exponential domination from `pointwise_score_sub_estResidualScore_sq_le`
  set K₀ : ℝ := ((1 + C_σ) / (1 - C_σ)) ^ 2 * Real.exp (76 * C_ρ * C_m ^ 2)
  have hK₀_nonneg : 0 ≤ K₀ := by dsimp [K₀]; positivity
  set W : ℝ → ℝ := fun t ↦ Real.exp (ρ_e t ^ 2 / (9 * C_ρ) + 76 * C_ρ * C_σ ^ 2 * t ^ 2)
  have hW_meas : Measurable W := by
    dsimp [W]
    exact (((hρ_cont.measurable.pow_const 2).div_const _).add
      (measurable_const.mul (measurable_id.pow_const 2))).exp
  have hW_pos (t : ℝ) : 0 < W t := Real.exp_pos _
  have hpt (t : ℝ) : (ρ_e t - ρ_hat t) ^ 2 ≤
      K₀ * (4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_σ * (t ^ 2 * W t) +
        4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m * W t +
        2 * A_σ * (ρ_e t ^ 2 * W t)) := by
    have hbase := pointwise_score_sub_estResidualScore_sq_le (μZ := μZ) hp hp' hpos hint hCρ
      hum huσ hCm hCσ hCσ_lt t
    have hyoung : 4 * (C_m + C_σ * |t|) * |ρ_e t| + 2 * C_ρ * (C_m + C_σ * |t|) ^ 2 ≤
        76 * C_ρ * C_m ^ 2 + (ρ_e t ^ 2 / (9 * C_ρ) + 76 * C_ρ * C_σ ^ 2 * t ^ 2) := by
      have hsq1 : 0 ≤ (|ρ_e t| / (3 * Real.sqrt C_ρ) -
          6 * Real.sqrt C_ρ * (C_m + C_σ * |t|)) ^ 2 := sq_nonneg _
      have hsq1' : 4 * (C_m + C_σ * |t|) * |ρ_e t| ≤
          ρ_e t ^ 2 / (9 * C_ρ) + 36 * C_ρ * (C_m + C_σ * |t|) ^ 2 := by
        have h1 : (|ρ_e t| / (3 * Real.sqrt C_ρ) - 6 * Real.sqrt C_ρ * (C_m + C_σ * |t|)) ^ 2 =
            ρ_e t ^ 2 / (9 * C_ρ) - 4 * (C_m + C_σ * |t|) * |ρ_e t| +
              36 * C_ρ * (C_m + C_σ * |t|) ^ 2 := by
          have hs : Real.sqrt C_ρ ≠ 0 := (Real.sqrt_pos.mpr hCρ_pos).ne'
          field_simp [hs, hCρ_pos.ne']
          rw [Real.sq_sqrt hCρ_pos.le]
          ring_nf
          rw [sq_abs]
          ring
        linarith
      have hsq2 : (C_m + C_σ * |t|) ^ 2 ≤ 2 * C_m ^ 2 + 2 * C_σ ^ 2 * t ^ 2 := by
        nlinarith [sq_nonneg (C_m - C_σ * |t|), sq_abs t]
      nlinarith
    have hexp_le : ((1 + C_σ) / (1 - C_σ)) ^ 2 *
        Real.exp (4 * (C_m + C_σ * |t|) * |ρ_e t| + 2 * C_ρ * (C_m + C_σ * |t|) ^ 2) ≤
        K₀ * W t := by
      dsimp only [K₀, W]
      rw [mul_assoc (((1 + C_σ) / (1 - C_σ)) ^ 2), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyoung) (sq_nonneg _)
    have hR1_nn : 0 ≤ 4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_σ * t ^ 2 +
        4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m + 2 * ρ_e t ^ 2 * A_σ := by positivity
    refine hbase.trans ((mul_le_mul_of_nonneg_left hexp_le hR1_nn).trans_eq ?_)
    ring
  obtain ⟨hW_rpow_int, hW_lp, hW_norm_le⟩ :=
    estResidualScore_weight_lp_bound hp hp' hpos hint hCρ hCσ0 hCε hsub_e hsmall
  -- L^{17} bounds for `t ↦ t^2`, `1`, and `t ↦ ρ_e t^2` with conjugate `17/16`
  have hpq17 : Real.HolderConjugate (17 : ℝ) (17 / 16 : ℝ) :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  -- Term 1: t^2
  have ht34_int : Integrable (fun t : ℝ ↦ (t ^ 2) ^ (17 : ℝ)) μ_e := by
    have hexp_half := hasSubgaussianMGF_integrable_exp_sq_div hsub_e hCε
      (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num)
    refine (hexp_half.const_mul ((17 : ℕ)! * (4 * C_ε ^ 2) ^ 17)).mono'
      ((measurable_id.pow_const 2).pow_const (17 : ℝ)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    have heq : (t ^ 2) ^ (17 : ℝ) = (t ^ 2) ^ (17 : ℕ) := Real.rpow_natCast _ 17
    rw [heq, Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) 17)]
    have hpow := Real.pow_div_factorial_le_exp (t ^ 2 / (4 * C_ε ^ 2)) (by positivity) 17
    have harg : (1 / 2 : ℝ) * (id t) ^ 2 / (2 * C_ε ^ 2) = t ^ 2 / (4 * C_ε ^ 2) := by
      simp only [id_eq]; field_simp [hCε.ne']; ring
    rw [harg]
    rw [div_pow, div_le_iff₀ (by positivity)] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (4 * C_ε ^ 2) ^ 17)
    have hcancel : (t ^ 2) ^ 17 / (4 * C_ε ^ 2) ^ 17 * (4 * C_ε ^ 2) ^ 17 = (t ^ 2) ^ 17 :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  have ht2_lp : MemLp (fun t : ℝ ↦ t ^ 2) (ENNReal.ofReal 17) μ_e :=
    memLp_of_nonneg_integrable_rpow (by norm_num) (measurable_id.pow_const 2).aestronglyMeasurable
      (fun _ ↦ sq_nonneg _) ht34_int
  have ht2W_int : Integrable (fun t : ℝ ↦ t ^ 2 * W t) μ_e :=
    integrable_mul_of_holder_nonneg hpq17 (measurable_id.pow_const 2).aestronglyMeasurable
      hW_meas.aestronglyMeasurable (fun _ ↦ sq_nonneg _) (fun t ↦ (hW_pos t).le)
      ht34_int hW_rpow_int
  have ht2W_le : ∫ t, t ^ 2 * W t ∂μ_e ≤ 32 * C_ε ^ 2 * 18 := by
    have hcs := integral_mul_norm_le_Lp_mul_Lq hpq17 ht2_lp hW_lp
    have h34_le : ∫ t, (t ^ 2) ^ (17 : ℝ) ∂μ_e ≤ (32 * C_ε ^ 2) ^ (17 : ℝ) := by
      have hgam := hasSubgaussianMGF_integral_abs_rpow_le_mul_Gamma hsub_e hCε
        (show (0 : ℝ) < 34 by norm_num)
      have hlhs : ∫ t, (t ^ 2) ^ (17 : ℝ) ∂μ_e = ∫ t, |id t| ^ (34 : ℝ) ∂μ_e :=
        integral_congr_ae (.of_forall fun t ↦ by
          dsimp only; simp only [id_eq]
          rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show (34 : ℝ) = ((34 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show (34 : ℕ) = 2 * 17 by rfl, pow_mul, sq_abs])
      rw [hlhs]
      refine hgam.trans ?_
      rw [show (34 : ℝ) / 2 = ((16 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
        show ((16 : ℕ) : ℝ) + 1 = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (34 : ℝ) = ((34 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, ← pow_mul]
      have hnum : (34 : ℝ) * 2 ^ 17 * ((16 : ℕ)! : ℝ) ≤ 32 ^ 17 := by
        norm_num [Nat.factorial]
      have hpow_eq : C_ε ^ (2 * 17) = C_ε ^ 34 := by rfl
      rw [hpow_eq]
      push_cast
      nlinarith [pow_nonneg hCε.le 34]
    have ht_norm : (∫ t, ‖t ^ 2‖ ^ (17 : ℝ) ∂μ_e) ^ (1 / (17 : ℝ)) ≤ 32 * C_ε ^ 2 := by
      have heq : ∫ t, ‖t ^ 2‖ ^ (17 : ℝ) ∂μ_e = ∫ t, (t ^ 2) ^ (17 : ℝ) ∂μ_e :=
        integral_congr_ae (.of_forall fun t ↦ by
          dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)])
      rw [heq]
      calc (∫ t, (t ^ 2) ^ (17 : ℝ) ∂μ_e) ^ (1 / (17 : ℝ))
          ≤ ((32 * C_ε ^ 2) ^ (17 : ℝ)) ^ (1 / (17 : ℝ)) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
              h34_le (by norm_num)
        _ = 32 * C_ε ^ 2 := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
    have hW_eq : (∫ t, ‖W t‖ ^ (17 / 16 : ℝ) ∂μ_e) ^ (1 / (17 / 16 : ℝ)) =
        (∫ t, W t ^ (17 / 16 : ℝ) ∂μ_e) ^ (1 / (17 / 16 : ℝ)) := by
      congr 1; exact integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hW_pos t).le])
    have hlhs_eq : ∫ t, t ^ 2 * W t ∂μ_e = ∫ t, ‖t ^ 2‖ * ‖W t‖ ∂μ_e :=
      integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hW_pos t).le])
    rw [hlhs_eq]
    refine hcs.trans ?_
    rw [hW_eq]
    exact mul_le_mul ht_norm hW_norm_le
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (hW_pos _).le _) _)
      (by positivity)
  -- Term 2: 1 * W
  have hW_int : Integrable W μ_e := by
    have h := integrable_mul_of_holder_nonneg hpq17
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) μ_e)
      hW_meas.aestronglyMeasurable (fun _ ↦ zero_le_one) (fun t ↦ (hW_pos t).le)
      (by simp) hW_rpow_int
    simpa only [one_mul] using h
  have hW_le : ∫ t, W t ∂μ_e ≤ 18 := by
    have hcs := integral_mul_norm_le_Lp_mul_Lq hpq17 (memLp_const (1 : ℝ)) hW_lp
    have hlhs : ∫ t, W t ∂μ_e = ∫ t, ‖(1 : ℝ)‖ * ‖W t‖ ∂μ_e :=
      integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [norm_one, one_mul, Real.norm_of_nonneg (hW_pos t).le])
    rw [hlhs]
    refine hcs.trans ?_
    simp only [norm_one, Real.one_rpow, integral_const, probReal_univ, one_smul, one_mul]
    have hW_eq : (∫ t, ‖W t‖ ^ (17 / 16 : ℝ) ∂μ_e) ^ (1 / (17 / 16 : ℝ)) =
        (∫ t, W t ^ (17 / 16 : ℝ) ∂μ_e) ^ (1 / (17 / 16 : ℝ)) := by
      congr 1; exact integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hW_pos t).le])
    rw [hW_eq]; exact hW_norm_le
  -- Term 3: ρ_e^2 * W
  have hρ34_int : Integrable (fun t : ℝ ↦ (ρ_e t ^ 2) ^ (17 : ℝ)) μ_e := by
    rw [integrable_withDensity_ls_iff hp_meas hpos]
    have h0 := integrable_univariateScore_pow_two_mul_mul hp hp' hpos hint hCρ 17
    refine h0.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  have hρ2_lp : MemLp (fun t : ℝ ↦ ρ_e t ^ 2) (ENNReal.ofReal 17) μ_e :=
    memLp_of_nonneg_integrable_rpow (by norm_num)
      (hρ_cont.measurable.pow_const 2).aestronglyMeasurable (fun _ ↦ sq_nonneg _) hρ34_int
  have hρ2W_int : Integrable (fun t : ℝ ↦ ρ_e t ^ 2 * W t) μ_e :=
    integrable_mul_of_holder_nonneg hpq17 (hρ_cont.measurable.pow_const 2).aestronglyMeasurable
      hW_meas.aestronglyMeasurable (fun _ ↦ sq_nonneg _) (fun t ↦ (hW_pos t).le)
      hρ34_int hW_rpow_int
  have hρ2W_le : ∫ t, ρ_e t ^ 2 * W t ∂μ_e ≤ 33 * C_ρ * 18 := by
    have hcs := integral_mul_norm_le_Lp_mul_Lq hpq17 hρ2_lp hW_lp
    have h34_le : ∫ t, (ρ_e t ^ 2) ^ (17 : ℝ) ∂μ_e ≤ (33 * C_ρ) ^ (17 : ℝ) := by
      rw [integral_withDensity_ls_eq hp_meas hpos]
      have heq : (fun t ↦ (ρ_e t ^ 2) ^ (17 : ℝ) * p_e t) =
          fun t ↦ univariateScore p_e t ^ (2 * 17) * p_e t :=
        funext fun t ↦ by
          rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      rw [heq]
      refine (integral_univariateScore_pow_two_mul_mul_le hp hp' hpos hint hCρ 17).trans ?_
      rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
      have hnum : (((2 * 17 - 1)‼ : ℕ) : ℝ) ≤ 33 ^ 17 := by norm_num [Nat.doubleFactorial]
      nlinarith [pow_nonneg hCρ_pos.le 17]
    have hρ_norm : (∫ t, ‖ρ_e t ^ 2‖ ^ (17 : ℝ) ∂μ_e) ^ (1 / (17 : ℝ)) ≤ 33 * C_ρ := by
      have heq : ∫ t, ‖ρ_e t ^ 2‖ ^ (17 : ℝ) ∂μ_e = ∫ t, (ρ_e t ^ 2) ^ (17 : ℝ) ∂μ_e :=
        integral_congr_ae (.of_forall fun t ↦ by
          dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)])
      rw [heq]
      calc (∫ t, (ρ_e t ^ 2) ^ (17 : ℝ) ∂μ_e) ^ (1 / (17 : ℝ))
          ≤ ((33 * C_ρ) ^ (17 : ℝ)) ^ (1 / (17 : ℝ)) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
              h34_le (by norm_num)
        _ = 33 * C_ρ := by rw [← Real.rpow_mul (by positivity)]; norm_num
    have hW_eq : (∫ t, ‖W t‖ ^ (17 / 16 : ℝ) ∂μ_e) ^ (1 / (17 / 16 : ℝ)) =
        (∫ t, W t ^ (17 / 16 : ℝ) ∂μ_e) ^ (1 / (17 / 16 : ℝ)) := by
      congr 1; exact integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hW_pos t).le])
    have hlhs_eq : ∫ t, ρ_e t ^ 2 * W t ∂μ_e = ∫ t, ‖ρ_e t ^ 2‖ * ‖W t‖ ∂μ_e :=
      integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hW_pos t).le])
    rw [hlhs_eq]
    refine hcs.trans ?_
    rw [hW_eq]
    exact mul_le_mul hρ_norm hW_norm_le
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (hW_pos _).le _) _)
      (by positivity)
  -- Combine the three integrable majorant terms
  have hT1_int : Integrable (fun t ↦ 4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_σ * (t ^ 2 * W t)) μ_e :=
    ht2W_int.const_mul _
  have hT2_int : Integrable (fun t ↦ 4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m * W t) μ_e :=
    hW_int.const_mul _
  have hT3_int : Integrable (fun t ↦ 2 * A_σ * (ρ_e t ^ 2 * W t)) μ_e :=
    hρ2W_int.const_mul _
  have hT12_int : Integrable (fun t ↦ 4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_σ * (t ^ 2 * W t) +
      4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m * W t) μ_e := hT1_int.add hT2_int
  have hmaj_int : Integrable (fun t ↦ K₀ * (4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_σ * (t ^ 2 * W t) +
      4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m * W t + 2 * A_σ * (ρ_e t ^ 2 * W t))) μ_e :=
    (hT12_int.add hT3_int).const_mul K₀
  have hlhs_int : Integrable (fun t ↦ (ρ_e t - ρ_hat t) ^ 2) μ_e :=
    hmaj_int.mono' ((hρ_cont.sub hρhat_cont).pow 2).aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ t, (ρ_e t - ρ_hat t) ^ 2 ∂μ_e
      ≤ ∫ t, K₀ * (4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_σ * (t ^ 2 * W t) +
          4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m * W t + 2 * A_σ * (ρ_e t ^ 2 * W t)) ∂μ_e :=
        integral_mono hlhs_int hmaj_int hpt
    _ = K₀ * (4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_σ * (∫ t, t ^ 2 * W t ∂μ_e) +
          4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m * (∫ t, W t ∂μ_e) +
          2 * A_σ * (∫ t, ρ_e t ^ 2 * W t ∂μ_e)) := by
        rw [integral_const_mul, integral_add hT12_int hT3_int, integral_add hT1_int hT2_int,
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ K₀ * (4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_σ * (32 * C_ε ^ 2 * 18) +
          4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m * 18 +
          2 * A_σ * (33 * C_ρ * 18)) := by
        refine mul_le_mul_of_nonneg_left ?_ hK₀_nonneg
        gcongr
    _ = 18 * ((1 + C_σ) / (1 - C_σ)) ^ 2 * Real.exp (76 * C_ρ * C_m ^ 2) *
          ((4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * (32 * C_ε ^ 2) + 2 * (33 * C_ρ)) * A_σ +
            4 * C_ρ ^ 2 * (1 + C_σ) ^ 2 * A_m) := by
        dsimp only [K₀]; ring

end SubgaussianResidualScore

/-! ### 2. Residual Score Shift Bound -/

section ResidualShift

/-- **Estimated-Residual Score Shift Bound (`\label{lem:estimatedresidual}`, `C_σ < 1`)**:
for a `C²` positive unit-integral density `p_e` with `C_ρ`-Lipschitz score and finite eighth moment
`∫ t^8 dμ_e ≤ C_ε^8`, and measurable perturbations `|u_m| ≤ C_m`, `|u_σ| ≤ C_σ < 1`, the squared
shift error `(ρ_{\hat ε}(ε) - ρ_{\hat ε}(\hat ε))²` on the true estimated residual
`\hat ε = (ε - u_m(Z)) / (1 + u_σ(Z))` is integrable on `μ_e.prod μZ` and bounded by an explicit
constant depending only on `(C_ρ, C_m, C_σ, C_ε)` times `A_m + A_σ`. -/
theorem estResidualScore_shift_sq_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m u_σ : 𝒵 → ℝ}
    {C_ρ C_m C_σ C_ε : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hCε : 0 ≤ C_ε)
    (he8_int : Integrable (fun t : ℝ ↦ t ^ 8)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))))
    (he8_le : ∫ t : ℝ, t ^ 8 ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))) ≤ C_ε ^ 8)
    (hum : Measurable u_m) (huσ : Measurable u_σ)
    (hCm : ∀ z, |u_m z| ≤ C_m) (hCσ : ∀ z, |u_σ z| ≤ C_σ) (hCσ_lt : C_σ < 1) :
    let μ_e := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    let ρ_hat := estResidualScore μZ p_e u_m u_σ
    let K_σ := 1 / (1 - C_σ)
    let B_D := 8 * (397 * C_ρ ^ 2 + 576 * C_ρ ^ 4 * K_σ ^ 4 * C_σ ^ 4 * C_ε ^ 4 +
      576 * C_ρ ^ 4 * K_σ ^ 4 * C_m ^ 4)
    let A_m := ∫ z, u_m z ^ 2 ∂μZ
    let A_σ := ∫ z, u_σ z ^ 2 ∂μZ
    Integrable (fun ez : ℝ × 𝒵 ↦
        (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) (μ_e.prod μZ) ∧
      ∫ ez : ℝ × 𝒵,
        (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod μZ) ≤
        2 * K_σ ^ 2 * (1 + C_σ) ^ 4 * B_D * (C_ε ^ 2 * A_σ + A_m) := by
  intro μ_e ρ_hat K_σ B_D A_m A_σ
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  obtain ⟨z₀⟩ := nonempty_of_isProb μZ
  have hCm0 : 0 ≤ C_m := (abs_nonneg _).trans (hCm z₀)
  have hCσ0 : 0 ≤ C_σ := (abs_nonneg _).trans (hCσ z₀)
  have hKσ_pos : 0 < K_σ := div_pos zero_lt_one (sub_pos.mpr hCσ_lt)
  have hp_meas : Measurable p_e := hp.continuous.measurable
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_ls hpos hint
  set ρ_e := univariateScore p_e
  have hρ_cont : Continuous ρ_e := continuous_univariateScore hp hp' hpos
  have hρhat_diff : Differentiable ℝ ρ_hat :=
    differentiable_estResidualScore_of_lipschitz hp hp' hpos hint hCρ hum huσ hCσ hCσ_lt
  have huσ_pos (z : 𝒵) : 0 < 1 + u_σ z := by linarith [neg_le_of_abs_le (hCσ z)]
  have huσ_ge (z : 𝒵) : 1 - C_σ ≤ 1 + u_σ z := by linarith [neg_le_of_abs_le (hCσ z)]
  set D : ℝ → ℝ := fun e ↦ C_ρ + 6 * ρ_e e ^ 2 +
    24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2 * e ^ 2 + 24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2
  have hD_nn (e : ℝ) : 0 ≤ D e := by dsimp [D]; positivity
  have hD_meas : Measurable D := by
    dsimp [D]
    exact ((measurable_const.add (measurable_const.mul (hρ_cont.measurable.pow_const 2))).add
      (measurable_const.mul (measurable_id.pow_const 2))).add measurable_const
  -- Pointwise MVT bound separating `e` and `z`
  have hpt (e : ℝ) (z : 𝒵) :
      (ρ_hat e - ρ_hat ((e - u_m z) / (1 + u_σ z))) ^ 2 ≤
        2 * K_σ ^ 2 * (1 + C_σ) ^ 4 *
          (u_σ z ^ 2 * (e ^ 2 * D e ^ 2) + u_m z ^ 2 * D e ^ 2) := by
    set eHat : ℝ := (e - u_m z) / (1 + u_σ z)
    have hdiff_eq : e - eHat = (u_σ z * e + u_m z) / (1 + u_σ z) := by
      dsimp [eHat]; field_simp [(huσ_pos z).ne']; ring
    have hdiff_abs : |e - eHat| ≤ K_σ * (C_σ * |e| + C_m) := by
      rw [hdiff_eq, abs_div, abs_of_pos (huσ_pos z)]
      have hnum : |u_σ z * e + u_m z| ≤ C_σ * |e| + C_m :=
        (abs_add_le _ _).trans (by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (hCσ z) (abs_nonneg _)) (hCm z))
      calc |u_σ z * e + u_m z| / (1 + u_σ z)
          ≤ (C_σ * |e| + C_m) / (1 - C_σ) :=
            div_le_div₀ (by positivity) hnum (sub_pos.mpr hCσ_lt) (huσ_ge z)
        _ = K_σ * (C_σ * |e| + C_m) := by dsimp [K_σ]; ring
    have hderiv_seg (s : ℝ) (hs : s ∈ Set.uIcc e eHat) :
        |deriv ρ_hat s| ≤ (1 + C_σ) ^ 2 * D e := by
      have hs_dist : |s - e| ≤ |e - eHat| := by
        rcases le_total e eHat with hle | hge
        · rw [Set.uIcc_of_le hle] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hs.2]
        · rw [Set.uIcc_of_ge hge] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonneg (sub_nonneg.mpr hge)]
          linarith [hs.1]
      have hs_le : |s - e| ≤ K_σ * (C_σ * |e| + C_m) := hs_dist.trans hdiff_abs
      have hs_abs : |s| ≤ K_σ * |e| + K_σ * C_m := by
        have htri : |s| ≤ |s - e| + |e| := by simpa using abs_add_le (s - e) e
        have h1 : 1 + K_σ * C_σ = K_σ := by
          dsimp [K_σ]; field_simp [(sub_pos.mpr hCσ_lt).ne']; ring
        have h2 : K_σ * (C_σ * |e| + C_m) + |e| = K_σ * |e| + K_σ * C_m := by
          calc K_σ * (C_σ * |e| + C_m) + |e|
              = (1 + K_σ * C_σ) * |e| + K_σ * C_m := by ring
            _ = K_σ * |e| + K_σ * C_m := by rw [h1]
        linarith
      have hρs : |ρ_e s| ≤ |ρ_e e| + C_ρ * K_σ * (C_σ * |e| + C_m) := by
        have htri : |ρ_e s| ≤ |ρ_e s - ρ_e e| + |ρ_e e| := by
          simpa using abs_add_le (ρ_e s - ρ_e e) (ρ_e e)
        have hlip : |ρ_e s - ρ_e e| ≤ C_ρ * |s - e| :=
          abs_univariateScore_sub_le hp hp' hpos hCρ s e
        have hmul : C_ρ * |s - e| ≤ C_ρ * (K_σ * (C_σ * |e| + C_m)) :=
          mul_le_mul_of_nonneg_left hs_le hCρ_pos.le
        linarith
      have hcomb : |ρ_e s| + C_ρ * C_σ * |s| + C_ρ * C_m ≤
          |ρ_e e| + 2 * C_ρ * K_σ * C_σ * |e| + 2 * C_ρ * K_σ * C_m := by
        have h1 : C_ρ * (K_σ * C_m) + C_ρ * C_σ * (K_σ * C_m) + C_ρ * C_m =
            2 * C_ρ * K_σ * C_m := by
          dsimp [K_σ]; field_simp [(sub_pos.mpr hCσ_lt).ne']; ring
        have h2 : C_ρ * C_σ * |s| ≤ C_ρ * C_σ * (K_σ * |e| + K_σ * C_m) :=
          mul_le_mul_of_nonneg_left hs_abs (by positivity)
        have h3 : C_ρ * K_σ * (C_σ * |e| + C_m) + C_ρ * C_σ * (K_σ * |e| + K_σ * C_m) +
            C_ρ * C_m = 2 * C_ρ * K_σ * C_σ * |e| + 2 * C_ρ * K_σ * C_m := by
          linarith
        linarith
      have hsq3 : (|ρ_e s| + C_ρ * C_σ * |s| + C_ρ * C_m) ^ 2 ≤
          3 * ρ_e e ^ 2 + 12 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2 * e ^ 2 +
            12 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2 := by
        have h1 : (|ρ_e s| + C_ρ * C_σ * |s| + C_ρ * C_m) ^ 2 ≤
            (|ρ_e e| + 2 * C_ρ * K_σ * C_σ * |e| + 2 * C_ρ * K_σ * C_m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcomb 2
        have h3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        have h2 := h3 |ρ_e e| (2 * C_ρ * K_σ * C_σ * |e|) (2 * C_ρ * K_σ * C_m)
        have heq_rhs : 3 * (|ρ_e e| ^ 2 + (2 * C_ρ * K_σ * C_σ * |e|) ^ 2 +
              (2 * C_ρ * K_σ * C_m) ^ 2) =
            3 * ρ_e e ^ 2 + 12 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2 * e ^ 2 +
              12 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2 := by
          rw [sq_abs, mul_pow, sq_abs]; ring
        linarith
      refine (abs_deriv_estResidualScore_le (μZ := μZ) hp hp' hpos hint hCρ hum huσ
        hCm hCσ hCσ_lt s).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      dsimp only [D]; linarith
    have hmvt := abs_sub_le_of_abs_deriv_le_on_uIcc hρhat_diff hderiv_seg
    have hdiff_sq : (e - eHat) ^ 2 ≤ 2 * K_σ ^ 2 * (u_σ z ^ 2 * e ^ 2 + u_m z ^ 2) := by
      rw [hdiff_eq, div_pow]
      have hnum : (u_σ z * e + u_m z) ^ 2 ≤ 2 * (u_σ z ^ 2 * e ^ 2 + u_m z ^ 2) := by
        nlinarith [sq_nonneg (u_σ z * e - u_m z)]
      have hden : (1 - C_σ) ^ 2 ≤ (1 + u_σ z) ^ 2 :=
        pow_le_pow_left₀ (sub_pos.mpr hCσ_lt).le (huσ_ge z) 2
      calc (u_σ z * e + u_m z) ^ 2 / (1 + u_σ z) ^ 2
          ≤ (2 * (u_σ z ^ 2 * e ^ 2 + u_m z ^ 2)) / (1 - C_σ) ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos (sub_pos.mpr hCσ_lt)) hden
        _ = 2 * K_σ ^ 2 * (u_σ z ^ 2 * e ^ 2 + u_m z ^ 2) := by
            dsimp [K_σ]; field_simp [(sub_pos.mpr hCσ_lt).ne']
    calc (ρ_hat e - ρ_hat eHat) ^ 2 = |ρ_hat e - ρ_hat eHat| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 + C_σ) ^ 2 * D e * |e - eHat|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmvt 2
      _ = (1 + C_σ) ^ 4 * D e ^ 2 * (e - eHat) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
      _ ≤ (1 + C_σ) ^ 4 * D e ^ 2 * (2 * K_σ ^ 2 * (u_σ z ^ 2 * e ^ 2 + u_m z ^ 2)) :=
          mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
      _ = 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 *
            (u_σ z ^ 2 * (e ^ 2 * D e ^ 2) + u_m z ^ 2 * D e ^ 2) := by ring
  -- Moment bounds on `D e ^ 4` and `e ^ 4` under `μ_e`
  have hρ8_int : Integrable (fun e : ℝ ↦ ρ_e e ^ 8) μ_e := by
    rw [integrable_withDensity_ls_iff hp_meas hpos]
    rw [show (8 : ℕ) = 2 * 4 by rfl]
    exact integrable_univariateScore_pow_two_mul_mul hp hp' hpos hint hCρ 4
  have hρ8_le : ∫ e, ρ_e e ^ 8 ∂μ_e ≤ 105 * C_ρ ^ 4 := by
    rw [integral_withDensity_ls_eq hp_meas hpos]
    have h0 := integral_univariateScore_pow_two_mul_mul_le hp hp' hpos hint hCρ 4
    have hdf : (((2 * 4 - 1)‼ : ℕ) : ℝ) = 105 := by norm_num [Nat.doubleFactorial]
    rw [show (8 : ℕ) = 2 * 4 by rfl]
    simpa only [hdf, mul_comm] using h0
  have hD4_int : Integrable (fun e : ℝ ↦ D e ^ 4) μ_e := by
    have hmaj : Integrable (fun e : ℝ ↦ 64 * (C_ρ ^ 4 + (6 * ρ_e e ^ 2) ^ 4 +
        (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2 * e ^ 2) ^ 4 +
        (24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2) ^ 4)) μ_e := by
      have h1 : Integrable (fun e : ℝ ↦ (6 * ρ_e e ^ 2) ^ 4) μ_e :=
        (hρ8_int.const_mul (6 ^ 4)).congr (.of_forall fun e ↦ by ring)
      have h2 : Integrable (fun e : ℝ ↦ (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2 * e ^ 2) ^ 4) μ_e :=
        (he8_int.const_mul ((24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4)).congr
          (.of_forall fun e ↦ by ring)
      exact ((((integrable_const _).add h1).add h2).add (integrable_const _)).const_mul 64
    refine hmaj.mono' (hD_meas.pow_const 4).aestronglyMeasurable (.of_forall fun e ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hD_nn e) 4)]
    exact pow_four_add_four_le _ _ _ _
  have hD4_le : ∫ e, D e ^ 4 ∂μ_e ≤ B_D ^ 2 := by
    have h1i : Integrable (fun _ : ℝ ↦ C_ρ ^ 4) μ_e := integrable_const _
    have h2i : Integrable (fun e : ℝ ↦ 1296 * ρ_e e ^ 8) μ_e := hρ8_int.const_mul 1296
    have h3i : Integrable (fun e : ℝ ↦ (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4 * e ^ 8) μ_e :=
      he8_int.const_mul _
    have h4i : Integrable (fun _ : ℝ ↦ (24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2) ^ 4) μ_e :=
      integrable_const _
    have h12i : Integrable (fun e : ℝ ↦ C_ρ ^ 4 + 1296 * ρ_e e ^ 8) μ_e := h1i.add h2i
    have h13i : Integrable (fun e : ℝ ↦ C_ρ ^ 4 + 1296 * ρ_e e ^ 8 +
        (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4 * e ^ 8) μ_e := h12i.add h3i
    have hmaj_int : Integrable (fun e : ℝ ↦ 64 * (C_ρ ^ 4 + 1296 * ρ_e e ^ 8 +
        (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4 * e ^ 8 +
        (24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2) ^ 4)) μ_e := (h13i.add h4i).const_mul 64
    have hpt4 (e : ℝ) : D e ^ 4 ≤ 64 * (C_ρ ^ 4 + 1296 * ρ_e e ^ 8 +
        (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4 * e ^ 8 +
        (24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2) ^ 4) := by
      refine (pow_four_add_four_le _ _ _ _).trans_eq ?_; ring
    calc ∫ e, D e ^ 4 ∂μ_e
        ≤ ∫ e, 64 * (C_ρ ^ 4 + 1296 * ρ_e e ^ 8 +
            (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4 * e ^ 8 +
            (24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2) ^ 4) ∂μ_e :=
          integral_mono hD4_int hmaj_int hpt4
      _ = 64 * (C_ρ ^ 4 + 1296 * (∫ e, ρ_e e ^ 8 ∂μ_e) +
            (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4 * (∫ e, e ^ 8 ∂μ_e) +
            (24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2) ^ 4) := by
          rw [integral_const_mul, integral_add h13i h4i, integral_add h12i h3i,
            integral_add h1i h2i, integral_const_mul, integral_const_mul]
          simp only [integral_const, probReal_univ, one_smul]
      _ ≤ 64 * (C_ρ ^ 4 + 1296 * (105 * C_ρ ^ 4) +
            (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4 * C_ε ^ 8 +
            (24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2) ^ 4) := by gcongr
      _ ≤ B_D ^ 2 := by
          set a : ℝ := 397 * C_ρ ^ 2
          set b : ℝ := 576 * C_ρ ^ 4 * K_σ ^ 4 * C_σ ^ 4 * C_ε ^ 4
          set c : ℝ := 576 * C_ρ ^ 4 * K_σ ^ 4 * C_m ^ 4
          have ha : 0 ≤ a := by dsimp [a]; positivity
          have hb : 0 ≤ b := by dsimp [b]; positivity
          have hc : 0 ≤ c := by dsimp [c]; positivity
          have hsq_le : a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by nlinarith
          have hBD_eq : B_D ^ 2 = 64 * (a + b + c) ^ 2 := by dsimp [B_D, a, b, c]; ring
          have hlhs_le : C_ρ ^ 4 + 1296 * (105 * C_ρ ^ 4) +
              (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4 * C_ε ^ 8 +
              (24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2) ^ 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
            have h1 : C_ρ ^ 4 + 1296 * (105 * C_ρ ^ 4) ≤ a ^ 2 := by
              dsimp [a]; nlinarith [pow_nonneg hCρ_pos.le 4]
            have h2 : (24 * C_ρ ^ 2 * K_σ ^ 2 * C_σ ^ 2) ^ 4 * C_ε ^ 8 = b ^ 2 := by
              dsimp [b]; ring
            have h3 : (24 * C_ρ ^ 2 * K_σ ^ 2 * C_m ^ 2) ^ 4 = c ^ 2 := by
              dsimp [c]; ring
            linarith
          rw [hBD_eq]; linarith
  have hBD_nn : 0 ≤ B_D := by dsimp [B_D]; positivity
  -- Deduce L^2 integrability and bounds for `D^2` and `e^2 * D^2` via Cauchy–Schwarz
  have hD2_lp : MemLp (fun e : ℝ ↦ D e ^ 2) (ENNReal.ofReal 2) μ_e := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq (hD_meas.pow_const 2).aestronglyMeasurable).mpr ?_
    exact hD4_int.congr (.of_forall fun e ↦ by ring)
  have hD2_int : Integrable (fun e : ℝ ↦ D e ^ 2) μ_e :=
    (hD2_lp.integrable (by rw [ENNReal.ofReal_ofNat]; norm_num))
  have hD2_le : ∫ e, D e ^ 2 ∂μ_e ≤ B_D := by
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (memLp_const (1 : ℝ)) hD2_lp
    have hlhs : ∫ e, D e ^ 2 ∂μ_e = ∫ e, ‖(1 : ℝ)‖ * ‖D e ^ 2‖ ∂μ_e :=
      integral_congr_ae (.of_forall fun e ↦ by
        dsimp only; rw [norm_one, one_mul, Real.norm_of_nonneg (sq_nonneg _)])
    have hrhs : (∫ e, ‖D e ^ 2‖ ^ (2 : ℝ) ∂μ_e) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ e, D e ^ 4 ∂μ_e) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun e ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]; ring)
    rw [hlhs]
    refine hcs.trans ?_
    simp only [norm_one, Real.one_rpow, integral_const, probReal_univ, one_smul, one_mul]
    rw [hrhs]
    exact (Real.sqrt_le_sqrt hD4_le).trans_eq (Real.sqrt_sq hBD_nn)
  have he4_int : Integrable (fun e : ℝ ↦ e ^ 4) μ_e := by
    refine ((integrable_const (1 : ℝ)).add he8_int).mono'
      (measurable_id.pow_const 4).aestronglyMeasurable (.of_forall fun e ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change e ^ 4 ≤ 1 + e ^ 8
    have h8 : e ^ 8 = (e ^ 4) ^ 2 := by ring
    rw [h8]; nlinarith [sq_nonneg (e ^ 4 - 1)]
  have he4_le : ∫ e, e ^ 4 ∂μ_e ≤ C_ε ^ 4 := by
    have he4_lp : MemLp (fun e : ℝ ↦ e ^ 4) (ENNReal.ofReal 2) μ_e := by
      rw [ENNReal.ofReal_ofNat]
      refine (memLp_two_iff_integrable_sq (measurable_id.pow_const 4).aestronglyMeasurable).mpr ?_
      exact he8_int.congr (.of_forall fun e ↦ by dsimp only; simp only [id_eq]; ring)
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (memLp_const (1 : ℝ)) he4_lp
    have hlhs : ∫ e, e ^ 4 ∂μ_e = ∫ e, ‖(1 : ℝ)‖ * ‖e ^ 4‖ ∂μ_e :=
      integral_congr_ae (.of_forall fun e ↦ by
        dsimp only; rw [norm_one, one_mul, Real.norm_of_nonneg (by positivity)])
    have hrhs : (∫ e, ‖e ^ 4‖ ^ (2 : ℝ) ∂μ_e) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ e, e ^ 8 ∂μ_e) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun e ↦ by
        dsimp only; rw [Real.norm_of_nonneg (by positivity), Real.rpow_two]; ring)
    rw [hlhs]
    refine hcs.trans ?_
    simp only [norm_one, Real.one_rpow, integral_const, probReal_univ, one_smul, one_mul]
    rw [hrhs]
    calc Real.sqrt (∫ e, e ^ 8 ∂μ_e) ≤ Real.sqrt ((C_ε ^ 4) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [show (C_ε ^ 4) ^ 2 = C_ε ^ 8 by ring])
      _ = C_ε ^ 4 := Real.sqrt_sq (pow_nonneg hCε 4)
  have he2_lp : MemLp (fun e : ℝ ↦ e ^ 2) (ENNReal.ofReal 2) μ_e := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq (measurable_id.pow_const 2).aestronglyMeasurable).mpr ?_
    exact he4_int.congr (.of_forall fun e ↦ by dsimp only; simp only [id_eq]; ring)
  have he2D2_int : Integrable (fun e : ℝ ↦ e ^ 2 * D e ^ 2) μ_e :=
    integrable_mul_of_holder_nonneg Real.HolderConjugate.two_two
      (measurable_id.pow_const 2).aestronglyMeasurable (hD_meas.pow_const 2).aestronglyMeasurable
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      (he4_int.congr (.of_forall fun e ↦ by dsimp only; rw [Real.rpow_two]; ring))
      (hD4_int.congr (.of_forall fun e ↦ by dsimp only; rw [Real.rpow_two]; ring))
  have he2D2_le : ∫ e, e ^ 2 * D e ^ 2 ∂μ_e ≤ C_ε ^ 2 * B_D := by
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two he2_lp hD2_lp
    have hlhs : ∫ e, e ^ 2 * D e ^ 2 ∂μ_e = ∫ e, ‖e ^ 2‖ * ‖D e ^ 2‖ ∂μ_e :=
      integral_congr_ae (.of_forall fun e ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)])
    have hr1 : (∫ e, ‖e ^ 2‖ ^ (2 : ℝ) ∂μ_e) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ e, e ^ 4 ∂μ_e) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun e ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]; ring)
    have hr2 : (∫ e, ‖D e ^ 2‖ ^ (2 : ℝ) ∂μ_e) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ e, D e ^ 4 ∂μ_e) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (.of_forall fun e ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]; ring)
    rw [hlhs]
    refine hcs.trans ?_
    rw [hr1, hr2]
    have h1 : Real.sqrt (∫ e, e ^ 4 ∂μ_e) ≤ C_ε ^ 2 :=
      (Real.sqrt_le_sqrt (by linarith [show (C_ε ^ 2) ^ 2 = C_ε ^ 4 by ring])).trans_eq
        (Real.sqrt_sq (sq_nonneg C_ε))
    have h2 : Real.sqrt (∫ e, D e ^ 4 ∂μ_e) ≤ B_D :=
      (Real.sqrt_le_sqrt hD4_le).trans_eq (Real.sqrt_sq hBD_nn)
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (sq_nonneg C_ε)
  -- Integrate over `μ_e.prod μZ`
  have hum_sq_int : Integrable (fun z ↦ u_m z ^ 2) μZ :=
    Integrable.of_bound (hum.pow_const 2).aestronglyMeasurable (C_m ^ 2) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCm z) 2)
  have huσ_sq_int : Integrable (fun z ↦ u_σ z ^ 2) μZ :=
    Integrable.of_bound (huσ.pow_const 2).aestronglyMeasurable (C_σ ^ 2) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCσ z) 2)
  have hP1 : Integrable (fun ez : ℝ × 𝒵 ↦ (ez.1 ^ 2 * D ez.1 ^ 2) * u_σ ez.2 ^ 2) (μ_e.prod μZ) :=
    he2D2_int.mul_prod huσ_sq_int
  have hP2 : Integrable (fun ez : ℝ × 𝒵 ↦ D ez.1 ^ 2 * u_m ez.2 ^ 2) (μ_e.prod μZ) :=
    hD2_int.mul_prod hum_sq_int
  have hmaj_prod : Integrable (fun ez : ℝ × 𝒵 ↦ 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 *
      (u_σ ez.2 ^ 2 * (ez.1 ^ 2 * D ez.1 ^ 2) + u_m ez.2 ^ 2 * D ez.1 ^ 2)) (μ_e.prod μZ) := by
    have h1 : Integrable (fun ez : ℝ × 𝒵 ↦ u_σ ez.2 ^ 2 * (ez.1 ^ 2 * D ez.1 ^ 2)) (μ_e.prod μZ) :=
      hP1.congr (.of_forall fun _ ↦ mul_comm _ _)
    have h2 : Integrable (fun ez : ℝ × 𝒵 ↦ u_m ez.2 ^ 2 * D ez.1 ^ 2) (μ_e.prod μZ) :=
      hP2.congr (.of_forall fun _ ↦ mul_comm _ _)
    exact (h1.add h2).const_mul _
  have hlhs_meas : Measurable (fun ez : ℝ × 𝒵 ↦
      (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) := by
    have hhat_m : Measurable (fun ez : ℝ × 𝒵 ↦ (ez.1 - u_m ez.2) / (1 + u_σ ez.2)) :=
      (measurable_fst.sub (hum.comp measurable_snd)).div
        (measurable_const.add (huσ.comp measurable_snd))
    exact ((hρhat_diff.continuous.measurable.comp measurable_fst).sub
      (hρhat_diff.continuous.measurable.comp hhat_m)).pow_const 2
  have hlhs_int : Integrable (fun ez : ℝ × 𝒵 ↦
      (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) (μ_e.prod μZ) :=
    hmaj_prod.mono' hlhs_meas.aestronglyMeasurable (.of_forall fun ez ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ez.1 ez.2)
  refine ⟨hlhs_int, ?_⟩
  have h1i : Integrable (fun ez : ℝ × 𝒵 ↦ u_σ ez.2 ^ 2 * (ez.1 ^ 2 * D ez.1 ^ 2)) (μ_e.prod μZ) :=
    hP1.congr (.of_forall fun _ ↦ mul_comm _ _)
  have h2i : Integrable (fun ez : ℝ × 𝒵 ↦ u_m ez.2 ^ 2 * D ez.1 ^ 2) (μ_e.prod μZ) :=
    hP2.congr (.of_forall fun _ ↦ mul_comm _ _)
  have hint_p1 : ∫ ez : ℝ × 𝒵, u_σ ez.2 ^ 2 * (ez.1 ^ 2 * D ez.1 ^ 2) ∂(μ_e.prod μZ) =
      (∫ e, e ^ 2 * D e ^ 2 ∂μ_e) * A_σ := by
    have heq : (fun ez : ℝ × 𝒵 ↦ u_σ ez.2 ^ 2 * (ez.1 ^ 2 * D ez.1 ^ 2)) =
        fun ez ↦ (ez.1 ^ 2 * D ez.1 ^ 2) * u_σ ez.2 ^ 2 := funext fun _ ↦ mul_comm _ _
    rw [heq]; exact integral_prod_mul (fun e ↦ e ^ 2 * D e ^ 2) (fun z ↦ u_σ z ^ 2)
  have hint_p2 : ∫ ez : ℝ × 𝒵, u_m ez.2 ^ 2 * D ez.1 ^ 2 ∂(μ_e.prod μZ) =
      (∫ e, D e ^ 2 ∂μ_e) * A_m := by
    have heq : (fun ez : ℝ × 𝒵 ↦ u_m ez.2 ^ 2 * D ez.1 ^ 2) =
        fun ez ↦ D ez.1 ^ 2 * u_m ez.2 ^ 2 := funext fun _ ↦ mul_comm _ _
    rw [heq]; exact integral_prod_mul (fun e ↦ D e ^ 2) (fun z ↦ u_m z ^ 2)
  have hAm0 : 0 ≤ A_m := integral_nonneg fun _ ↦ sq_nonneg _
  have hAσ0 : 0 ≤ A_σ := integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ ez : ℝ × 𝒵, (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod μZ)
      ≤ ∫ ez : ℝ × 𝒵, 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 *
          (u_σ ez.2 ^ 2 * (ez.1 ^ 2 * D ez.1 ^ 2) + u_m ez.2 ^ 2 * D ez.1 ^ 2) ∂(μ_e.prod μZ) :=
        integral_mono hlhs_int hmaj_prod fun ez ↦ hpt ez.1 ez.2
    _ = 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 *
          ((∫ e, e ^ 2 * D e ^ 2 ∂μ_e) * A_σ + (∫ e, D e ^ 2 ∂μ_e) * A_m) := by
        rw [integral_const_mul, integral_add h1i h2i, hint_p1, hint_p2]
    _ ≤ 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 * ((C_ε ^ 2 * B_D) * A_σ + B_D * A_m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_right he2D2_le hAσ0)
          (mul_le_mul_of_nonneg_right hD2_le hAm0)
    _ = 2 * K_σ ^ 2 * (1 + C_σ) ^ 4 * B_D * (C_ε ^ 2 * A_σ + A_m) := by ring

end ResidualShift

/-! ### 3. Location-Only Estimated-Residual Lemmas (Appendix C.4–C.5) -/

section LocationOnly

/-- **Location-Only Estimated-Residual Score Approximation
(`\label{lem:estimatedresidualscore_locationonly}`, Appendix C.4)**:
when `u_σ ≡ 0` (no scale error), no moment assumption on `ε_P` is needed; the squared score
approximation error is bounded by `8 * C_ρ ^ 2 * Real.exp (18 * C_ρ * C_m ^ 2) * A_m`. -/
theorem estResidualScore_approx_sq_le_locationOnly {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m : 𝒵 → ℝ} {C_ρ C_m : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hum : Measurable u_m) (hCm : ∀ z, |u_m z| ≤ C_m) :
    let μ_e := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    let A_m := ∫ z, u_m z ^ 2 ∂μZ
    Integrable (fun t ↦
        (univariateScore p_e t - estResidualScore μZ p_e u_m (fun _ ↦ 0) t) ^ 2) μ_e ∧
      ∫ t, (univariateScore p_e t - estResidualScore μZ p_e u_m (fun _ ↦ 0) t) ^ 2 ∂μ_e ≤
        8 * C_ρ ^ 2 * Real.exp (18 * C_ρ * C_m ^ 2) * A_m := by
  intro μ_e A_m
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  obtain ⟨z₀⟩ := nonempty_of_isProb μZ
  have hCm0 : 0 ≤ C_m := (abs_nonneg _).trans (hCm z₀)
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_ls hpos hint
  set ρ_e := univariateScore p_e
  set ρ_hat := estResidualScore μZ p_e u_m (fun _ ↦ 0)
  have hρ_cont : Continuous ρ_e := continuous_univariateScore hp hp' hpos
  have hρhat_cont : Continuous ρ_hat :=
    (differentiable_estResidualScore_of_lipschitz hp hp' hpos hint hCρ hum measurable_const
      (fun _ ↦ by simp) zero_lt_one).continuous
  have hAm0 : 0 ≤ A_m := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt (t : ℝ) : (ρ_e t - ρ_hat t) ^ 2 ≤
      4 * C_ρ ^ 2 * A_m * Real.exp (2 * C_ρ * C_m ^ 2) *
        (Real.exp (4 * C_m * ρ_e t) + Real.exp (-(4 * C_m) * ρ_e t)) := by
    have hbase := pointwise_score_sub_estResidualScore_sq_le (μZ := μZ) (u_σ := fun _ ↦ 0)
      (C_σ := 0) hp hp' hpos hint hCρ hum measurable_const hCm (fun _ ↦ by simp) zero_lt_one t
    simp only [zero_pow two_ne_zero, integral_zero, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, div_one, one_pow, one_mul, mul_one] at hbase
    have habs_exp : Real.exp (4 * C_m * |ρ_e t|) ≤
        Real.exp (4 * C_m * ρ_e t) + Real.exp (-(4 * C_m) * ρ_e t) := by
      rcases le_total 0 (ρ_e t) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(4 * C_m) * ρ_e t)]
      · rw [abs_of_nonpos h, show 4 * C_m * -ρ_e t = -(4 * C_m) * ρ_e t by ring]
        linarith [Real.exp_pos (4 * C_m * ρ_e t)]
    refine hbase.trans ?_
    rw [Real.exp_add]
    have hfac : 0 ≤ 4 * C_ρ ^ 2 * A_m * Real.exp (2 * C_ρ * C_m ^ 2) := by positivity
    change 4 * C_ρ ^ 2 * A_m * (Real.exp (4 * C_m * |ρ_e t|) * Real.exp (2 * C_ρ * C_m ^ 2)) ≤ _
    calc 4 * C_ρ ^ 2 * A_m * (Real.exp (4 * C_m * |ρ_e t|) * Real.exp (2 * C_ρ * C_m ^ 2))
        = (4 * C_ρ ^ 2 * A_m * Real.exp (2 * C_ρ * C_m ^ 2)) * Real.exp (4 * C_m * |ρ_e t|) := by
          ring
      _ ≤ (4 * C_ρ ^ 2 * A_m * Real.exp (2 * C_ρ * C_m ^ 2)) *
            (Real.exp (4 * C_m * ρ_e t) + Real.exp (-(4 * C_m) * ρ_e t)) :=
          mul_le_mul_of_nonneg_left habs_exp hfac
  have hsub_ρ := hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hCρ
  have hi_pos : Integrable (fun t ↦ Real.exp (4 * C_m * ρ_e t)) μ_e :=
    hsub_ρ.integrable_exp_mul (4 * C_m)
  have hi_neg : Integrable (fun t ↦ Real.exp (-(4 * C_m) * ρ_e t)) μ_e :=
    hsub_ρ.integrable_exp_mul (-(4 * C_m))
  have hmgf_pos : ∫ t, Real.exp (4 * C_m * ρ_e t) ∂μ_e ≤ Real.exp (16 * C_ρ * C_m ^ 2) := by
    refine (hsub_ρ.mgf_le (4 * C_m)).trans_eq ?_
    change Real.exp ((2 * C_ρ) * (4 * C_m) ^ 2 / 2) = _
    congr 1; ring
  have hmgf_neg : ∫ t, Real.exp (-(4 * C_m) * ρ_e t) ∂μ_e ≤ Real.exp (16 * C_ρ * C_m ^ 2) := by
    refine (hsub_ρ.mgf_le (-(4 * C_m))).trans_eq ?_
    change Real.exp ((2 * C_ρ) * (-(4 * C_m)) ^ 2 / 2) = _
    congr 1; ring
  have hmaj_int : Integrable (fun t ↦ 4 * C_ρ ^ 2 * A_m * Real.exp (2 * C_ρ * C_m ^ 2) *
      (Real.exp (4 * C_m * ρ_e t) + Real.exp (-(4 * C_m) * ρ_e t))) μ_e :=
    (hi_pos.add hi_neg).const_mul _
  have hlhs_int : Integrable (fun t ↦ (ρ_e t - ρ_hat t) ^ 2) μ_e :=
    hmaj_int.mono' ((hρ_cont.sub hρhat_cont).pow 2).aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ t, (ρ_e t - ρ_hat t) ^ 2 ∂μ_e
      ≤ ∫ t, 4 * C_ρ ^ 2 * A_m * Real.exp (2 * C_ρ * C_m ^ 2) *
          (Real.exp (4 * C_m * ρ_e t) + Real.exp (-(4 * C_m) * ρ_e t)) ∂μ_e :=
        integral_mono hlhs_int hmaj_int hpt
    _ = 4 * C_ρ ^ 2 * A_m * Real.exp (2 * C_ρ * C_m ^ 2) *
          ((∫ t, Real.exp (4 * C_m * ρ_e t) ∂μ_e) +
            ∫ t, Real.exp (-(4 * C_m) * ρ_e t) ∂μ_e) := by
        rw [integral_const_mul, integral_add hi_pos hi_neg]
    _ ≤ 4 * C_ρ ^ 2 * A_m * Real.exp (2 * C_ρ * C_m ^ 2) *
          (Real.exp (16 * C_ρ * C_m ^ 2) + Real.exp (16 * C_ρ * C_m ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hmgf_pos hmgf_neg) (by positivity)
    _ = 8 * C_ρ ^ 2 * Real.exp (18 * C_ρ * C_m ^ 2) * A_m := by
        have hexp : Real.exp (2 * C_ρ * C_m ^ 2) * Real.exp (16 * C_ρ * C_m ^ 2) =
            Real.exp (18 * C_ρ * C_m ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        rw [← hexp]; ring

/-- **Location-Only Estimated-Residual Score Shift Bound
(`\label{lem:estimatedresidual_locationonly}`, Appendix C.5, sharp `C * A_m` bound)**:
when `u_σ ≡ 0`, no moment assumption on `ε_P` is needed; the squared shift error is bounded by the
exact paper constant `(147 * C_ρ ^ 2 + 768 * C_ρ ^ 4 * C_m ^ 4) * A_m`. -/
theorem estResidualScore_shift_sq_le_locationOnly {𝒵 : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {p_e : ℝ → ℝ} {u_m : 𝒵 → ℝ} {C_ρ C_m : ℝ}
    (hp : Differentiable ℝ p_e) (hp' : Differentiable ℝ (deriv p_e))
    (hpos : ∀ x, 0 < p_e x) (hint : ∫ x, p_e x = 1)
    (hCρ : ∀ x, |deriv (univariateScore p_e) x| ≤ C_ρ)
    (hum : Measurable u_m) (hCm : ∀ z, |u_m z| ≤ C_m) :
    let μ_e := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    let ρ_hat := estResidualScore μZ p_e u_m (fun _ ↦ 0)
    let A_m := ∫ z, u_m z ^ 2 ∂μZ
    Integrable (fun ez : ℝ × 𝒵 ↦ (ρ_hat ez.1 - ρ_hat (ez.1 - u_m ez.2)) ^ 2) (μ_e.prod μZ) ∧
      ∫ ez : ℝ × 𝒵, (ρ_hat ez.1 - ρ_hat (ez.1 - u_m ez.2)) ^ 2 ∂(μ_e.prod μZ) ≤
        (147 * C_ρ ^ 2 + 768 * C_ρ ^ 4 * C_m ^ 4) * A_m := by
  intro μ_e ρ_hat A_m
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  obtain ⟨z₀⟩ := nonempty_of_isProb μZ
  have hCm0 : 0 ≤ C_m := (abs_nonneg _).trans (hCm z₀)
  have hp_meas : Measurable p_e := hp.continuous.measurable
  have _ : IsProbabilityMeasure μ_e := isProbabilityMeasure_withDensity_ls hpos hint
  set ρ_e := univariateScore p_e
  have hρ_cont : Continuous ρ_e := continuous_univariateScore hp hp' hpos
  have hρhat_diff : Differentiable ℝ ρ_hat :=
    differentiable_estResidualScore_of_lipschitz hp hp' hpos hint hCρ hum measurable_const
      (fun _ ↦ by simp) zero_lt_one
  set G : ℝ → ℝ := fun e ↦ 3 * C_ρ ^ 2 + 48 * ρ_e e ^ 4 + 768 * C_ρ ^ 4 * C_m ^ 4
  have hpt (e : ℝ) (z : 𝒵) : (ρ_hat e - ρ_hat (e - u_m z)) ^ 2 ≤ G e * u_m z ^ 2 := by
    have hderiv_seg (s : ℝ) (hs : s ∈ Set.uIcc e (e - u_m z)) :
        |deriv ρ_hat s| ≤ C_ρ + 4 * ρ_e e ^ 2 + 16 * C_ρ ^ 2 * C_m ^ 2 := by
      have hs_dist : |s - e| ≤ C_m := by
        have h1 : |s - e| ≤ |e - (e - u_m z)| := by
          rcases le_total e (e - u_m z) with hle | hge
          · rw [Set.uIcc_of_le hle] at hs
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hs.2]
          · rw [Set.uIcc_of_ge hge] at hs
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonneg (sub_nonneg.mpr hge)]
            linarith [hs.1]
        simpa [sub_sub_cancel] using h1.trans (by simpa [sub_sub_cancel] using hCm z)
      have hρs : |ρ_e s| ≤ |ρ_e e| + C_ρ * C_m := by
        have htri : |ρ_e s| ≤ |ρ_e s - ρ_e e| + |ρ_e e| := by
          simpa using abs_add_le (ρ_e s - ρ_e e) (ρ_e e)
        have hlip : |ρ_e s - ρ_e e| ≤ C_ρ * |s - e| :=
          abs_univariateScore_sub_le hp hp' hpos hCρ s e
        have hmul := mul_le_mul_of_nonneg_left hs_dist hCρ_pos.le
        linarith
      have hbase := abs_deriv_estResidualScore_le (μZ := μZ) (u_σ := fun _ ↦ 0) (C_σ := 0)
        hp hp' hpos hint hCρ hum measurable_const hCm (fun _ ↦ by simp) zero_lt_one s
      simp only [add_zero, one_pow, one_mul, mul_zero, zero_mul] at hbase
      have hsq : (|ρ_e s| + C_ρ * C_m) ^ 2 ≤ 2 * ρ_e e ^ 2 + 8 * C_ρ ^ 2 * C_m ^ 2 := by
        have h1 : (|ρ_e s| + C_ρ * C_m) ^ 2 ≤ (|ρ_e e| + 2 * C_ρ * C_m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h2 : (|ρ_e e| + 2 * C_ρ * C_m) ^ 2 ≤ 2 * ρ_e e ^ 2 + 8 * C_ρ ^ 2 * C_m ^ 2 := by
          nlinarith [sq_nonneg (|ρ_e e| - 2 * C_ρ * C_m), sq_abs (ρ_e e)]
        linarith
      linarith
    have hmvt := abs_sub_le_of_abs_deriv_le_on_uIcc hρhat_diff hderiv_seg
    rw [show e - (e - u_m z) = u_m z by ring] at hmvt
    have hsq3 : (C_ρ + 4 * ρ_e e ^ 2 + 16 * C_ρ ^ 2 * C_m ^ 2) ^ 2 ≤ G e := by
      have h3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      refine (h3 C_ρ (4 * ρ_e e ^ 2) (16 * C_ρ ^ 2 * C_m ^ 2)).trans_eq ?_
      dsimp only [G]; ring
    calc (ρ_hat e - ρ_hat (e - u_m z)) ^ 2 = |ρ_hat e - ρ_hat (e - u_m z)| ^ 2 := (sq_abs _).symm
      _ ≤ ((C_ρ + 4 * ρ_e e ^ 2 + 16 * C_ρ ^ 2 * C_m ^ 2) * |u_m z|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hmvt 2
      _ = (C_ρ + 4 * ρ_e e ^ 2 + 16 * C_ρ ^ 2 * C_m ^ 2) ^ 2 * u_m z ^ 2 := by
          rw [mul_pow, sq_abs]
      _ ≤ G e * u_m z ^ 2 := mul_le_mul_of_nonneg_right hsq3 (sq_nonneg _)
  have hρ4_int : Integrable (fun e : ℝ ↦ ρ_e e ^ 4) μ_e := by
    rw [integrable_withDensity_ls_iff hp_meas hpos, show (4 : ℕ) = 2 * 2 by rfl]
    exact integrable_univariateScore_pow_two_mul_mul hp hp' hpos hint hCρ 2
  have hρ4_le : ∫ e, ρ_e e ^ 4 ∂μ_e ≤ 3 * C_ρ ^ 2 := by
    rw [integral_withDensity_ls_eq hp_meas hpos]
    have h0 := integral_univariateScore_pow_two_mul_mul_le hp hp' hpos hint hCρ 2
    have hdf : (((2 * 2 - 1)‼ : ℕ) : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    rw [show (4 : ℕ) = 2 * 2 by rfl]
    simpa only [hdf, mul_comm] using h0
  have hG_int : Integrable G μ_e :=
    ((integrable_const _).add (hρ4_int.const_mul 48)).add (integrable_const _)
  have hG_le : ∫ e, G e ∂μ_e ≤ 147 * C_ρ ^ 2 + 768 * C_ρ ^ 4 * C_m ^ 4 := by
    have h1 : Integrable (fun _ : ℝ ↦ 3 * C_ρ ^ 2) μ_e := integrable_const _
    have h2 : Integrable (fun e : ℝ ↦ 48 * ρ_e e ^ 4) μ_e := hρ4_int.const_mul 48
    have h3 : Integrable (fun _ : ℝ ↦ 768 * C_ρ ^ 4 * C_m ^ 4) μ_e := integrable_const _
    have h12 : Integrable (fun e : ℝ ↦ 3 * C_ρ ^ 2 + 48 * ρ_e e ^ 4) μ_e := h1.add h2
    dsimp only [G]
    rw [integral_add h12 h3, integral_add h1 h2]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_const_mul]
    linarith
  have hum_sq_int : Integrable (fun z ↦ u_m z ^ 2) μZ :=
    Integrable.of_bound (hum.pow_const 2).aestronglyMeasurable (C_m ^ 2) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCm z) 2)
  have hmaj_int : Integrable (fun ez : ℝ × 𝒵 ↦ G ez.1 * u_m ez.2 ^ 2) (μ_e.prod μZ) :=
    hG_int.mul_prod hum_sq_int
  have hlhs_meas : Measurable (fun ez : ℝ × 𝒵 ↦ (ρ_hat ez.1 - ρ_hat (ez.1 - u_m ez.2)) ^ 2) :=
    ((hρhat_diff.continuous.measurable.comp measurable_fst).sub
      (hρhat_diff.continuous.measurable.comp (measurable_fst.sub (hum.comp measurable_snd)))
      ).pow_const 2
  have hlhs_int : Integrable (fun ez : ℝ × 𝒵 ↦
      (ρ_hat ez.1 - ρ_hat (ez.1 - u_m ez.2)) ^ 2) (μ_e.prod μZ) :=
    hmaj_int.mono' hlhs_meas.aestronglyMeasurable (.of_forall fun ez ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ez.1 ez.2)
  refine ⟨hlhs_int, ?_⟩
  have hAm0 : 0 ≤ A_m := integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ ez : ℝ × 𝒵, (ρ_hat ez.1 - ρ_hat (ez.1 - u_m ez.2)) ^ 2 ∂(μ_e.prod μZ)
      ≤ ∫ ez : ℝ × 𝒵, G ez.1 * u_m ez.2 ^ 2 ∂(μ_e.prod μZ) :=
        integral_mono hlhs_int hmaj_int fun ez ↦ hpt ez.1 ez.2
    _ = (∫ e, G e ∂μ_e) * A_m := integral_prod_mul G (fun z ↦ u_m z ^ 2)
    _ ≤ (147 * C_ρ ^ 2 + 768 * C_ρ ^ 4 * C_m ^ 4) * A_m :=
        mul_le_mul_of_nonneg_right hG_le hAm0

end LocationOnly

end Papers.arxiv_2308_09207
