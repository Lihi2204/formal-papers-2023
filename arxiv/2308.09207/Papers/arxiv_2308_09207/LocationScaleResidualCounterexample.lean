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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexample to Unguarded `C_σ = 1` in Lemma `lem:estimatedresidual`

Compiling Gaussian counterexample demonstrating the sharpness of the `C_σ < 1` requirement in
Lemma `\label{lem:estimatedresidual}` (Appendix C.3) of Harvey Klyne and Rajen D. Shah,
*Average partial effect estimation using double machine learning*
(`main_aos.tex`).

## Main declarations

- `exists_not_est_residual_shift_approx_of_cSigma_eq_one`: for standard Gaussian noise
  `p_e = gaussianPDFReal 0 1` (`C_ρ = 1`, `C_m = 0`, `C_σ = 1`, eighth moment `≤ 2^8`), there
  exists no constant `C` bounding `E[(ρ_{\hat ε}(ε) - ρ_{\hat ε}(\hat ε))² | D^{(n)}]` by
  `C * (A_m + A_σ)` uniformly over perturbations satisfying `|u_m| ≤ 0`, `|u_σ| ≤ 1`, and
  `1 + u_σ > 0` everywhere.

## Source correspondence

- `main_aos.tex`:
  - Appendix C.3 (`\label{lem:estimatedresidual}`, lines 2068–2141):
    `exists_not_est_residual_shift_approx_of_cSigma_eq_one`.

## Formalization Notes

- In `\label{lem:estimatedresidual}`, the unguarded hypothesis `|u_σ(z)| ≤ C_σ` (without requiring
  `C_σ < 1`) permits `1 + u_σ(z) = M⁻¹` arbitrarily close to `0`, causing the shift error
  `E[(ρ_{\hat ε}(ε) - ρ_{\hat ε}(\hat ε))² | D^{(n)}]` to exceed any constant multiple of
  `A_m + A_σ`. This module certifies the counterexample at `C_σ = 1`; the repaired theorem under
  `C_σ < 1` is proved in `LocationScaleResidualLemmas.lean`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

private lemma integrable_of_integral_eq_one_ce {p : ℝ → ℝ} (hint : ∫ x, p x = 1) :
    Integrable p volume := by
  by_contra h
  rw [integral_undef h] at hint
  exact zero_ne_one hint

private lemma integrable_withDensity_ce_iff {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) {f : ℝ → ℝ} :
    Integrable f (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) ↔
      Integrable (fun x ↦ f x * p x) volume := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]

private lemma integral_withDensity_ce_eq {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) (f : ℝ → ℝ) :
    ∫ x, f x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) = ∫ x, f x * p x := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm])

/-- **Counterexample to unguarded `C_σ = 1` in `\label{lem:estimatedresidual}`**:
for standard Gaussian noise `p_e = gaussianPDFReal 0 1` (`C_ρ = 1`, `C_m = 0`, `C_σ = 1`,
`(∫ t^8 dμ_e)^(1/8) ≤ 2`), there exists NO constant `C` bounding
`E[(ρ_{\hat ε}(ε) - ρ_{\hat ε}(\hat ε))² | D^{(n)}]` by `C * (A_m + A_σ)` uniformly over
perturbations satisfying `|u_m| ≤ 0`, `|u_σ| ≤ 1`, and even `1 + u_σ > 0` everywhere. -/
theorem exists_not_est_residual_shift_approx_of_cSigma_eq_one :
    let p_e : ℝ → ℝ := gaussianPDFReal 0 1
    let μ_e : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p_e x))
    Differentiable ℝ p_e ∧ Differentiable ℝ (deriv p_e) ∧ (∀ x, 0 < p_e x) ∧
    (∫ x, p_e x = 1) ∧ (∀ x, |deriv (univariateScore p_e) x| ≤ 1) ∧
    Integrable (fun t : ℝ ↦ t ^ 8) μ_e ∧ (∫ t : ℝ, t ^ 8 ∂μ_e ≤ (2 : ℝ) ^ 8) ∧
    ∀ C : ℝ, ∃ (μZ : Measure Bool) (_ : IsProbabilityMeasure μZ) (u_m u_σ : Bool → ℝ),
      Measurable u_m ∧ Measurable u_σ ∧
      (∀ z, |u_m z| ≤ 0) ∧ (∀ z, |u_σ z| ≤ 1) ∧ (∀ z, 0 < 1 + u_σ z) ∧
      C * ((∫ z, u_m z ^ 2 ∂μZ) + ∫ z, u_σ z ^ 2 ∂μZ) <
        ∫ ez : ℝ × Bool,
          (estResidualScore μZ p_e u_m u_σ ez.1 -
            estResidualScore μZ p_e u_m u_σ ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2
          ∂(μ_e.prod μZ) := by
  intro p_e μ_e
  have hhp := exists_nontrivial_lipschitz_univariateScore_witness
  have hμe_eq : μ_e = gaussianReal 0 1 := by
    dsimp only [μ_e, p_e]
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    rfl
  have he8_int : Integrable (fun t : ℝ ↦ t ^ 8) μ_e := by
    rw [hμe_eq]
    have h0 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 8 (by simp)).integrable_norm_pow
      (by norm_num : (8 : ℕ) ≠ 0)
    refine h0.congr (.of_forall fun t ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs]
  have he8_le : ∫ t : ℝ, t ^ 8 ∂μ_e ≤ (2 : ℝ) ^ 8 := by
    rw [hμe_eq]
    have h0 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (m := 0) (v := 1) 4
    simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h0
    rw [show (8 : ℕ) = 2 * 4 by rfl, h0]
    norm_num [Nat.doubleFactorial]
  refine ⟨hhp.1, hhp.2.1, hhp.2.2.1, hhp.2.2.2.1, hhp.2.2.2.2.2.1, he8_int, he8_le, ?_⟩
  intro C
  set M : ℝ := max 8 (Real.sqrt (640 * max C 0 + 640) + 1)
  have hM_ge8 : 8 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hM_sq_gt : 640 * max C 0 < M ^ 2 := by
    have hmax : Real.sqrt (640 * max C 0 + 640) + 1 ≤ M := le_max_right _ _
    have h1 : Real.sqrt (640 * max C 0 + 640) < M := by linarith
    have h2 : 640 * max C 0 + 640 < M ^ 2 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ 640 * max C 0 + 640)
      nlinarith [Real.sqrt_nonneg (640 * max C 0 + 640)]
    linarith
  set η : ℝ := Real.exp (-(M ^ 2))
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt_half : η < 1 / 2 := by
    have h1 : 2 < Real.exp (M ^ 2) := by
      have h2 := Real.add_one_le_exp (M ^ 2)
      nlinarith
    dsimp [η]; rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  let μZ : Measure Bool :=
    ENNReal.ofReal (1 - η) • Measure.dirac false + ENNReal.ofReal η • Measure.dirac true
  have hμZ_prob : IsProbabilityMeasure μZ := by
    refine ⟨?_⟩
    simp only [μZ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
      indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by linarith : 0 ≤ 1 - η) hη_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  let u_m : Bool → ℝ := fun _ ↦ 0
  let u_σ : Bool → ℝ := fun b ↦ if b then -1 + M⁻¹ else 0
  refine ⟨μZ, hμZ_prob, u_m, u_σ, measurable_const, measurable_of_finite _,
    fun _ ↦ by simp [u_m], fun z ↦ ?_, fun z ↦ ?_, ?_⟩
  · cases z
    · simp [u_σ]
    · simp only [u_σ, ↓reduceIte]
      have hMinv : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [abs_le]; constructor <;> linarith [inv_pos.mpr hM_pos]
  · cases z
    · simp [u_σ]
    · simp only [u_σ, ↓reduceIte, add_neg_cancel_left]; exact inv_pos.mpr hM_pos
  -- Compute A_m and A_σ
  have hint_bool (g : Bool → ℝ) : ∫ z, g z ∂μZ = (1 - η) * g false + η * g true := by
    have hi1 : Integrable g (ENNReal.ofReal (1 - η) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable g (ENNReal.ofReal η • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    dsimp only [μZ]
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal hη_pos.le, smul_eq_mul, smul_eq_mul]
  have hAm_eq : ∫ z, u_m z ^ 2 ∂μZ = 0 := by simp [u_m]
  have hAσ_le : ∫ z, u_σ z ^ 2 ∂μZ ≤ η := by
    rw [hint_bool]
    simp only [u_σ, Bool.false_eq_true, ↓reduceIte, zero_pow two_ne_zero, mul_zero, zero_add]
    have h1 : (-1 + M⁻¹) ^ 2 ≤ 1 := by
      have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
      have hMinv_le : M⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (by linarith)).le
      nlinarith
    nlinarith
  -- Compute explicit density and score `ρ_hat = estResidualScore μZ p_e u_m u_σ`
  have hp_bdd : ∀ x, |p_e x| ≤ 2 * Real.sqrt (2 * 1) := fun x ↦ by
    rw [abs_of_pos (hhp.2.2.1 x)]
    exact le_two_mul_sqrt_two_mul_of_abs_deriv_univariateScore_le hhp.1 hhp.2.1 hhp.2.2.1
      hhp.2.2.2.1 hhp.2.2.2.2.2.1 x
  have hp'_bdd : ∀ x, |deriv p_e x| ≤ 4 * 1 :=
    abs_deriv_le_of_abs_deriv_univariateScore_le hhp.1 hhp.2.1 hhp.2.2.1
      hhp.2.2.2.1 hhp.2.2.2.2.2.1
  have huσ_bdd : ∀ z, |u_σ z| ≤ 1 := fun z ↦ by
    cases z
    · simp [u_σ]
    · simp only [u_σ, ↓reduceIte]
      have hMinv : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [abs_le]; constructor <;> linarith [inv_pos.mpr hM_pos]
  have hderiv_pe (x : ℝ) : deriv (gaussianPDFReal 0 1) x = -x * gaussianPDFReal 0 1 x := by
    have h1 := univariateScore_gaussianPDFReal_zero_one x
    rw [univariateScore_apply, div_eq_iff (hhp.2.2.1 x).ne'] at h1
    exact h1
  set ρ_hat := estResidualScore μZ p_e u_m u_σ
  have hρhat_formula (s : ℝ) : ρ_hat s =
      -((1 - η) * s * p_e s + η * M⁻¹ ^ 3 * s * p_e (M⁻¹ * s)) /
        ((1 - η) * p_e s + η * M⁻¹ * p_e (M⁻¹ * s)) := by
    dsimp only [ρ_hat]
    rw [estResidualScore_eq_div hhp.1 hp_bdd hp'_bdd measurable_const (measurable_of_finite _)
      huσ_bdd s, hint_bool, hint_bool]
    simp only [u_σ, Bool.false_eq_true, ↓reduceIte, add_zero, one_mul, one_pow,
      add_neg_cancel_left, hderiv_pe]
    dsimp only [p_e]; congr 1 <;> ring
  have hM3 : M⁻¹ ^ 3 ≤ M⁻¹ := by
    have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
    have hMinv_le : M⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (by linarith)).le
    have hM2 : M⁻¹ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg M⁻¹]
  -- Bound `ρ_hat(t) ≥ -1` and `ρ_hat(M * t) ≤ -M / 4` on `[1/2, 1]`
  have hρhat_ge (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : -1 ≤ ρ_hat t := by
    rw [hρhat_formula t]
    have hden_pos : 0 < (1 - η) * p_e t + η * M⁻¹ * p_e (M⁻¹ * t) := by
      have h1 : 0 < (1 - η) * p_e t := mul_pos (by linarith) (hhp.2.2.1 t)
      have h2 : 0 < η * M⁻¹ * p_e (M⁻¹ * t) :=
        mul_pos (mul_pos hη_pos (inv_pos.mpr hM_pos)) (hhp.2.2.1 _)
      linarith
    rw [le_div_iff₀ hden_pos]
    have h1 : (1 - η) * t * p_e t ≤ (1 - η) * p_e t :=
      mul_le_mul_of_nonneg_right (by nlinarith : (1 - η) * t ≤ 1 - η) (hhp.2.2.1 t).le
    have h2 : η * M⁻¹ ^ 3 * t * p_e (M⁻¹ * t) ≤ η * M⁻¹ * p_e (M⁻¹ * t) := by
      have h2a : η * M⁻¹ ^ 3 * t ≤ η * M⁻¹ :=
        calc η * M⁻¹ ^ 3 * t ≤ η * M⁻¹ ^ 3 * 1 :=
              mul_le_mul_of_nonneg_left ht1 (by positivity)
          _ = η * M⁻¹ ^ 3 := mul_one _
          _ ≤ η * M⁻¹ := mul_le_mul_of_nonneg_left hM3 hη_pos.le
      exact mul_le_mul_of_nonneg_right h2a (hhp.2.2.1 _).le
    linarith
  have hρhat_Mt_le (t : ℝ) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 1) : ρ_hat (M * t) ≤ -(M / 4) := by
    rw [hρhat_formula (M * t)]
    have hMt_eq : M⁻¹ * (M * t) = t := by field_simp [hM_pos.ne']
    rw [hMt_eq]
    have hden_pos : 0 < (1 - η) * p_e (M * t) + η * M⁻¹ * p_e t := by
      have h1 : 0 < (1 - η) * p_e (M * t) := mul_pos (by linarith) (hhp.2.2.1 _)
      have h2 : 0 < η * M⁻¹ * p_e t :=
        mul_pos (mul_pos hη_pos (inv_pos.mpr hM_pos)) (hhp.2.2.1 _)
      linarith
    have hdom : η * M⁻¹ * p_e t ≤ (1 - η) * p_e (M * t) := by
      have hpe_t : p_e t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
        dsimp only [p_e]; rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero, inv_eq_one_div]
        have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)
            ≤ (1 / Real.sqrt (2 * Real.pi)) * 1 :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 1 / Real.sqrt (2 * Real.pi) := mul_one _
      have hpe_Mt : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2 / 2)) ≤ p_e (M * t) := by
        dsimp only [p_e]; rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero, inv_eq_one_div]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have ht2 : t ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg M]
      have hη_exp : η * M⁻¹ ≤ (1 - η) * Real.exp (-(M ^ 2 / 2)) := by
        have h1 : 2 ≤ Real.exp (M ^ 2 / 2) := by
          have := Real.add_one_le_exp (M ^ 2 / 2); nlinarith
        have hMinv : M⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (by linarith)).le
        have hmul : η = Real.exp (-(M ^ 2 / 2)) * Real.exp (-(M ^ 2 / 2)) := by
          dsimp [η]; rw [← Real.exp_add]; congr 1; ring
        have hhalf : Real.exp (-(M ^ 2 / 2)) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
        nlinarith [Real.exp_pos (-(M ^ 2 / 2)), hη_lt_half]
      calc η * M⁻¹ * p_e t
          ≤ η * M⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ :=
            mul_le_mul_of_nonneg_left hpe_t (by positivity)
        _ ≤ ((1 - η) * Real.exp (-(M ^ 2 / 2))) * (Real.sqrt (2 * Real.pi))⁻¹ :=
            mul_le_mul_of_nonneg_right hη_exp (by positivity)
        _ = (1 - η) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2 / 2))) := by ring
        _ ≤ (1 - η) * p_e (M * t) := mul_le_mul_of_nonneg_left hpe_Mt (by linarith)
    rw [div_le_iff₀ hden_pos]
    have hterm2 : 0 ≤ η * M⁻¹ ^ 3 * (M * t) * p_e t := by
      have := (hhp.2.2.1 t).le; positivity
    have hMT : M / 2 ≤ M * t := by nlinarith
    nlinarith [mul_pos (show 0 < 1 - η by linarith) (hhp.2.2.1 (M * t))]
  -- Integrate over `μ_e.prod μZ` (expanding the finite `μZ` sum via `integral_prod`)
  have hρhat_diff : Differentiable ℝ ρ_hat := by
    have hp''_bdd : ∀ x, |deriv (deriv p_e) x| ≤ 5 * 1 * (2 * Real.sqrt (2 * 1)) :=
      abs_deriv_deriv_le_of_abs_deriv_univariateScore_le hhp.1 hhp.2.1 hhp.2.2.1
        hhp.2.2.2.1 hhp.2.2.2.2.2.1
    have hden_pos (s : ℝ) : 0 < estResidualDensity μZ p_e u_m u_σ s := by
      refine estResidualDensity_pos hhp.1.continuous.measurable hhp.2.2.1
        (fun x ↦ (le_abs_self _).trans (hp_bdd x)) measurable_const (measurable_of_finite _)
        (fun z ↦ ?_) (.of_finite) s
      cases z
      · simp [u_σ]
      · simp only [u_σ, ↓reduceIte, add_neg_cancel_left]; exact inv_pos.mpr hM_pos
    dsimp only [ρ_hat]; rw [estResidualScore_def]
    exact differentiable_univariateScore
      (differentiable_estResidualDensity hhp.1 hp_bdd hp'_bdd measurable_const
        (measurable_of_finite _) huσ_bdd)
      (differentiable_deriv_estResidualDensity hhp.1 hhp.2.1 hp_bdd hp'_bdd hp''_bdd
        measurable_const (measurable_of_finite _) huσ_bdd)
      hden_pos
  have hρhat_lin_bound (s : ℝ) : |ρ_hat s| ≤ |s| := by
    rw [hρhat_formula s]
    have hden_pos : 0 < (1 - η) * p_e s + η * M⁻¹ * p_e (M⁻¹ * s) := by
      have h1 : 0 < (1 - η) * p_e s := mul_pos (by linarith) (hhp.2.2.1 s)
      have h2 : 0 < η * M⁻¹ * p_e (M⁻¹ * s) :=
        mul_pos (mul_pos hη_pos (inv_pos.mpr hM_pos)) (hhp.2.2.1 _)
      linarith
    rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have h1 : (1 - η) * s * p_e s + η * M⁻¹ ^ 3 * s * p_e (M⁻¹ * s) =
        s * ((1 - η) * p_e s + η * M⁻¹ ^ 3 * p_e (M⁻¹ * s)) := by ring
    have hfac_pos : 0 < (1 - η) * p_e s + η * M⁻¹ ^ 3 * p_e (M⁻¹ * s) := by
      have ha : 0 < (1 - η) * p_e s := mul_pos (by linarith) (hhp.2.2.1 s)
      have hb : 0 < η * M⁻¹ ^ 3 * p_e (M⁻¹ * s) :=
        mul_pos (mul_pos hη_pos (pow_pos (inv_pos.mpr hM_pos) 3)) (hhp.2.2.1 (M⁻¹ * s))
      linarith
    rw [h1, abs_mul, abs_of_pos hfac_pos]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
    have hle : η * M⁻¹ ^ 3 * p_e (M⁻¹ * s) ≤ η * M⁻¹ * p_e (M⁻¹ * s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM3 hη_pos.le) (hhp.2.2.1 _).le
    linarith
  have hsq_int_true : Integrable (fun e : ℝ ↦ (ρ_hat e - ρ_hat (M * e)) ^ 2) μ_e := by
    have he2_int : Integrable (fun e : ℝ ↦ e ^ 2) μ_e := by
      rw [hμe_eq]
      exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
    refine (he2_int.const_mul ((1 + M) ^ 2)).mono'
      (((hρhat_diff.continuous.sub (hρhat_diff.continuous.comp
        (continuous_const.mul continuous_id))).pow 2).aestronglyMeasurable)
      (.of_forall fun e ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |ρ_hat e - ρ_hat (M * e)| ≤ (1 + M) * |e| := by
      calc |ρ_hat e - ρ_hat (M * e)| ≤ |ρ_hat e| + |ρ_hat (M * e)| := abs_sub _ _
        _ ≤ |e| + |M * e| := add_le_add (hρhat_lin_bound e) (hρhat_lin_bound (M * e))
        _ = (1 + M) * |e| := by rw [abs_mul, abs_of_pos hM_pos]; ring
    calc |ρ_hat e - ρ_hat (M * e)| ^ 2 ≤ ((1 + M) * |e|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (1 + M) ^ 2 * e ^ 2 := by rw [mul_pow, sq_abs]
  have hprod_int : Integrable (fun ez : ℝ × Bool ↦
      (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2) (μ_e.prod μZ) := by
    have h1 : Integrable (fun ez : ℝ × Bool ↦ (ρ_hat ez.1 - ρ_hat (M * ez.1)) ^ 2 *
        (if ez.2 then (1 : ℝ) else 0)) (μ_e.prod μZ) :=
      hsq_int_true.mul_prod
        (Integrable.of_finite (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) (μ := μZ))
    refine h1.congr (.of_forall fun ez ↦ ?_)
    cases h : ez.2 with
    | false => simp [u_m, u_σ, h]
    | true =>
        simp only [u_m, u_σ, h, sub_zero, ↓reduceIte, add_neg_cancel_left, div_inv_eq_mul,
          mul_one]
        rw [mul_comm ez.1 M]
  have hprod_eq : ∫ ez : ℝ × Bool,
        (ρ_hat ez.1 - ρ_hat ((ez.1 - u_m ez.2) / (1 + u_σ ez.2))) ^ 2 ∂(μ_e.prod μZ) =
      η * ∫ e, (ρ_hat e - ρ_hat (M * e)) ^ 2 ∂μ_e := by
    rw [integral_prod _ hprod_int]
    have hinner (e : ℝ) : ∫ z, (ρ_hat e - ρ_hat ((e - u_m z) / (1 + u_σ z))) ^ 2 ∂μZ =
        η * (ρ_hat e - ρ_hat (M * e)) ^ 2 := by
      rw [hint_bool]
      simp only [u_m, u_σ, Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero, div_one, sub_self,
        zero_pow two_ne_zero, mul_zero, zero_add, add_neg_cancel_left, div_inv_eq_mul]
      rw [mul_comm e M]
    simp_rw [hinner, integral_const_mul]
  -- Lower bound `∫ e, (ρ_hat e - ρ_hat (M * e)) ^ 2 ∂μ_e ≥ M^2 / 640`
  have hlow : M ^ 2 / 640 ≤ ∫ e, (ρ_hat e - ρ_hat (M * e)) ^ 2 ∂μ_e := by
    have hset : ∫ e in Icc (1 / 2 : ℝ) 1, (M ^ 2 / 64) * p_e e ≤
        ∫ e, (ρ_hat e - ρ_hat (M * e)) ^ 2 * p_e e := by
      have hint_full : Integrable (fun e ↦ (ρ_hat e - ρ_hat (M * e)) ^ 2 * p_e e) volume :=
        (integrable_withDensity_ce_iff hhp.1.continuous.measurable hhp.2.2.1).mp hsq_int_true
      calc ∫ e in Icc (1 / 2 : ℝ) 1, (M ^ 2 / 64) * p_e e
          ≤ ∫ e in Icc (1 / 2 : ℝ) 1, (ρ_hat e - ρ_hat (M * e)) ^ 2 * p_e e := by
            refine setIntegral_mono_on
              ((integrable_of_integral_eq_one_ce hhp.2.2.2.1).const_mul _).integrableOn
              hint_full.integrableOn measurableSet_Icc fun t ht ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (hhp.2.2.1 t).le
            have h1 := hρhat_ge t (by linarith [ht.1]) ht.2
            have h2 := hρhat_Mt_le t ht.1 ht.2
            have h3 : M / 8 ≤ ρ_hat t - ρ_hat (M * t) := by linarith
            nlinarith
        _ ≤ ∫ e, (ρ_hat e - ρ_hat (M * e)) ^ 2 * p_e e :=
            setIntegral_le_integral hint_full (.of_forall fun _ ↦
              mul_nonneg (sq_nonneg _) (hhp.2.2.1 _).le)
    have hpe_on (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) : (1 / 5 : ℝ) ≤ p_e t := by
      dsimp only [p_e]; rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, inv_eq_one_div]
      have hsq : Real.sqrt (2 * Real.pi) ≤ 3 := by
        rw [show (3 : ℝ) = Real.sqrt 9 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
      have hexp_ge : 3 / 5 ≤ Real.exp (-t ^ 2 / 2) := by
        have ht2 : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith [ht.1, ht.2]
        have h1 : Real.exp (1 / 2) ≤ 5 / 3 := by
          have he := Real.exp_one_lt_d9
          have hsq' : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have h2 : Real.exp (-t ^ 2 / 2) ≥ (Real.exp (1 / 2))⁻¹ := by
          rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
        have h3 : (3 / 5 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
        linarith
      have hinv : (1 / 3 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq
      calc (1 / 5 : ℝ) = (1 / 3) * (3 / 5) := by norm_num
        _ ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2) :=
            mul_le_mul hinv hexp_ge (by norm_num) (by positivity)
    have hint_pe_set : (1 / 10 : ℝ) ≤ ∫ e in Icc (1 / 2 : ℝ) 1, p_e e := by
      have h1 : ∫ _ in Icc (1 / 2 : ℝ) 1, (1 / 5 : ℝ) ≤ ∫ e in Icc (1 / 2 : ℝ) 1, p_e e :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (integrable_of_integral_eq_one_ce hhp.2.2.2.1).integrableOn measurableSet_Icc hpe_on
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at h1
      linarith
    rw [integral_withDensity_ce_eq hhp.1.continuous.measurable hhp.2.2.1]
    rw [integral_const_mul] at hset
    nlinarith
  rw [hprod_eq, hAm_eq, zero_add]
  have hC_le : C * ∫ z, u_σ z ^ 2 ∂μZ ≤ max C 0 * η :=
    mul_le_mul (le_max_left C 0) hAσ_le (integral_nonneg fun _ ↦ sq_nonneg _) (le_max_right C 0)
  have hstrict : max C 0 * η < η * (M ^ 2 / 640) := by
    nlinarith [hη_pos, hM_sq_gt]
  nlinarith

end Papers.arxiv_2308_09207
