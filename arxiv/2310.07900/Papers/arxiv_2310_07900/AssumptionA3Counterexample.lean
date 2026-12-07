module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruchira Ray, Marco Avella Medina, Cynthia
   Rush, "Asymptotics for power posterior mean estimation", arXiv:2310.07900 (v2),
   https://arxiv.org/abs/2310.07900, DOI: https://doi.org/10.1109/Allerton58177.2023.10313460.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07900.AssumptionA3Model

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2310_07900.MomentConvergence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Counterexample to Pointwise-in-$n$ Assumption (A3)

Exhibits a regular 1-dimensional statistical model of properly normalized probability densities
($\forall n\,\theta, \int_\omega f_n(\omega, \theta)\,d\omega = 1$, well-specified at
$\theta^* = 0$ with $P_{0,n} = \mathcal{N}(0, (n+4)^{-1} I_1)$) satisfying `(A0)`–`(A2)` (with
$\hat{\theta}^{ML}_n(\omega) = \omega$ the exact unique global maximizer of $f_n(\omega, \cdot)$
for all $n$ and $\omega$) and pointwise-in-$n$ finiteness of the expected $k_0(1+\gamma)$-th scaled
$\alpha$-posterior moment (`conference_101719.tex:105-109` without uniform-in-$n$
boundedness), for which posterior concentration (Eq. 3), Theorem 1 ($k = 1$), and Theorem 2
all fail.

## Main declarations

* `Papers.arxiv_2310_07900.erratum_assumptionA3_pointwise_counterexample`: compiling
  counterexample showing uniform-in-$n$ boundedness is mathematically necessary in `(A3)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_07900

section PointwiseA3Counterexample

private lemma normalizedPerturbedModel_pointwise_A3 (n : ℕ) :
    (∀ ω, Integrable (fun h ↦ ‖h‖ ^ ((2 : ℕ) * (1 + (1 : ℝ))) *
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) n 0 h) volume) ∧
    Integrable (fun ω ↦ ∫ h, ‖h‖ ^ ((2 : ℕ) * (1 + (1 : ℝ))) *
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) n 0 h ∂volume) (scaledGaussianLaw n) := by
  have hexp : ((2 : ℕ) : ℝ) * (1 + (1 : ℝ)) = 4 := by norm_num
  rw [hexp]
  rcases eq_or_ne n 0 with rfl | hn_ne
  · have h_zero : ∀ ω, (fun h : EuclideanSpace ℝ (Fin 1) ↦
        ‖h‖ ^ (4 : ℝ) * scaledPowerPosteriorDensity (normalizedPerturbedModel 0 ω)
          gaussianLocationPrior Set.univ (1 / 2) 0 0 h) = fun _ ↦ 0 := fun ω ↦ by
      ext h; simp [scaledPowerPosteriorDensity_def]
    refine ⟨fun ω ↦ by rw [h_zero ω]; exact integrable_zero _ _ _, ?_⟩
    have h_outer : (fun ω ↦ ∫ h, ‖h‖ ^ (4 : ℝ) *
        scaledPowerPosteriorDensity (normalizedPerturbedModel 0 ω)
          gaussianLocationPrior Set.univ (1 / 2) 0 0 h ∂volume) = fun _ ↦ 0 := by
      ext ω; rw [h_zero ω, integral_zero]
    rw [h_outer]; exact integrable_zero _ _ _
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn_ne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hReg := (isRegularStatisticalModel_def ..).mp normalizedPerturbedModel_isRegular
  have h_norm_four : ∀ h : EuclideanSpace ℝ (Fin 1),
      ‖h‖ ^ (4 : ℝ) = (n : ℝ) ^ 2 * ‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) := fun h ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      mul_pow, inv_pow, show (Real.sqrt n) ^ 4 = (n : ℝ) ^ 2 by
        calc (Real.sqrt n) ^ 4 = ((Real.sqrt n) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]]
    field_simp [hn_pos.ne']
  have hπ_int4 := gaussianLocationPrior_rpow_integrable (m := 4) (by norm_num)
  let M_E : ℝ := (normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) / zMinConst
  have hM_E_nn : 0 ≤ M_E := div_nonneg (Real.rpow_nonneg (by linarith [normPeakConst_pos n]) _)
    zMinConst_pos.le
  have h_dens_le_E : ∀ {ω : EuclideanSpace ℝ (Fin 1)},
      ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → ∀ θ,
      powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ ≤ M_E * gaussianLocationPrior θ := by
    intro ω hω θ
    rw [powerPosteriorDensity_apply_of_mem (mem_univ _)]
    have hZ_ge := normalizedPerturbedModel_normConst_ge_zMin (n := n) hω
    have h_num_le : normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ≤
        (normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (normalizedPerturbedModel_pos n ω θ).le
          (normalizedPerturbedModel_le n ω θ) (by norm_num))
        (hReg.2.2.2.1 θ (mem_univ θ))
    calc
      normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ /
          powerPosteriorNormConst (normalizedPerturbedModel n ω) gaussianLocationPrior
            Set.univ (1 / 2) ≤
        ((normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) / zMinConst :=
        le_trans (div_le_div_of_nonneg_left
            (mul_nonneg (Real.rpow_nonneg (normalizedPerturbedModel_pos n ω θ).le _)
              (hReg.2.2.2.1 θ (mem_univ θ)))
            zMinConst_pos hZ_ge)
          (div_le_div_of_nonneg_right h_num_le zMinConst_pos.le)
      _ = M_E * gaussianLocationPrior θ := by dsimp only [M_E]; ring
  let Z_low : ℝ := (2 * ((n : ℝ) + 4) + 1) ^ (-(1 : ℝ) / 2)
  have hZ_low_pos : 0 < Z_low := Real.rpow_pos_of_pos (by positivity) _
  have h_dens_le_not_E : ∀ {ω : EuclideanSpace ℝ (Fin 1)},
      ω.ofLp 0 ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) → ∀ θ,
      powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ ≤
        (Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low) *
          (Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
            gaussianLocationPrior θ) := by
    intro ω hω θ
    rw [powerPosteriorDensity_apply_of_mem (mem_univ _)]
    have hZ_ge := normalizedPerturbedModel_normConst_ge_of_not_E n ω
    have hZ_lb_pos : 0 < normPeakConst n ^ (1 / 2 : ℝ) * Z_low *
        Real.exp (-(1 / 2 : ℝ) * ‖ω‖ ^ 2) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos (normPeakConst_pos n) _) hZ_low_pos) (Real.exp_pos _)
    have h_num_le : normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ≤
        normPeakConst n ^ (1 / 2 : ℝ) *
          (Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
            gaussianLocationPrior θ) := by
      have h_pow : normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) ≤
          normPeakConst n ^ (1 / 2 : ℝ) *
            Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow (normPeakConst_pos n).le (Real.exp_pos _).le]
        exact Real.rpow_le_rpow (normalizedPerturbedModel_pos n ω θ).le
          (normalizedPerturbedModel_le_slow_gaussian_of_not_E hω θ) (by norm_num)
      calc
        normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ≤
          (normPeakConst n ^ (1 / 2 : ℝ) *
            Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ)) *
            gaussianLocationPrior θ :=
          mul_le_mul_of_nonneg_right h_pow (hReg.2.2.2.1 θ (mem_univ θ))
        _ = normPeakConst n ^ (1 / 2 : ℝ) *
            (Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
              gaussianLocationPrior θ) := by ring
    calc
      normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ /
          powerPosteriorNormConst (normalizedPerturbedModel n ω) gaussianLocationPrior
            Set.univ (1 / 2) ≤
        (normPeakConst n ^ (1 / 2 : ℝ) *
          (Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
            gaussianLocationPrior θ)) /
          (normPeakConst n ^ (1 / 2 : ℝ) * Z_low * Real.exp (-(1 / 2 : ℝ) * ‖ω‖ ^ 2)) :=
        le_trans (div_le_div_of_nonneg_left
            (mul_nonneg (Real.rpow_nonneg (normalizedPerturbedModel_pos n ω θ).le _)
              (hReg.2.2.2.1 θ (mem_univ θ)))
            hZ_lb_pos hZ_ge)
          (div_le_div_of_nonneg_right h_num_le hZ_lb_pos.le)
      _ = (Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low) *
          (Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
            gaussianLocationPrior θ) := by
        rw [show -(1 / 2 : ℝ) * ‖ω‖ ^ 2 = -((1 / 2 : ℝ) * ‖ω‖ ^ 2) by ring, Real.exp_neg]
        field_simp [(Real.rpow_pos_of_pos (normPeakConst_pos n) _).ne', hZ_low_pos.ne',
          (Real.exp_pos ((1 / 2 : ℝ) * ‖ω‖ ^ 2)).ne']
  set τ₀ : ℝ := (n : ℝ) + 4
  have hτ₀ : 0 < τ₀ := by positivity
  set s₀ : ℝ := τ₀ * (1 / 2 : ℝ) + 1
  have hs₀ : 0 < s₀ := by positivity
  set cov₀ : Matrix (Fin 1) (Fin 1) ℝ := s₀⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hcov₀ : cov₀.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hs₀)
  have h_slow_int4 : ∀ ω : EuclideanSpace ℝ (Fin 1),
      Integrable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ (4 : ℝ) *
        (Real.exp (-(τ₀ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) volume := by
    intro ω
    set μ₀ : EuclideanSpace ℝ (Fin 1) := (τ₀ * (1 / 2 : ℝ) / s₀) • ω
    have h_gauss := integrable_norm_rpow_multivariateGaussian μ₀ hcov₀.posSemidef
      (by norm_num : (0 : ℝ) ≤ 4)
    rw [multivariateGaussian_eq_withDensity hcov₀ μ₀,
      integrable_withDensity_iff (measurable_multivariateGaussianPDF μ₀ cov₀)
        (ae_of_all _ fun θ ↦ multivariateGaussianPDF_lt_top μ₀ cov₀ θ)] at h_gauss
    have h_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ (4 : ℝ) *
        (Real.exp (-(τ₀ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) =
        fun θ ↦ (s₀ ^ (-(1 : ℝ) / 2) *
            Real.exp (-(τ₀ * (1 / 2 : ℝ) / (2 * s₀)) * ‖ω‖ ^ 2)) *
          (‖θ‖ ^ (4 : ℝ) * (multivariateGaussianPDF μ₀ cov₀ θ).toReal) := by
      ext θ; rw [exp_quad_rpow_half_mul_prior hτ₀ ω θ, toReal_multivariateGaussianPDF]; ring
    rw [h_eq]; exact h_gauss.const_mul _
  have h_inner_int : ∀ ω, Integrable (fun h ↦ ‖h‖ ^ (4 : ℝ) *
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) n 0 h) volume := by
    intro ω
    have h_meas : Measurable (fun h : EuclideanSpace ℝ (Fin 1) ↦ ‖h‖ ^ (4 : ℝ) *
        scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) n 0 h) :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)).measurable).mul
        (measurable_scaledPowerPosteriorDensity normalizedPerturbedModel_isRegular n ω 0)
    by_cases hω : ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · have h_dom := (hπ_int4.comp_smul (inv_ne_zero hsqrt_pos.ne')).const_mul
        ((n : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) ^ 2 * M_E))
      refine h_dom.mono' h_meas.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
        (normalizedPerturbedModel_scaled_nonneg n ω h)), scaledPowerPosteriorDensity_def]
      simp only [Fintype.card_fin, Nat.cast_one, zero_add]
      calc
        ‖h‖ ^ (4 : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2) *
            powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
              Set.univ (1 / 2) ((Real.sqrt n)⁻¹ • h)) ≤
          ((n : ℝ) ^ 2 * ‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ)) *
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * (M_E *
              gaussianLocationPrior ((Real.sqrt n)⁻¹ • h))) := by
          rw [← h_norm_four h]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (h_dens_le_E hω _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
            (Real.rpow_nonneg (norm_nonneg h) _)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) ^ 2 * M_E) *
            (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
              gaussianLocationPrior ((Real.sqrt n)⁻¹ • h)) := by ring
    · have h_dom := ((h_slow_int4 ω).comp_smul (inv_ne_zero hsqrt_pos.ne')).const_mul
        ((n : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) ^ 2 * (Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low)))
      refine h_dom.mono' h_meas.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
        (normalizedPerturbedModel_scaled_nonneg n ω h)), scaledPowerPosteriorDensity_def]
      simp only [Fintype.card_fin, Nat.cast_one, zero_add]
      calc
        ‖h‖ ^ (4 : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2) *
            powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
              Set.univ (1 / 2) ((Real.sqrt n)⁻¹ • h)) ≤
          ((n : ℝ) ^ 2 * ‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ)) *
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * ((Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low) *
              (Real.exp (-(τ₀ / 2) * ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
                gaussianLocationPrior ((Real.sqrt n)⁻¹ • h)))) := by
          rw [← h_norm_four h]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (h_dens_le_not_E hω _)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _))
            (Real.rpow_nonneg (norm_nonneg h) _)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 2) *
              ((n : ℝ) ^ 2 * (Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low)) *
            (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
              (Real.exp (-(τ₀ / 2) * ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
                gaussianLocationPrior ((Real.sqrt n)⁻¹ • h))) := by ring
  refine ⟨h_inner_int, ?_⟩
  let C_n : ℝ := (n : ℝ) ^ 2 * M_E *
    ∫ θ : EuclideanSpace ℝ (Fin 1), ‖θ‖ ^ (4 : ℝ) * gaussianLocationPrior θ ∂volume
  have hC_n_nn : 0 ≤ C_n :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hM_E_nn)
      (integral_nonneg fun θ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg θ) _)
        (hReg.2.2.2.1 θ (mem_univ θ)))
  let A_n : ℝ := (n : ℝ) ^ 2 / Z_low
  have hA_n_nn : 0 ≤ A_n := div_nonneg (sq_nonneg _) hZ_low_pos.le
  have h_bound_in : ∀ ω, ∫ h, ‖h‖ ^ (4 : ℝ) *
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) n 0 h ∂volume ≤
      C_n + A_n * (24 + 8 * (ω.ofLp 0) ^ 4) * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) := by
    intro ω
    by_cases hω : ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · have h_rhs_int : Integrable (fun h : EuclideanSpace ℝ (Fin 1) ↦
          (n : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) ^ 2 * M_E *
            (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
              gaussianLocationPrior ((Real.sqrt n)⁻¹ • h)))) volume :=
        ((hπ_int4.comp_smul (inv_ne_zero hsqrt_pos.ne')).const_mul _).const_mul _
      have h_mono := integral_mono (h_inner_int ω) h_rhs_int fun h ↦ by
        rw [scaledPowerPosteriorDensity_def]
        simp only [Fintype.card_fin, Nat.cast_one, zero_add]
        calc
          ‖h‖ ^ (4 : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2) *
              powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
                Set.univ (1 / 2) ((Real.sqrt n)⁻¹ • h)) ≤
            ((n : ℝ) ^ 2 * ‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ)) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2) * (M_E *
                gaussianLocationPrior ((Real.sqrt n)⁻¹ • h))) := by
            rw [← h_norm_four h]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (h_dens_le_E hω _)
                (Real.rpow_nonneg (Nat.cast_nonneg n) _))
              (Real.rpow_nonneg (norm_nonneg h) _)
          _ = (n : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) ^ 2 * M_E *
              (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
                gaussianLocationPrior ((Real.sqrt n)⁻¹ • h))) := by ring
      have h_eval : ∫ h : EuclideanSpace ℝ (Fin 1),
          (n : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) ^ 2 * M_E *
            (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
              gaussianLocationPrior ((Real.sqrt n)⁻¹ • h))) ∂volume = C_n := by
        have h_zadd : (fun h : EuclideanSpace ℝ (Fin 1) ↦
            (n : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) ^ 2 * M_E *
              (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
                gaussianLocationPrior ((Real.sqrt n)⁻¹ • h)))) =
            fun h ↦ (n : ℝ) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
              ((fun θ : EuclideanSpace ℝ (Fin 1) ↦ (n : ℝ) ^ 2 * M_E *
                (‖θ‖ ^ (4 : ℝ) * gaussianLocationPrior θ)) (0 + (Real.sqrt n)⁻¹ • h)) := by
          ext h; simp only [Fintype.card_fin, Nat.cast_one, zero_add]
        rw [h_zadd]
        exact (integral_scaled_eq_integral (fun θ : EuclideanSpace ℝ (Fin 1) ↦
          (n : ℝ) ^ 2 * M_E * (‖θ‖ ^ (4 : ℝ) * gaussianLocationPrior θ))
          hn 0).trans (integral_const_mul _ _)
      have h_nonneg : 0 ≤ A_n * (24 + 8 * (ω.ofLp 0) ^ 4) *
          Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) := by positivity
      linarith
    · set μ₀ : EuclideanSpace ℝ (Fin 1) := (τ₀ * (1 / 2 : ℝ) / s₀) • ω
      have h_rhs_int : Integrable (fun h : EuclideanSpace ℝ (Fin 1) ↦
          (n : ℝ) ^ (-(1 : ℝ) / 2) *
            ((n : ℝ) ^ 2 * (Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low) *
              (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
                (Real.exp (-(τ₀ / 2) * ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
                  gaussianLocationPrior ((Real.sqrt n)⁻¹ • h))))) volume :=
        (((h_slow_int4 ω).comp_smul (inv_ne_zero hsqrt_pos.ne')).const_mul _).const_mul _
      have h_mono := integral_mono (h_inner_int ω) h_rhs_int fun h ↦ by
        rw [scaledPowerPosteriorDensity_def]
        simp only [Fintype.card_fin, Nat.cast_one, zero_add]
        calc
          ‖h‖ ^ (4 : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2) *
              powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
                Set.univ (1 / 2) ((Real.sqrt n)⁻¹ • h)) ≤
            ((n : ℝ) ^ 2 * ‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ)) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2) * ((Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low) *
                (Real.exp (-(τ₀ / 2) * ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
                  gaussianLocationPrior ((Real.sqrt n)⁻¹ • h)))) := by
            rw [← h_norm_four h]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (h_dens_le_not_E hω _)
                (Real.rpow_nonneg (Nat.cast_nonneg n) _))
              (Real.rpow_nonneg (norm_nonneg h) _)
          _ = (n : ℝ) ^ (-(1 : ℝ) / 2) *
                ((n : ℝ) ^ 2 * (Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low) *
                  (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
                    (Real.exp (-(τ₀ / 2) * ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
                      gaussianLocationPrior ((Real.sqrt n)⁻¹ • h)))) := by ring
      have h_eval_slow : ∫ h : EuclideanSpace ℝ (Fin 1),
          (n : ℝ) ^ (-(1 : ℝ) / 2) *
            ((n : ℝ) ^ 2 * (Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low) *
              (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
                (Real.exp (-(τ₀ / 2) * ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
                  gaussianLocationPrior ((Real.sqrt n)⁻¹ • h)))) ∂volume =
          (A_n * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2)) *
            (s₀ ^ (-(1 : ℝ) / 2) * Real.exp (-(τ₀ * (1 / 2 : ℝ) / (2 * s₀)) * ‖ω‖ ^ 2) *
              ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ₀ cov₀)) := by
        let g0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦
          (A_n * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2)) *
            (s₀ ^ (-(1 : ℝ) / 2) * Real.exp (-(τ₀ * (1 / 2 : ℝ) / (2 * s₀)) * ‖ω‖ ^ 2)) *
            (multivariateGaussianPDFReal μ₀ cov₀ θ • (‖θ‖ ^ 4))
        have h_zadd : (fun h : EuclideanSpace ℝ (Fin 1) ↦
            (n : ℝ) ^ (-(1 : ℝ) / 2) *
              ((n : ℝ) ^ 2 * (Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) / Z_low) *
                (‖(Real.sqrt n)⁻¹ • h‖ ^ (4 : ℝ) *
                  (Real.exp (-(τ₀ / 2) * ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
                    gaussianLocationPrior ((Real.sqrt n)⁻¹ • h))))) =
            fun h ↦ (n : ℝ) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
              g0 (0 + (Real.sqrt n)⁻¹ • h) := by
          ext h
          simp only [g0, Fintype.card_fin, Nat.cast_one, zero_add, smul_eq_mul, A_n]
          rw [exp_quad_rpow_half_mul_prior hτ₀ ω _,
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        rw [h_zadd, integral_scaled_eq_integral g0 hn 0]
        dsimp only [g0]
        rw [integral_const_mul, integral_mul_multivariateGaussianPDFReal μ₀ hcov₀]
        ring
      have h_mom4_le : ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ₀ cov₀) ≤
          8 * (3 * (s₀⁻¹) ^ 2 + (μ₀.ofLp 0) ^ 4) := by
        have h_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 4) =
            fun θ ↦ (θ.ofLp 0) ^ 4 := funext fun θ ↦ by
          calc ‖θ‖ ^ 4 = (‖θ‖ ^ 2) ^ 2 := by ring
            _ = ((θ.ofLp 0) ^ 2) ^ 2 := by rw [finOne_norm_sq']
            _ = (θ.ofLp 0) ^ 4 := by ring
        have h_map_int : ∫ x : ℝ, x ^ 4 ∂((multivariateGaussian μ₀ cov₀).map
            (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ.ofLp 0)) =
            ∫ θ, (θ.ofLp 0) ^ 4 ∂(multivariateGaussian μ₀ cov₀) :=
          integral_map (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.aemeasurable
            (by fun_prop)
        rw [h_eq, ← h_map_int, multivariateGaussian_map_coord0 μ₀ hs₀]
        simpa [Real.coe_toNNReal _ (inv_nonneg.mpr hs₀.le)] using
          gaussianReal_fourth_moment_le' (μ₀.ofLp 0) (Real.toNNReal (s₀⁻¹))
      have hs₀_inv_le : s₀⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; dsimp only [s₀, τ₀]; linarith
      have hm₀_le : (μ₀.ofLp 0) ^ 4 ≤ (ω.ofLp 0) ^ 4 := by
        dsimp only [μ₀]; simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
        have hratio_le : τ₀ * (1 / 2 : ℝ) / s₀ ≤ 1 := by
          rw [div_le_one hs₀]; dsimp only [s₀]; linarith
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hratio_le)
      have hs₀_rpow_le : s₀ ^ (-(1 : ℝ) / 2) ≤ 1 := by
        rw [← Real.rpow_zero s₀]
        exact Real.rpow_le_rpow_of_exponent_le (by dsimp only [s₀, τ₀]; linarith) (by norm_num)
      have hexp_le_one : Real.exp (-(τ₀ * (1 / 2 : ℝ) / (2 * s₀)) * ‖ω‖ ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpos : 0 ≤ τ₀ * (1 / 2 : ℝ) / (2 * s₀) * ‖ω‖ ^ 2 := by positivity
        linarith
      have h_inner_prod_le : s₀ ^ (-(1 : ℝ) / 2) *
          Real.exp (-(τ₀ * (1 / 2 : ℝ) / (2 * s₀)) * ‖ω‖ ^ 2) *
          ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ₀ cov₀) ≤ 24 + 8 * (ω.ofLp 0) ^ 4 := by
        have h1 : s₀ ^ (-(1 : ℝ) / 2) *
            Real.exp (-(τ₀ * (1 / 2 : ℝ) / (2 * s₀)) * ‖ω‖ ^ 2) ≤ 1 :=
          (mul_le_mul hs₀_rpow_le hexp_le_one (Real.exp_pos _).le zero_le_one).trans_eq
            (one_mul 1)
        have h2 : 0 ≤ ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ₀ cov₀) :=
          integral_nonneg fun θ ↦ pow_nonneg (norm_nonneg θ) 4
        have h3 : ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ₀ cov₀) ≤ 24 + 8 * (ω.ofLp 0) ^ 4 := by
          calc ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ₀ cov₀) ≤
              8 * (3 * (s₀⁻¹) ^ 2 + (μ₀.ofLp 0) ^ 4) := h_mom4_le
            _ ≤ 8 * (3 * 1 ^ 2 + (ω.ofLp 0) ^ 4) := by gcongr
            _ = 24 + 8 * (ω.ofLp 0) ^ 4 := by ring
        calc s₀ ^ (-(1 : ℝ) / 2) * Real.exp (-(τ₀ * (1 / 2 : ℝ) / (2 * s₀)) * ‖ω‖ ^ 2) *
              ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ₀ cov₀) ≤
            1 * ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ₀ cov₀) :=
          mul_le_mul_of_nonneg_right h1 h2
          _ ≤ 24 + 8 * (ω.ofLp 0) ^ 4 := by linarith
      have h_mul := mul_le_mul_of_nonneg_left h_inner_prod_le
        (mul_nonneg hA_n_nn (Real.exp_pos ((1 / 2 : ℝ) * ‖ω‖ ^ 2)).le)
      rw [h_eval_slow] at h_mono
      linarith
  have h_dom_int : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦
      C_n + A_n * (24 + 8 * (ω.ofLp 0) ^ 4) * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2))
      (scaledGaussianLaw n) := by
    have hcov_n : ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by positivity)
    have hcov_m : ((1 / ((n : ℝ) + 3)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by positivity)
    have h_exp_prod : ∀ ω : EuclideanSpace ℝ (Fin 1),
        multivariateGaussianPDFReal 0 ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω *
          Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) =
        (((n : ℝ) + 4) ^ ((1 : ℝ) / 2) / ((n : ℝ) + 3) ^ ((1 : ℝ) / 2)) *
          multivariateGaussianPDFReal 0
            ((1 / ((n : ℝ) + 3)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω := by
      intro ω
      rw [multivariateGaussianPDFReal_finOne_eq 0 (by positivity : (0 : ℝ) < (n : ℝ) + 4) ω,
        multivariateGaussianPDFReal_finOne_eq 0 (by positivity : (0 : ℝ) < (n : ℝ) + 3) ω,
        sub_zero]
      have h_exp : Real.exp (-(((n : ℝ) + 4) / 2) * ‖ω‖ ^ 2) * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) =
          Real.exp (-(((n : ℝ) + 3) / 2) * ‖ω‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3_ne : ((n : ℝ) + 3) ^ ((1 : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ((n : ℝ) + 4) ^ ((1 : ℝ) / 2) *
            Real.exp (-(((n : ℝ) + 4) / 2) * ‖ω‖ ^ 2) * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) =
          (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ((n : ℝ) + 4) ^ ((1 : ℝ) / 2) *
            Real.exp (-(((n : ℝ) + 3) / 2) * ‖ω‖ ^ 2) := by rw [← h_exp]; ring
        _ = (((n : ℝ) + 4) ^ ((1 : ℝ) / 2) / ((n : ℝ) + 3) ^ ((1 : ℝ) / 2)) *
            ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * ((n : ℝ) + 3) ^ ((1 : ℝ) / 2) *
              Real.exp (-(((n : ℝ) + 3) / 2) * ‖ω‖ ^ 2)) := by
          field_simp [h3_ne]
    have h_m_4 : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦
        (24 + 8 * (ω.ofLp 0) ^ 4) * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2))
        (scaledGaussianLaw n) := by
      rw [scaledGaussianLaw_def, multivariateGaussian_eq_withDensity hcov_n 0,
        integrable_withDensity_iff (measurable_multivariateGaussianPDF 0 _)
          (ae_of_all _ fun ω ↦ multivariateGaussianPDF_lt_top 0 _ ω)]
      have h_int_m : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦
          24 + 8 * (ω.ofLp 0) ^ 4)
          (multivariateGaussian 0 ((1 / ((n : ℝ) + 3)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
        have h4 : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ (ω.ofLp 0) ^ 4)
            (multivariateGaussian 0 ((1 / ((n : ℝ) + 3)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
          have h1 := integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
            hcov_m.posSemidef (by norm_num : (0 : ℝ) ≤ 4)
          refine h1.congr (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          calc ‖ω‖ ^ (4 : ℝ) = ‖ω‖ ^ ((4 : ℕ) : ℝ) := by norm_num
            _ = ‖ω‖ ^ 4 := Real.rpow_natCast _ 4
            _ = (‖ω‖ ^ 2) ^ 2 := by ring
            _ = ((ω.ofLp 0) ^ 2) ^ 2 := by rw [finOne_norm_sq']
            _ = (ω.ofLp 0) ^ 4 := by ring
        exact (integrable_const 24).add (h4.const_mul 8)
      rw [multivariateGaussian_eq_withDensity hcov_m 0,
        integrable_withDensity_iff (measurable_multivariateGaussianPDF 0 _)
          (ae_of_all _ fun ω ↦ multivariateGaussianPDF_lt_top 0 _ ω)] at h_int_m
      have h_mul_m := h_int_m.const_mul
        (((n : ℝ) + 4) ^ ((1 : ℝ) / 2) / ((n : ℝ) + 3) ^ ((1 : ℝ) / 2))
      refine h_mul_m.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [toReal_multivariateGaussianPDF, toReal_multivariateGaussianPDF]
      calc (((n : ℝ) + 4) ^ ((1 : ℝ) / 2) / ((n : ℝ) + 3) ^ ((1 : ℝ) / 2)) *
            ((24 + 8 * (ω.ofLp 0) ^ 4) *
              multivariateGaussianPDFReal 0
                ((1 / ((n : ℝ) + 3)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω) =
          (24 + 8 * (ω.ofLp 0) ^ 4) *
            ((((n : ℝ) + 4) ^ ((1 : ℝ) / 2) / ((n : ℝ) + 3) ^ ((1 : ℝ) / 2)) *
              multivariateGaussianPDFReal 0
                ((1 / ((n : ℝ) + 3)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω) := by ring
        _ = (24 + 8 * (ω.ofLp 0) ^ 4) *
              (multivariateGaussianPDFReal 0
                ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω *
                Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2)) := by
          rw [← h_exp_prod ω]
        _ = (24 + 8 * (ω.ofLp 0) ^ 4) * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2) *
              multivariateGaussianPDFReal 0
                ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω := by ring
    have h_rew : (fun ω : EuclideanSpace ℝ (Fin 1) ↦
        C_n + A_n * (24 + 8 * (ω.ofLp 0) ^ 4) * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2)) =
        fun ω ↦ C_n + A_n * ((24 + 8 * (ω.ofLp 0) ^ 4) * Real.exp ((1 / 2 : ℝ) * ‖ω‖ ^ 2)) := by
      ext ω; ring
    rw [h_rew]
    exact (integrable_const C_n).add (h_m_4.const_mul A_n)
  have h_outer_meas : Measurable (fun ω : EuclideanSpace ℝ (Fin 1) ↦
      ∫ h, ‖h‖ ^ (4 : ℝ) * scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
        gaussianLocationPrior Set.univ (1 / 2) n 0 h ∂volume) := by
    have h_joint : Measurable (Function.uncurry fun ω h ↦ ‖h‖ ^ (4 : ℝ) *
        scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) n 0 h) :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)).measurable.comp
        measurable_snd).mul (measurable_joint_scaled_normalizedPerturbedModel n)
    exact h_joint.stronglyMeasurable.integral_prod_right'.measurable
  refine h_dom_int.mono' h_outer_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have h_nn : 0 ≤ ∫ h, ‖h‖ ^ (4 : ℝ) *
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
        gaussianLocationPrior Set.univ (1 / 2) n 0 h ∂volume :=
    integral_nonneg fun h ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
        (normalizedPerturbedModel_scaled_nonneg n ω h)
  rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
  exact h_bound_in ω

private noncomputable def zOutBound (n : ℕ) : ℝ :=
  normPeakConst n ^ (1 / 2 : ℝ) * (((n : ℝ) + 4) * (1 / 2 : ℝ) + 1) ^ (-(1 : ℝ) / 2)

private lemma zOutBound_pos (n : ℕ) : 0 < zOutBound n :=
  mul_pos (Real.rpow_pos_of_pos (normPeakConst_pos n) _) (Real.rpow_pos_of_pos (by positivity) _)

private lemma zOutBound_tendsto : Tendsto zOutBound atTop (𝓝 0) := by
  let C : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 4) * (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2)
  have h_upper : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 4) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
    have h_inner : Tendsto (fun n : ℕ ↦ (n : ℝ) + 4) atTop atTop :=
      tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop
    have h_rpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h_inner
    simpa using h_rpow.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun n ↦ (zOutBound_pos n).le) (Eventually.of_forall fun n ↦ ?_)
  have hn4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have h1 : normPeakConst n ^ (1 / 2 : ℝ) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 4) * ((n : ℝ) + 4) ^ ((1 : ℝ) / 4) := by
    rw [normPeakConst_def,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hn4.le _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hn4.le]
    congr 2 <;> ring
  have h2 : (((n : ℝ) + 4) * (1 / 2 : ℝ) + 1) ^ (-(1 : ℝ) / 2) ≤
      (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) + 4) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hn4.le, mul_comm (1 / 2 : ℝ) ((n : ℝ) + 4)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  calc zOutBound n = normPeakConst n ^ (1 / 2 : ℝ) *
        (((n : ℝ) + 4) * (1 / 2 : ℝ) + 1) ^ (-(1 : ℝ) / 2) := rfl
    _ ≤ ((2 * Real.pi) ^ (-(1 : ℝ) / 4) * ((n : ℝ) + 4) ^ ((1 : ℝ) / 4)) *
        ((1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) + 4) ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul (le_of_eq h1) h2 (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = C * (((n : ℝ) + 4) ^ ((1 : ℝ) / 4) * ((n : ℝ) + 4) ^ (-(1 : ℝ) / 2)) := by
      dsimp only [C]; ring
    _ = C * ((n : ℝ) + 4) ^ (-(1 : ℝ) / 4) := by
      rw [← Real.rpow_add hn4]; congr 2; ring

private lemma normalizedPerturbedModel_I23_prob_ge {n : ℕ}
    (hn_large : zOutBound n ≤ zMinConst / 3)
    {ω : EuclideanSpace ℝ (Fin 1)} (hω : ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (3 / 4 : ℝ) ≤ ∫ θ in I23,
      powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ ∂volume := by
  have hReg := (isRegularStatisticalModel_def ..).mp normalizedPerturbedModel_isRegular
  have hint_univ : Integrable (fun θ ↦ normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) *
      gaussianLocationPrior θ) volume := by
    rw [← integrableOn_univ]; exact hReg.2.2.2.2.2.2.1 n ω
  let Z_in : ℝ := ∫ θ in I23, normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) *
    gaussianLocationPrior θ ∂volume
  let Z_out : ℝ := ∫ θ in I23ᶜ, normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) *
    gaussianLocationPrior θ ∂volume
  have hZ_split : powerPosteriorNormConst (normalizedPerturbedModel n ω) gaussianLocationPrior
      Set.univ (1 / 2) = Z_in + Z_out := by
    rw [powerPosteriorNormConst_def, Measure.restrict_univ,
      ← integral_add_compl measurableSet_I23 hint_univ]
  have hZ_in_ge : zMinConst ≤ Z_in := by
    have h_const_int : IntegrableOn
        (fun θ ↦ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) I23 volume :=
      (gaussianLocationPrior_integrable.const_mul _).integrableOn
    have h_le : ∀ θ ∈ I23, (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ≤
        normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ := by
      intro θ hθ
      refine mul_le_mul_of_nonneg_right ?_ (hReg.2.2.2.1 θ (mem_univ θ))
      refine Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
      rw [normalizedPerturbedModel_of_I23 hθ, indicator_of_mem hω]
      linarith [mul_nonneg (normPeakConst_pos n).le
        (Real.exp_pos (-(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2)).le]
    calc
      zMinConst = ∫ θ in I23, (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ∂volume := by
        rw [zMinConst_def, integral_const_mul]
      _ ≤ Z_in := setIntegral_mono_on h_const_int hint_univ.integrableOn measurableSet_I23 h_le
  have hZ_out_le : Z_out ≤ zOutBound n := by
    set τ : ℝ := (n : ℝ) + 4
    have hτ : 0 < τ := by positivity
    set s : ℝ := τ * (1 / 2 : ℝ) + 1
    have hs : 0 < s := by positivity
    set cov_post : Matrix (Fin 1) (Fin 1) ℝ := s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hcov : cov_post.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hs)
    have h_on_compl : ∀ θ ∈ I23ᶜ, normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) *
        gaussianLocationPrior θ = normPeakConst n ^ (1 / 2 : ℝ) *
          (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) := by
      intro θ hθ
      rw [normalizedPerturbedModel_of_not_I23 hθ,
        Real.mul_rpow (normPeakConst_pos n).le (Real.exp_pos _).le]
      dsimp only [τ]; ring
    have h_int_slow : Integrable (fun θ ↦ normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) volume := by
      have h_eq : (fun θ ↦ normPeakConst n ^ (1 / 2 : ℝ) *
          (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) =
          fun θ ↦ (normPeakConst n ^ (1 / 2 : ℝ) * (s ^ (-(1 : ℝ) / 2) *
            Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2))) *
            multivariateGaussianPDFReal ((τ * (1 / 2 : ℝ) / s) • ω) cov_post θ := by
        ext θ; rw [exp_quad_rpow_half_mul_prior hτ ω θ]; ring
      rw [h_eq]; exact (integrable_multivariateGaussianPDFReal_posDef' _ hcov).const_mul _
    have h_eq_0 : Z_out = ∫ θ in I23ᶜ, normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) ∂volume :=
      setIntegral_congr_fun measurableSet_I23.compl h_on_compl
    have h_to_univ : ∫ θ in I23ᶜ, normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) ∂volume ≤
        ∫ θ, normPeakConst n ^ (1 / 2 : ℝ) *
          (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) ∂volume :=
      setIntegral_le_integral h_int_slow (ae_of_all _ fun θ ↦
        mul_nonneg (Real.rpow_nonneg (normPeakConst_pos n).le _)
          (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (hReg.2.2.2.1 θ (mem_univ θ))))
    have h_eval : ∫ θ, normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) ∂volume =
        zOutBound n * Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2) := by
      have h_eq : (fun θ ↦ normPeakConst n ^ (1 / 2 : ℝ) *
          (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) =
          fun θ ↦ (zOutBound n * Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2)) *
            multivariateGaussianPDFReal ((τ * (1 / 2 : ℝ) / s) • ω) cov_post θ := by
        ext θ; rw [exp_quad_rpow_half_mul_prior hτ ω θ]; dsimp only [zOutBound, s, τ]; ring
      rw [h_eq, integral_const_mul, integral_multivariateGaussianPDFReal_posDef' _ hcov, mul_one]
    have hexp_le : Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have hpos : 0 ≤ τ * (1 / 2 : ℝ) / (2 * s) * ‖ω‖ ^ 2 := by positivity
      linarith
    have h_bd : zOutBound n * Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2) ≤ zOutBound n :=
      mul_le_of_le_one_right (zOutBound_pos n).le hexp_le
    linarith
  have hZ_in_pos : 0 < Z_in := lt_of_lt_of_le zMinConst_pos hZ_in_ge
  have hZ_out_nn : 0 ≤ Z_out := setIntegral_nonneg measurableSet_I23.compl fun θ _ ↦
    mul_nonneg (Real.rpow_nonneg (normalizedPerturbedModel_pos n ω θ).le _)
      (hReg.2.2.2.1 θ (mem_univ θ))
  have hZ_tot_pos : 0 < Z_in + Z_out := by linarith
  have h_eq_div : ∫ θ in I23,
      powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ ∂volume = Z_in / (Z_in + Z_out) := by
    have h_fun : (fun θ ↦ powerPosteriorDensity (normalizedPerturbedModel n ω)
        gaussianLocationPrior Set.univ (1 / 2) θ) =
        fun θ ↦ (normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) *
          (Z_in + Z_out)⁻¹ := by
      ext θ; rw [powerPosteriorDensity_apply_of_mem (mem_univ _), hZ_split, div_eq_mul_inv]
    rw [h_fun, integral_mul_const]; exact (div_eq_mul_inv Z_in (Z_in + Z_out)).symm
  rw [h_eq_div, le_div_iff₀ hZ_tot_pos]
  linarith

private lemma normalizedPerturbedModel_scaled_I23_eq {n : ℕ} (hn : 1 ≤ n)
    (ω : EuclideanSpace ℝ (Fin 1)) :
    ∫ h in {h : EuclideanSpace ℝ (Fin 1) | (Real.sqrt n)⁻¹ • h ∈ I23},
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) n 0 h ∂volume =
    ∫ θ in I23, powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
      Set.univ (1 / 2) θ ∂volume := by
  let J : Set (EuclideanSpace ℝ (Fin 1)) :=
    {h : EuclideanSpace ℝ (Fin 1) | (Real.sqrt n)⁻¹ • h ∈ I23}
  have hJ_meas : MeasurableSet J :=
    measurableSet_I23.preimage (continuous_const_smul _).measurable
  have h_ind : ∫ h in J,
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) n 0 h ∂volume =
      ∫ h, (n : ℝ) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
        (I23.indicator (powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2)) (0 + (Real.sqrt n)⁻¹ • h)) ∂volume := by
    rw [← integral_indicator hJ_meas]
    congr 1; ext h
    by_cases hh : h ∈ J
    · have hh' : (0 : EuclideanSpace ℝ (Fin 1)) + (Real.sqrt n)⁻¹ • h ∈ I23 := by simpa [J] using hh
      rw [indicator_of_mem hh, indicator_of_mem hh', scaledPowerPosteriorDensity_def]
    · have hh' : (0 : EuclideanSpace ℝ (Fin 1)) + (Real.sqrt n)⁻¹ • h ∉ I23 := by
        simpa [J] using hh
      rw [indicator_of_notMem hh, indicator_of_notMem hh', mul_zero]
  rw [h_ind, integral_scaled_eq_integral _ hn 0, integral_indicator measurableSet_I23]

private lemma scaledGaussianLaw_prob_Icc_half_tendsto :
    Tendsto (fun n ↦ (scaledGaussianLaw n).real
      {ω : EuclideanSpace ℝ (Fin 1) | ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}) atTop (𝓝 1) := by
  have h_compl : Tendsto (fun n ↦ (scaledGaussianLaw n).real
      {ω : EuclideanSpace ℝ (Fin 1) | 1 / 2 < |ω.ofLp 0|}) atTop (𝓝 0) := by
    have hA0 := scaledGaussianLaw_assumptionA0
    rcases (assumptionA0_def ..).mp hA0 with ⟨_, _, _, h_conv_p, _⟩
    have h1 := h_conv_p (1 / 2) (by norm_num)
    refine h1.congr fun n ↦ ?_
    congr 1; ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, dist_zero_right, gaussianLocationMLE_def, finOne_norm_eq_abs']
  have h_eq : (fun n ↦ (scaledGaussianLaw n).real
      {ω : EuclideanSpace ℝ (Fin 1) | ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}) =
      fun n ↦ 1 - (scaledGaussianLaw n).real
        {ω : EuclideanSpace ℝ (Fin 1) | 1 / 2 < |ω.ofLp 0|} := by
    ext n
    have h_set_compl : ({ω : EuclideanSpace ℝ (Fin 1) | 1 / 2 < |ω.ofLp 0|})ᶜ =
        {ω : EuclideanSpace ℝ (Fin 1) | ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_Icc, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
    have h_meas : MeasurableSet {ω : EuclideanSpace ℝ (Fin 1) | 1 / 2 < |ω.ofLp 0|} :=
      measurableSet_lt measurable_const (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.norm
    rw [← h_set_compl, measureReal_compl h_meas, probReal_univ]
  rw [h_eq]; simpa using tendsto_const_nhds.sub h_compl

private lemma not_tendstoInDistribution_gaussian_of_norm_ge {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P₀ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P₀ n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin 1)}
    (h_big : ∀ C : ℝ, ∀ᶠ n in atTop, 1 / 2 < (P₀ n).real {ω | C < ‖X n ω‖}) :
    ¬ TendstoInDistribution X atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      P₀ (multivariateGaussian 0 1) := by
  intro h_conv
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  have h_iInter : (⋂ m : ℕ, {x : EuclideanSpace ℝ (Fin 1) | (m : ℝ) ≤ ‖x‖}) = ∅ := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt ‖x‖
  have h_nu_tendsto : Tendsto (fun m : ℕ ↦ ν {x : EuclideanSpace ℝ (Fin 1) | (m : ℝ) ≤ ‖x‖})
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    have h_anti : Antitone (fun m : ℕ ↦ {x : EuclideanSpace ℝ (Fin 1) | (m : ℝ) ≤ ‖x‖}) :=
      fun _ _ hm _ hx ↦ le_trans (Nat.cast_le.mpr hm) (by simpa using hx)
    have h_meas : ∀ m : ℕ, NullMeasurableSet {x : EuclideanSpace ℝ (Fin 1) | (m : ℝ) ≤ ‖x‖} ν :=
      fun m ↦ (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet
    simpa [h_iInter, Function.comp_def] using
      tendsto_measure_iInter_atTop h_meas h_anti ⟨0, measure_ne_top ν _⟩
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (h_nu_tendsto.eventually (eventually_lt_nhds
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4))))
  let C : ℝ := (m₀ : ℝ) + 1
  let F : Set (EuclideanSpace ℝ (Fin 1)) := {x : EuclideanSpace ℝ (Fin 1) | (m₀ : ℝ) ≤ ‖x‖}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have h_limsup : (atTop.limsup fun n ↦ ((P₀ n).map (X n)) F) ≤ ν F := by
    have h_pm := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h_conv.tendsto hF_closed
    simpa [ν] using h_pm
  have h_ev : ∀ᶠ n in atTop, ((P₀ n).map (X n)) F < ENNReal.ofReal (1 / 4) :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt h_limsup (hm₀ m₀ le_rfl))
  obtain ⟨n, hn1, hn2⟩ := (h_ev.and (h_big C)).exists
  have h_map_eq : ((P₀ n).map (X n)) F = (P₀ n) ((X n) ⁻¹' F) :=
    Measure.map_apply_of_aemeasurable (h_conv.forall_aemeasurable n) hF_closed.measurableSet
  rw [h_map_eq] at hn1
  have h_sub : {ω | C < ‖X n ω‖} ⊆ (X n) ⁻¹' F := fun ω hω ↦ by
    rw [mem_ofPred_eq] at hω; exact le_of_lt (lt_trans (by dsimp only [C]; linarith) hω)
  have h_le : (P₀ n).real {ω | C < ‖X n ω‖} ≤ 1 / 4 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono h_sub).trans hn1.le)).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  linarith

private lemma normalizedPerturbedModel_bayesEstimator_coord_ge {n : ℕ}
    (h_large : zOutBound n ≤ zMinConst / 3)
    (h_tail_le : ((1 / 2 : ℝ) + 1) * (zOutBound n / zMinConst) ≤ 1 / 2)
    {ω : EuclideanSpace ℝ (Fin 1)} (hω : ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (1 : ℝ) ≤
      (bayesEstimator (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2)).ofLp 0 := by
  have hReg := (isRegularStatisticalModel_def ..).mp normalizedPerturbedModel_isRegular
  have h_π_norm_int := gaussianLocationPrior_rpow_integrable (m := 1) zero_le_one
  simp only [Real.rpow_one] at h_π_norm_int
  have h_dens_meas : Measurable
      (powerPosteriorDensity (normalizedPerturbedModel n ω)
        gaussianLocationPrior Set.univ (1 / 2)) := by
    rw [powerPosteriorDensity_def]
    exact Measurable.indicator
      (((measurable_normalizedPerturbedModel n ω).pow_const (1 / 2 : ℝ)).mul
        hReg.2.2.1 |>.div_const _) MeasurableSet.univ
  have h_dens_nn : ∀ θ,
      0 ≤ powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ :=
    powerPosteriorDensity_nonneg (fun θ _ ↦ (normalizedPerturbedModel_pos n ω θ).le)
      (fun θ _ ↦ hReg.2.2.2.1 θ (mem_univ θ)) (hReg.2.2.2.2.2.2.2 n ω).le
  have h_mom_int : Integrable (fun θ ↦
      powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ • θ) volume := by
    refine (h_π_norm_int.const_mul ((normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) / zMinConst)).mono'
      (h_dens_meas.stronglyMeasurable.smul continuous_id.stronglyMeasurable).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h_dens_nn θ)]
    have h_dens_bd : powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ ≤
        ((normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) / zMinConst) * gaussianLocationPrior θ := by
      rw [powerPosteriorDensity_apply_of_mem (mem_univ _)]
      have hZ_ge := normalizedPerturbedModel_normConst_ge_zMin (n := n) hω
      have h_num_le : normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ≤
          (normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (normalizedPerturbedModel_pos n ω θ).le
            (normalizedPerturbedModel_le n ω θ) (by norm_num))
          (hReg.2.2.2.1 θ (mem_univ θ))
      calc normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ /
            powerPosteriorNormConst (normalizedPerturbedModel n ω) gaussianLocationPrior
              Set.univ (1 / 2) ≤
          ((normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) / zMinConst :=
          le_trans (div_le_div_of_nonneg_left
              (mul_nonneg (Real.rpow_nonneg (normalizedPerturbedModel_pos n ω θ).le _)
                (hReg.2.2.2.1 θ (mem_univ θ)))
              zMinConst_pos hZ_ge)
            (div_le_div_of_nonneg_right h_num_le zMinConst_pos.le)
        _ = ((normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) / zMinConst) * gaussianLocationPrior θ := by
          ring
    calc powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) θ * ‖θ‖ ≤
        (((normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) / zMinConst) * gaussianLocationPrior θ) * ‖θ‖ :=
        mul_le_mul_of_nonneg_right h_dens_bd (norm_nonneg θ)
      _ = ((normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ) / zMinConst) *
          (‖θ‖ * gaussianLocationPrior θ) := by ring
  have h_proj_eq : (bayesEstimator (normalizedPerturbedModel n ω) gaussianLocationPrior
      Set.univ (1 / 2)).ofLp 0 =
      ∫ θ, powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ * θ.ofLp 0 ∂volume := by
    rw [bayesEstimator_def]
    have h_comm := (EuclideanSpace.proj (0 : Fin 1)).integral_comp_comm h_mom_int
    simpa [EuclideanSpace.proj, smul_eq_mul] using h_comm.symm
  have h_coord_int : Integrable (fun θ ↦
      powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ * θ.ofLp 0) volume := by
    have h1 := ContinuousLinearMap.integrable_comp
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) h_mom_int
    simpa [EuclideanSpace.proj, smul_eq_mul] using h1
  have h_split := (integral_add_compl measurableSet_I23 h_coord_int).symm
  have h_in_ge : (3 / 2 : ℝ) ≤ ∫ θ in I23,
      powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ * θ.ofLp 0 ∂volume := by
    have h_dens_int : IntegrableOn
        (powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2)) I23 volume :=
      (integrable_powerPosteriorDensity MeasurableSet.univ
        (hReg.2.2.2.2.2.2.1 n ω)).integrableOn
    have h_pt : ∀ θ ∈ I23, 2 * powerPosteriorDensity (normalizedPerturbedModel n ω)
        gaussianLocationPrior Set.univ (1 / 2) θ ≤
        powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) θ * θ.ofLp 0 := by
      intro θ hθ; rw [I23_def] at hθ; have h2 : (2 : ℝ) ≤ θ.ofLp 0 := hθ.1; nlinarith [h_dens_nn θ]
    have h_m := setIntegral_mono_on (h_dens_int.const_mul 2) h_coord_int.integrableOn
      measurableSet_I23 h_pt
    rw [integral_const_mul] at h_m
    have h_p := normalizedPerturbedModel_I23_prob_ge h_large hω
    linarith
  have h_out_bound : -(∫ θ in I23ᶜ,
      powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) θ * θ.ofLp 0 ∂volume) ≤ 1 / 2 := by
    have h_abs_int : IntegrableOn (fun θ ↦
        powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) θ * |θ.ofLp 0|) I23ᶜ volume := by
      refine (h_coord_int.norm.integrableOn).congr_fun (fun θ _ ↦ ?_) measurableSet_I23.compl
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h_dens_nn θ)]
    have h_neg_le : -(∫ θ in I23ᶜ,
        powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) θ * θ.ofLp 0 ∂volume) ≤
        ∫ θ in I23ᶜ, powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) θ * |θ.ofLp 0| ∂volume := by
      rw [← integral_neg]
      exact setIntegral_mono_on h_coord_int.neg.integrableOn h_abs_int
        measurableSet_I23.compl fun θ _ ↦ by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (h_dens_nn θ)
    set τ : ℝ := (n : ℝ) + 4
    have hτ : 0 < τ := by positivity
    set s : ℝ := τ * (1 / 2 : ℝ) + 1
    have hs : 0 < s := by positivity
    set μ_post : EuclideanSpace ℝ (Fin 1) := (τ * (1 / 2 : ℝ) / s) • ω
    set cov_post : Matrix (Fin 1) (Fin 1) ℝ := s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hcov : cov_post.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hs)
    let c_ratio : ℝ := (zOutBound n / zMinConst) *
      Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2)
    have hc_ratio_nn : 0 ≤ c_ratio := mul_nonneg (div_nonneg (zOutBound_pos n).le zMinConst_pos.le)
      (Real.exp_pos _).le
    have hc_ratio_le : c_ratio ≤ zOutBound n / zMinConst := by
      have hexp : Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have hp : 0 ≤ τ * (1 / 2 : ℝ) / (2 * s) * ‖ω‖ ^ 2 := by positivity
        linarith
      exact mul_le_of_le_one_right (div_nonneg (zOutBound_pos n).le zMinConst_pos.le) hexp
    have h_g0_norm_int : Integrable (fun θ : EuclideanSpace ℝ (Fin 1) ↦
        multivariateGaussianPDFReal μ_post cov_post θ * |θ.ofLp 0|) volume := by
      have h_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦
          multivariateGaussianPDFReal μ_post cov_post θ * |θ.ofLp 0|) =
          fun θ ↦ ‖θ‖ * (multivariateGaussianPDF μ_post cov_post θ).toReal := by
        ext θ; rw [toReal_multivariateGaussianPDF, finOne_norm_eq_abs', mul_comm]
      rw [h_eq]
      have h_int := integrable_norm_rpow_multivariateGaussian μ_post hcov.posSemidef zero_le_one
      rw [multivariateGaussian_eq_withDensity hcov μ_post,
        integrable_withDensity_iff (measurable_multivariateGaussianPDF μ_post cov_post)
          (ae_of_all _ fun θ ↦ multivariateGaussianPDF_lt_top μ_post cov_post θ)] at h_int
      exact h_int.congr (ae_of_all _ fun θ ↦ by simp [Real.rpow_one])
    have h_pt_comp : ∀ θ ∈ I23ᶜ,
        powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) θ * |θ.ofLp 0| ≤
        c_ratio * (multivariateGaussianPDFReal μ_post cov_post θ * |θ.ofLp 0|) := by
      intro θ hθ
      have hZ_ge := normalizedPerturbedModel_normConst_ge_zMin (n := n) hω
      have h_num_nn : 0 ≤ normPeakConst n ^ (1 / 2 : ℝ) *
          (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) :=
        mul_nonneg (Real.rpow_nonneg (normPeakConst_pos n).le _)
          (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (hReg.2.2.2.1 θ (mem_univ θ)))
      have h_div : normPeakConst n ^ (1 / 2 : ℝ) *
          (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) /
          powerPosteriorNormConst (normalizedPerturbedModel n ω) gaussianLocationPrior
            Set.univ (1 / 2) ≤
          normPeakConst n ^ (1 / 2 : ℝ) *
            (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) /
            zMinConst :=
        div_le_div_of_nonneg_left h_num_nn zMinConst_pos hZ_ge
      have h_eq_num : normPeakConst n ^ (1 / 2 : ℝ) *
          (Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) *
            gaussianLocationPrior θ) / zMinConst =
          c_ratio * multivariateGaussianPDFReal μ_post cov_post θ := by
        rw [show ((n : ℝ) + 4) = τ from rfl, exp_quad_rpow_half_mul_prior hτ ω θ]
        dsimp only [c_ratio, zOutBound, s, τ]; ring
      have h_div' : powerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) θ ≤ c_ratio * multivariateGaussianPDFReal μ_post cov_post θ := by
        rw [powerPosteriorDensity_apply_of_mem (mem_univ _), normalizedPerturbedModel_of_not_I23 hθ,
          Real.mul_rpow (normPeakConst_pos n).le (Real.exp_pos _).le, mul_assoc]
        exact h_div.trans_eq (by rw [show τ = (n : ℝ) + 4 from rfl]; exact h_eq_num)
      exact (mul_le_mul_of_nonneg_right h_div' (abs_nonneg (θ.ofLp 0))).trans_eq
        (mul_assoc _ _ _)
    have h_g0_int_val : ∫ θ, multivariateGaussianPDFReal μ_post cov_post θ * |θ.ofLp 0|
        ∂volume ≤ (1 / 2 : ℝ) + 1 := by
      have h_eq_gauss : (∫ θ, multivariateGaussianPDFReal μ_post cov_post θ * |θ.ofLp 0|
          ∂volume) = ∫ θ, ‖θ‖ ∂(multivariateGaussian μ_post cov_post) := by
        have h_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦
            multivariateGaussianPDFReal μ_post cov_post θ * |θ.ofLp 0|) =
            fun θ ↦ multivariateGaussianPDFReal μ_post cov_post θ • ‖θ‖ := by
          ext θ; rw [finOne_norm_eq_abs', smul_eq_mul]
        rw [h_eq, integral_mul_multivariateGaussianPDFReal μ_post hcov]
      have h_eq_1d : ∫ θ, ‖θ‖ ∂(multivariateGaussian μ_post cov_post) =
          ∫ x : ℝ, |x| ∂gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹)) := by
        have h_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖) = fun θ ↦ |θ.ofLp 0| :=
          funext finOne_norm_eq_abs'
        have h_map_int : ∫ x : ℝ, |x| ∂((multivariateGaussian μ_post cov_post).map
            (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ.ofLp 0)) =
            ∫ θ, |θ.ofLp 0| ∂(multivariateGaussian μ_post cov_post) :=
          integral_map (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.aemeasurable
            (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ |x|) _)
        rw [h_eq, ← h_map_int, multivariateGaussian_map_coord0 μ_post hs]
      have h_1d_le : ∫ x : ℝ, |x| ∂gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹)) ≤
          (1 / 2 : ℝ) + 1 := by
        have hmem1 : MemLp id ((1 : ℕ) : ℝ≥0∞)
            (gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹))) := by
          simpa using memLp_id_gaussianReal' 1 (by simp)
        have hint_abs : Integrable (fun x : ℝ ↦ |x|)
            (gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹))) := by
          simpa [Real.norm_eq_abs] using hmem1.integrable_norm_pow (by decide : 1 ≠ 0)
        have hint_sq : Integrable (fun x : ℝ ↦ (x - μ_post.ofLp 0) ^ 2)
            (gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹))) := by
          have hmem2 : MemLp id ((2 : ℕ) : ℝ≥0∞)
              (gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹))) :=
            memLp_id_gaussianReal' 2 (ENNReal.natCast_ne_top 2)
          exact ((hmem2.sub (memLp_const (μ_post.ofLp 0))).integrable_norm_pow
            (by decide : 2 ≠ 0)).congr (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
        have hint_rhs : Integrable (fun x : ℝ ↦
            (1 / 2 : ℝ) + (1 / 2 : ℝ) * (x - μ_post.ofLp 0) ^ 2 + |μ_post.ofLp 0|)
            (gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹))) :=
          ((integrable_const (1 / 2 : ℝ)).add (hint_sq.const_mul (1 / 2 : ℝ))).add
            (integrable_const _)
        have h_mono_1d := integral_mono hint_abs hint_rhs fun x ↦ by
          have h_tri : |x| ≤ |x - μ_post.ofLp 0| + |μ_post.ofLp 0| := by
            simpa [sub_add_cancel] using abs_add_le (x - μ_post.ofLp 0) (μ_post.ofLp 0)
          have h_sq_trick : |x - μ_post.ofLp 0| ≤
              (1 / 2 : ℝ) + (1 / 2 : ℝ) * (x - μ_post.ofLp 0) ^ 2 := by
            nlinarith [sq_nonneg (1 - |x - μ_post.ofLp 0|), sq_abs (x - μ_post.ofLp 0)]
          linarith
        have hm2_eq : ∫ x : ℝ, (x - μ_post.ofLp 0) ^ 2 ∂gaussianReal (μ_post.ofLp 0)
            (Real.toNNReal (s⁻¹)) = s⁻¹ := by
          have hmem2 : MemLp id ((2 : ℕ) : ℝ≥0∞)
              (gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹))) :=
            memLp_id_gaussianReal' 2 (ENNReal.natCast_ne_top 2)
          have hvar := variance_id_gaussianReal (μ := μ_post.ofLp 0) (v := Real.toNNReal (s⁻¹))
          rw [variance_eq_integral hmem2.aestronglyMeasurable.aemeasurable] at hvar
          simpa [Real.coe_toNNReal _ (inv_nonneg.mpr hs.le), integral_id_gaussianReal] using hvar
        have h_rhs_val : ∫ x : ℝ,
            ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (x - μ_post.ofLp 0) ^ 2 + |μ_post.ofLp 0|)
              ∂gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹)) =
            (1 + s⁻¹) / 2 + |μ_post.ofLp 0| := by
          have h_mul1 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - μ_post.ofLp 0) ^ 2)
              (gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹))) := hint_sq.const_mul (1 / 2 : ℝ)
          have h_add1 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (x - μ_post.ofLp 0) ^ 2)
              (gaussianReal (μ_post.ofLp 0) (Real.toNNReal (s⁻¹))) :=
            (integrable_const (1 / 2 : ℝ)).add h_mul1
          rw [integral_add h_add1 (integrable_const |μ_post.ofLp 0|),
            integral_add (integrable_const (1 / 2 : ℝ)) h_mul1,
            integral_const_mul, integral_const, integral_const, hm2_eq]
          simp only [probReal_univ, one_smul]; ring
        have hs_inv_le_one : s⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; dsimp only [s, τ]; linarith
        have h_mu_le_half : |μ_post.ofLp 0| ≤ 1 / 2 := by
          dsimp only [μ_post]; simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
          have hratio_le : τ * (1 / 2 : ℝ) / s ≤ 1 := by
            rw [div_le_one hs]; dsimp only [s]; linarith
          have hratio_nn : 0 ≤ τ * (1 / 2 : ℝ) / s := by positivity
          have h_abs_w : |ω.ofLp 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
          rw [abs_of_nonneg hratio_nn]; nlinarith
        linarith
      linarith
    have h_m_out := setIntegral_mono_on h_abs_int
      (h_g0_norm_int.const_mul c_ratio).integrableOn measurableSet_I23.compl h_pt_comp
    rw [integral_const_mul] at h_m_out
    have h_to_univ : ∫ θ in I23ᶜ, multivariateGaussianPDFReal μ_post cov_post θ * |θ.ofLp 0|
        ∂volume ≤ ∫ θ, multivariateGaussianPDFReal μ_post cov_post θ * |θ.ofLp 0| ∂volume :=
      setIntegral_le_integral h_g0_norm_int (ae_of_all _ fun θ ↦
        mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) (abs_nonneg _))
    have h_prod_le : c_ratio * ∫ θ, multivariateGaussianPDFReal μ_post cov_post θ * |θ.ofLp 0|
        ∂volume ≤ ((1 / 2 : ℝ) + 1) * (zOutBound n / zMinConst) := by
      have h_mul := mul_le_mul hc_ratio_le h_g0_int_val
        (integral_nonneg fun θ ↦ mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
          (abs_nonneg _))
        (div_nonneg (zOutBound_pos n).le zMinConst_pos.le)
      linarith
    have h_m_mul := mul_le_mul_of_nonneg_left h_to_univ hc_ratio_nn
    linarith
  linarith

/-- **Counterexample to pointwise-in-$n$ Assumption `(A3)`** (`conference_101719.tex:105-109`):
there exists a regular 1-dimensional statistical model of normalized probability densities
($\forall n\,\theta, \int_\omega f_n(\omega, \theta)\,d\omega = 1$, well-specified at $\theta^* = 0$
with $P_{0,n} = \mathcal{N}(0, (n+4)^{-1} I_1)$) satisfying `(A0)`–`(A2)` (with
$\hat{\theta}^{ML}_n(\omega) = \omega$ the exact unique global maximizer of $f_n(\omega, \cdot)$
for all $n, \omega$) and pointwise-in-$n$ finiteness of the expected $k_0(1+\gamma)$-th scaled
$\alpha$-posterior moment ($k_0 = 2, \gamma = 1$), yet Theorem 1 ($k = 1$), Theorem 2, and
$\sqrt{n}$-posterior concentration (Eq. 3) all fail. -/
theorem erratum_assumptionA3_pointwise_counterexample :
    let P₀ : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun n ↦ multivariateGaussian 0 ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := gaussianLocationPrior
    let θHat : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      gaussianLocationMLE
    let f : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun n ω θ ↦
        if θ.ofLp 0 ∈ Set.Icc (2 : ℝ) 3 then
          (1 / 2 : ℝ) * multivariateGaussianPDFReal θ
              ((1 / (4 * ((n : ℝ) + 4))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω +
            (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0)
        else
          multivariateGaussianPDFReal θ
            ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω
    (∀ n θ, ∫ ω, f n ω θ ∂volume = 1) ∧
      IsRegularStatisticalModel f π Set.univ (1 / 2) ∧
      AssumptionA0 P₀ Set.univ θHat 0 1 ∧
      AssumptionA1 π Set.univ 0 ∧
      AssumptionA2 P₀ f θHat 0 1 ∧
      (∀ n ω θ, θ ≠ θHat n ω → f n ω θ < f n ω (θHat n ω)) ∧
      (∀ n ω, Integrable (fun h ↦ ‖h‖ ^ ((2 : ℕ) * (1 + (1 : ℝ))) *
        scaledPowerPosteriorDensity (f n ω) π Set.univ (1 / 2) n 0 h) volume) ∧
      (∀ n, Integrable (fun ω ↦ ∫ h, ‖h‖ ^ ((2 : ℕ) * (1 + (1 : ℝ))) *
        scaledPowerPosteriorDensity (f n ω) π Set.univ (1 / 2) n 0 h ∂volume) (P₀ n)) ∧
      ¬ Tendsto (fun n ↦ (P₀ n).real
        {ω | (1 : ℝ) < ∫ h, tensorOneNorm 1 h *
          |scaledPowerPosteriorDensity (f n ω) π Set.univ (1 / 2) n 0 h -
            scaledLimitingGaussianDensity (1 / 2) n (θHat n ω) 0 1 h| ∂volume})
        atTop (𝓝 0) ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1)) ↦
          Real.sqrt (n : ℝ) • (bayesEstimator (f n ω) π Set.univ (1 / 2) - 0))
        atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) P₀
        (multivariateGaussian 0 1) ∧
      ¬ Tendsto (fun n ↦ ∫ ω,
        (∫ h in {h : EuclideanSpace ℝ (Fin 1) | Real.sqrt n / 2 < ‖h‖},
          scaledPowerPosteriorDensity (f n ω) π Set.univ (1 / 2) n 0 h ∂volume) ∂(P₀ n))
        atTop (𝓝 0) := by
  intro P₀ π θHat f
  have hP₀_eq : P₀ = scaledGaussianLaw := funext fun n ↦ (scaledGaussianLaw_def n).symm
  have hf_eq : f = normalizedPerturbedModel :=
    funext fun n ↦ funext fun ω ↦ funext fun θ ↦ (normalizedPerturbedModel_def n ω θ).symm
  rw [hf_eq]
  have hUnit := normalizedPerturbedModel_integral_eq_one
  have hReg := normalizedPerturbedModel_isRegular
  have hA0 := scaledGaussianLaw_assumptionA0
  have hA1 := gaussianLocation_joint_regular_model.2.2.1
  have hA2 := normalizedPerturbedModel_assumptionA2
  have h_pt_A3_in : ∀ n ω, Integrable (fun h ↦ ‖h‖ ^ ((2 : ℕ) * (1 + (1 : ℝ))) *
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) π Set.univ (1 / 2) n 0 h)
      volume :=
    fun n ω ↦ (normalizedPerturbedModel_pointwise_A3 n).1 ω
  have h_pt_A3_out : ∀ n, Integrable (fun ω ↦ ∫ h, ‖h‖ ^ ((2 : ℕ) * (1 + (1 : ℝ))) *
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) π Set.univ (1 / 2) n 0 h
        ∂volume) (scaledGaussianLaw n) :=
    fun n ↦ (normalizedPerturbedModel_pointwise_A3 n).2
  have h_ev_large : ∀ᶠ n : ℕ in atTop, zOutBound n ≤ zMinConst / 3 :=
    zOutBound_tendsto.eventually (eventually_le_nhds (by positivity [zMinConst_pos]))
  have h_ev_prob : ∀ᶠ n : ℕ in atTop, (3 / 4 : ℝ) < (scaledGaussianLaw n).real
      {ω : EuclideanSpace ℝ (Fin 1) | ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} :=
    scaledGaussianLaw_prob_Icc_half_tendsto.eventually
      (eventually_gt_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  have h_not_thm1 : ¬ Tendsto (fun n ↦ (scaledGaussianLaw n).real
      {ω | (1 : ℝ) < ∫ h, tensorOneNorm 1 h *
        |scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) π Set.univ (1 / 2) n 0 h -
          scaledLimitingGaussianDensity (1 / 2) n (θHat n ω) 0 1 h| ∂volume})
      atTop (𝓝 0) := by
    intro h_tend
    let C₀ : ℝ := 2 * ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ∂
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        ((1 / 2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)
    have h_n_big : ∀ᶠ n : ℕ in atTop, 1 + C₀ < Real.sqrt n / 2 :=
      (tendsto_sqrt_natCast_atTop.atTop_div_const zero_lt_two).eventually
        (eventually_gt_atTop (1 + C₀))
    obtain ⟨n, hn, h_n_large, h_prob_gt, h_sqrt_big, h_small_prob⟩ :=
      (eventually_ge_atTop 1 |>.and (h_ev_large.and (h_ev_prob.and (h_n_big.and
        (h_tend.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))))))).exists
    have h_sub : {ω : EuclideanSpace ℝ (Fin 1) | ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} ⊆
        {ω | (1 : ℝ) < ∫ h, tensorOneNorm 1 h *
          |scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) π Set.univ (1 / 2) n 0 h -
            scaledLimitingGaussianDensity (1 / 2) n (θHat n ω) 0 1 h| ∂volume} := by
      intro ω hω
      rw [mem_ofPred_eq]
      have h_φ_1_int : Integrable (fun h ↦ ‖h‖ ^ (1 : ℝ) *
          scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) π Set.univ (1 / 2) n 0 h)
          volume :=
        integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le hReg hn ω 0 zero_le_one
          (by norm_num : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) * (1 + (1 : ℝ))) (h_pt_A3_in n ω)
      have h_ψ_1_int : Integrable (fun h ↦ ‖h‖ ^ (1 : ℝ) *
          scaledLimitingGaussianDensity (1 / 2) n (θHat n ω) 0 1 h) volume :=
        integrable_norm_rpow_mul_scaledLimitingGaussianDensity (by norm_num) n (θHat n ω) 0
          Matrix.PosDef.one zero_le_one
      have h_abs_int : Integrable (fun h ↦ ‖h‖ ^ (1 : ℝ) *
          |scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) π Set.univ (1 / 2) n 0 h -
            scaledLimitingGaussianDensity (1 / 2) n (θHat n ω) 0 1 h|) volume :=
        integrable_norm_rpow_mul_abs_sub_densities hReg n ω (θHat n ω) 0 Matrix.PosDef.one
          zero_le_one h_φ_1_int
      have h_tn_eq : ∀ h : EuclideanSpace ℝ (Fin 1), tensorOneNorm 1 h = ‖h‖ ^ (1 : ℝ) :=
        fun h ↦ by rw [tensorOneNorm_one, Fin.sum_univ_one, Real.rpow_one, finOne_norm_eq_abs']
      have h_rev_tri : ∀ h : EuclideanSpace ℝ (Fin 1),
          ‖h‖ ^ (1 : ℝ) * scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
              π Set.univ (1 / 2) n 0 h -
            ‖h‖ ^ (1 : ℝ) * scaledLimitingGaussianDensity (1 / 2) n (θHat n ω) 0 1 h ≤
          tensorOneNorm 1 h *
            |scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) π Set.univ (1 / 2) n 0 h -
              scaledLimitingGaussianDensity (1 / 2) n (θHat n ω) 0 1 h| := fun h ↦ by
        rw [h_tn_eq h, ← mul_sub]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (norm_nonneg h) _)
      have h_mono := integral_mono (h_φ_1_int.sub h_ψ_1_int)
        (by simpa only [h_tn_eq] using h_abs_int) h_rev_tri
      dsimp only [Pi.sub_apply] at h_mono
      rw [integral_sub h_φ_1_int h_ψ_1_int] at h_mono
      have h_φ_lb : (3 / 2 : ℝ) * Real.sqrt n ≤ ∫ h, ‖h‖ ^ (1 : ℝ) *
          scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
            π Set.univ (1 / 2) n 0 h ∂volume := by
        let J : Set (EuclideanSpace ℝ (Fin 1)) :=
          {h : EuclideanSpace ℝ (Fin 1) | (Real.sqrt n)⁻¹ • h ∈ I23}
        have hJ_meas : MeasurableSet J :=
          measurableSet_I23.preimage (continuous_const_smul _).measurable
        have h_dens_int : IntegrableOn (fun h ↦
            scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) π Set.univ (1 / 2) n 0 h)
            J volume :=
          (integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le hReg hn ω 0 le_rfl
            (by norm_num : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) * (1 + (1 : ℝ)))
            (h_pt_A3_in n ω) |>.congr (ae_of_all _ fun h ↦ by dsimp only [π]; simp)).integrableOn
        have h_pt : ∀ h ∈ J, (2 * Real.sqrt n) *
            scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) π Set.univ (1 / 2) n 0 h ≤
            ‖h‖ ^ (1 : ℝ) *
              scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
                π Set.univ (1 / 2) n 0 h := by
          intro h hh
          have hh' : (Real.sqrt n)⁻¹ • h ∈ I23 := hh
          rw [I23_def] at hh'
          have h_norm_ge : 2 * Real.sqrt n ≤ ‖h‖ ^ (1 : ℝ) := by
            rw [Real.rpow_one, finOne_norm_eq_abs']
            have h_coord : (Real.sqrt n)⁻¹ * h.ofLp 0 = ((Real.sqrt n)⁻¹ • h).ofLp 0 := rfl
            have h_ge2 : 2 ≤ (Real.sqrt n)⁻¹ * h.ofLp 0 := by rw [h_coord]; exact hh'.1
            have h_ge_sqrt : 2 * Real.sqrt n ≤ h.ofLp 0 := by
              have h_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
              have h_mul := mul_le_mul_of_nonneg_right h_ge2 h_sqrt_pos.le
              rwa [show (Real.sqrt n)⁻¹ * h.ofLp 0 * Real.sqrt n = h.ofLp 0 by
                field_simp [h_sqrt_pos.ne']] at h_mul
            exact le_trans h_ge_sqrt (le_abs_self _)
          exact mul_le_mul_of_nonneg_right h_norm_ge (normalizedPerturbedModel_scaled_nonneg n ω h)
        have h_mono_J := setIntegral_mono_on (h_dens_int.const_mul (2 * Real.sqrt n))
          h_φ_1_int.integrableOn hJ_meas h_pt
        rw [integral_const_mul] at h_mono_J
        dsimp only [π] at h_mono_J
        rw [normalizedPerturbedModel_scaled_I23_eq hn ω] at h_mono_J
        have h_p_ge := normalizedPerturbedModel_I23_prob_ge h_n_large hω
        have h_set_lb : (3 / 2 : ℝ) * Real.sqrt n ≤ ∫ h in J, ‖h‖ ^ (1 : ℝ) *
            scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
              π Set.univ (1 / 2) n 0 h ∂volume := by
          dsimp only [π]; nlinarith [Real.sqrt_nonneg n]
        have h_to_univ : ∫ h in J, ‖h‖ ^ (1 : ℝ) *
            scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
              π Set.univ (1 / 2) n 0 h ∂volume ≤
            ∫ h, ‖h‖ ^ (1 : ℝ) *
              scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
                π Set.univ (1 / 2) n 0 h ∂volume :=
          setIntegral_le_integral h_φ_1_int (ae_of_all _ fun h ↦
            mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
              (normalizedPerturbedModel_scaled_nonneg n ω h))
        linarith
      have h_ψ_ub : ∫ h, ‖h‖ ^ (1 : ℝ) *
          scaledLimitingGaussianDensity (1 / 2) n (θHat n ω) 0 1 h ∂volume ≤
          Real.sqrt n + C₀ := by
        have hΔ : ‖Real.sqrt n • (θHat n ω - 0)‖ ≤ Real.sqrt n / 2 := by
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n), finOne_norm_eq_abs']
          have h_abs : |ω.ofLp 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
          dsimp only [θHat]; rw [gaussianLocationMLE_def]; nlinarith [Real.sqrt_nonneg n]
        have h_bd := integral_norm_rpow_mul_scaledLimitingGaussianDensity_le
          (by norm_num : (0 : ℝ) < 1 / 2) n (θHat n ω) 0 Matrix.PosDef.one zero_le_one hΔ
        simp only [Real.rpow_one] at h_bd ⊢
        dsimp only [C₀]; linarith
      linarith
    have h_le := measureReal_mono h_sub (measure_ne_top (scaledGaussianLaw n) _)
    linarith
  have h_not_thm2 : ¬ TendstoInDistribution
      (fun (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1)) ↦
        Real.sqrt (n : ℝ) • (bayesEstimator (normalizedPerturbedModel n ω) π Set.univ (1 / 2) - 0))
      atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) scaledGaussianLaw
      (multivariateGaussian 0 1) := by
    refine not_tendstoInDistribution_gaussian_of_norm_ge fun C ↦ ?_
    have h_sqrt_gt : ∀ᶠ n : ℕ in atTop, C < Real.sqrt n :=
      tendsto_sqrt_natCast_atTop.eventually (eventually_gt_atTop C)
    have h_tail_small : Tendsto (fun n : ℕ ↦
        ((1 / 2 : ℝ) + 1) * (zOutBound n / zMinConst)) atTop (𝓝 0) := by
      simpa using (zOutBound_tendsto.div_const zMinConst).const_mul ((1 / 2 : ℝ) + 1)
    have h_ev_tail : ∀ᶠ n : ℕ in atTop,
        ((1 / 2 : ℝ) + 1) * (zOutBound n / zMinConst) ≤ 1 / 2 :=
      h_tail_small.eventually (eventually_le_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 1, h_ev_large, h_ev_prob, h_sqrt_gt, h_ev_tail] with
      n _ h_large h_prob h_C_lt h_tail_le
    have h_sub : {ω : EuclideanSpace ℝ (Fin 1) | ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} ⊆
        {ω | C < ‖Real.sqrt (n : ℝ) •
          (bayesEstimator (normalizedPerturbedModel n ω) π Set.univ (1 / 2) - 0)‖} := by
      intro ω hω
      rw [mem_ofPred_eq, sub_zero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n),
        finOne_norm_eq_abs']
      have h_coord_ge := normalizedPerturbedModel_bayesEstimator_coord_ge h_large h_tail_le hω
      have h_abs_ge : (1 : ℝ) ≤
          |(bayesEstimator (normalizedPerturbedModel n ω) π Set.univ (1 / 2)).ofLp 0| :=
        le_trans h_coord_ge (le_abs_self _)
      calc C < Real.sqrt n := h_C_lt
        _ ≤ Real.sqrt n * |(bayesEstimator (normalizedPerturbedModel n ω)
            π Set.univ (1 / 2)).ofLp 0| := le_mul_of_one_le_right (Real.sqrt_nonneg n) h_abs_ge
    have h_mono := measureReal_mono h_sub (measure_ne_top (scaledGaussianLaw n) _)
    linarith
  have h_not_post_conc : ¬ Tendsto (fun n ↦ ∫ ω,
      (∫ h in {h : EuclideanSpace ℝ (Fin 1) | Real.sqrt n / 2 < ‖h‖},
        scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
          π Set.univ (1 / 2) n 0 h ∂volume)
      ∂(scaledGaussianLaw n)) atTop (𝓝 0) := by
    intro h_tend
    obtain ⟨n, hn, h_n_large, h_prob_gt, h_int_lt⟩ :=
      (eventually_ge_atTop 1 |>.and (h_ev_large.and (h_ev_prob.and
        (h_tend.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))))).exists
    let E : Set (EuclideanSpace ℝ (Fin 1)) :=
      {ω : EuclideanSpace ℝ (Fin 1) | ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    have hE_meas : MeasurableSet E :=
      measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    let J : Set (EuclideanSpace ℝ (Fin 1)) :=
      {h : EuclideanSpace ℝ (Fin 1) | (Real.sqrt n)⁻¹ • h ∈ I23}
    have hJ_sub : J ⊆ {h : EuclideanSpace ℝ (Fin 1) | Real.sqrt n / 2 < ‖h‖} := by
      intro h hh
      rw [mem_ofPred_eq, finOne_norm_eq_abs']
      have hh' : (Real.sqrt n)⁻¹ • h ∈ I23 := hh
      rw [I23_def] at hh'
      have h_coord : (Real.sqrt n)⁻¹ * h.ofLp 0 = ((Real.sqrt n)⁻¹ • h).ofLp 0 := rfl
      have h_ge2 : 2 ≤ (Real.sqrt n)⁻¹ * h.ofLp 0 := by rw [h_coord]; exact hh'.1
      have h_sqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have h_ge_sqrt : 2 * Real.sqrt n ≤ h.ofLp 0 := by
        have h_mul := mul_le_mul_of_nonneg_right h_ge2 h_sqrt_pos.le
        rwa [show (Real.sqrt n)⁻¹ * h.ofLp 0 * Real.sqrt n = h.ofLp 0 by
          field_simp [h_sqrt_pos.ne']] at h_mul
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have h_dens_int : ∀ ω, Integrable (scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
        π Set.univ (1 / 2) n 0) volume := fun ω ↦ by
      simpa using integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le hReg hn ω 0 le_rfl
        (by norm_num : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) * (1 + (1 : ℝ))) (h_pt_A3_in n ω)
    have h_tail_ge_on_E : ∀ ω ∈ E, (3 / 4 : ℝ) ≤
        ∫ h in {h : EuclideanSpace ℝ (Fin 1) | Real.sqrt n / 2 < ‖h‖},
          scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
            π Set.univ (1 / 2) n 0 h ∂volume := by
      intro ω hω
      have h_set_mono := setIntegral_mono_set (h_dens_int ω).integrableOn
        (ae_of_all _ fun h ↦ normalizedPerturbedModel_scaled_nonneg n ω h)
        (Eventually.of_forall hJ_sub)
      dsimp only [π] at h_set_mono ⊢
      rw [normalizedPerturbedModel_scaled_I23_eq hn ω] at h_set_mono
      have h_p := normalizedPerturbedModel_I23_prob_ge h_n_large hω
      linarith
    have h_outer_int : Integrable (fun ω ↦
        ∫ h in {h : EuclideanSpace ℝ (Fin 1) | Real.sqrt n / 2 < ‖h‖},
          scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
            π Set.univ (1 / 2) n 0 h ∂volume) (scaledGaussianLaw n) := by
      have h_meas : Measurable (fun ω ↦
          ∫ h in {h : EuclideanSpace ℝ (Fin 1) | Real.sqrt n / 2 < ‖h‖},
            scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
              π Set.univ (1 / 2) n 0 h ∂volume) :=
        (StronglyMeasurable.integral_prod_right'
          (ν := volume.restrict {h : EuclideanSpace ℝ (Fin 1) | Real.sqrt n / 2 < ‖h‖})
          (measurable_joint_scaled_normalizedPerturbedModel n).stronglyMeasurable).measurable
      refine (integrable_const (1 : ℝ)).mono' h_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have h_nn : 0 ≤ ∫ h in {h : EuclideanSpace ℝ (Fin 1) | Real.sqrt n / 2 < ‖h‖},
          scaledPowerPosteriorDensity (normalizedPerturbedModel n ω)
            π Set.univ (1 / 2) n 0 h ∂volume :=
        setIntegral_nonneg (isOpen_lt continuous_const continuous_norm).measurableSet fun h _ ↦
          normalizedPerturbedModel_scaled_nonneg n ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
      exact (setIntegral_le_integral (h_dens_int ω)
        (ae_of_all _ fun h ↦ normalizedPerturbedModel_scaled_nonneg n ω h)).trans_eq
        (integral_scaledPowerPosteriorDensity_eq_one hn MeasurableSet.univ
          (((isRegularStatisticalModel_def ..).mp hReg).2.2.2.2.2.2.2 n ω) 0)
    have h_const_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (3 / 4 : ℝ))
        E (scaledGaussianLaw n) :=
      integrableOn_const (hs := measure_ne_top (scaledGaussianLaw n) E)
    have h_lb_E := setIntegral_mono_on h_const_int h_outer_int.integrableOn hE_meas h_tail_ge_on_E
    have h_to_univ := setIntegral_le_integral (s := E) h_outer_int (ae_of_all _ fun ω ↦
      setIntegral_nonneg (isOpen_lt continuous_const continuous_norm).measurableSet fun h _ ↦
        normalizedPerturbedModel_scaled_nonneg n ω h)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h_lb_E
    have h_E_prob : (3 / 4 : ℝ) < (scaledGaussianLaw n).real E := h_prob_gt
    nlinarith
  have hP₀_n : ∀ n, P₀ n = scaledGaussianLaw n := fun n ↦ (scaledGaussianLaw_def n).symm
  have h_not_thm2' : ¬ TendstoInDistribution
      (fun (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1)) ↦
        Real.sqrt (n : ℝ) • (bayesEstimator (normalizedPerturbedModel n ω) π Set.univ (1 / 2) - 0))
      atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) P₀
      (multivariateGaussian 0 1) := by
    intro h
    apply h_not_thm2
    convert h using 1; exact hP₀_eq.symm
  exact ⟨hUnit, hReg, by convert hA0, hA1, by convert hA2,
    normalizedPerturbedModel_unique_mle, h_pt_A3_in,
    by simpa only [hP₀_n] using h_pt_A3_out,
    by simpa only [hP₀_n] using h_not_thm1,
    h_not_thm2',
    by simpa only [hP₀_n] using h_not_post_conc⟩

end PointwiseA3Counterexample

end Papers.arxiv_2310_07900
