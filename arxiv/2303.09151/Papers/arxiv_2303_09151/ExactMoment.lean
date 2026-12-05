module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung-Joo Moon, Chan-Byoung Chae,
   Mohamed-Slim Alouini, "Performance Analysis of Passive Retro-Reflector Based Tracking in
   Free-Space Optical Communications with Pointing Errors", arXiv:2303.09151 (v1),
   https://arxiv.org/abs/2303.09151, DOI: https://doi.org/10.1109/TVT.2023.3255894. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09151.MomentMatching

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Exact Joint Pointing-Loss Moment (Section III-B and Appendix A)

This module formalizes the polar-coordinate expectation bridge, Section III-B (`\label{exactm}`,
Theorem 1 `\label{theo1}`), and Appendix A of `arXiv:2303.09151v1` under
standard Lean axioms:

* **Polar-Coordinate Gaussian Expectation Bridge (`Eq. (26)`)**:
  `integral_beamDisplacementMeasure_zero_eq_polar` transforms expectations under the centered
  isotropic bivariate Gaussian beam-displacement measure `beamDisplacementMeasure σ_s 0`
  ($\mathcal{N}(\mathbf{0}, \sigma_s^2 I_2)$) on `EuclideanSpace ℝ (Fin 2)` into iterated polar
  integrals $\int_0^{2\pi} \int_0^\infty f(\delta \cos\theta, \delta \sin\theta)
  \frac{\delta}{2\pi \sigma_s^2} e^{-\delta^2 / (2\sigma_s^2)}\, d\delta\, d\theta$.
  `integral_prod_gaussianBeamPointingLoss_eq_jointPointingMomentIntegral` instantiates this
  bridge to equate the Gaussian expectation
  $\mathbb{E}[\prod_{i=1}^{n_0} Z_{m_i}(\mathbf{s}_{m_i} + \mathbf{d})]$ with the polar double
  integral `jointPointingMomentIntegral` (Eq. (26)).
* **Appendix A Intermediate Fubini Factorization (`Eq. (32)`)**:
  `prod_gaussianBeamPointingLoss_polar`, `integral_exp_neg_sum_cos_eq_two_pi_besselI_zero`, and
  `jointPointingMomentIntegral_eq_iterated_proof` factor out the radial Gaussian kernel and
  evaluate the inner angular integral via the modified Bessel function of the first kind $I_0$.
* **Theorem 1 (`\label{theo1}`, `Eq. (27)`)**:
  `jointPointingMomentIntegral_eq_exact` and `integral_prod_gaussianBeamPointingLoss_eq_exact`
  establish the exact single-integral radial Bessel-$I_0$ formula for the joint pointing-loss
  moment $E[Z_{m_1} Z_{m_2} \cdots Z_{m_{n_0}}]$.

## Main declarations

* `Papers.arxiv_2303_09151.jointPointingMomentIntegral`: polar double-integral representation
  of $E[Z_{m_1} \cdots Z_{m_{n_0}}]$ (Eq. (26)).
* `Papers.arxiv_2303_09151.jointPointingK`: resultant spatial-phase parameter $K$ in Theorem 1.
* `Papers.arxiv_2303_09151.integral_beamDisplacementMeasure_zero_eq_polar`: polar-coordinate
  change-of-variables bridge for expectations under `beamDisplacementMeasure σ_s 0`.
* `Papers.arxiv_2303_09151.integral_prod_gaussianBeamPointingLoss_eq_jointPointingMomentIntegral`:
  equivalence between the bivariate Gaussian joint pointing-loss expectation and
  `jointPointingMomentIntegral` (Eq. (26)).
* `Papers.arxiv_2303_09151.prod_gaussianBeamPointingLoss_polar`: polar factorization of the
  product of $n_0$ Gaussian beam pointing-loss factors.
* `Papers.arxiv_2303_09151.integral_exp_neg_sum_cos_eq_two_pi_besselI_zero`: angular integral
  of $\exp(-\sum_i \frac{4 s_i \delta \cos(\phi_i - \theta)}{w^2})$ as $2\pi I_0(K \delta)$.
* `Papers.arxiv_2303_09151.jointPointingMomentIntegral_eq_iterated_proof`: Appendix A Fubini
  factorization (Eq. (32)).
* `Papers.arxiv_2303_09151.jointPointingMomentIntegral_eq_exact`: polar Theorem 1 identity
  (Eq. (27)).
* `Papers.arxiv_2303_09151.integral_prod_gaussianBeamPointingLoss_eq_exact`: probabilistic
  Theorem 1 directly under `beamDisplacementMeasure σ_s 0` (Eq. (27)).
* `Papers.arxiv_2303_09151.integral_prod_gaussianBeamPointingLoss_indexed_eq_exact`: indexed
  CCR-selection variant of Theorem 1 for $m : \mathrm{Fin}\, n_0 \to \mathrm{Fin}\, M$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real NNReal ENNReal

namespace Papers.arxiv_2303_09151

/-! ### Polar Representation and Gaussian Expectation Bridge (`Eq. (26)`) -/

/-- Polar integral representation of the joint pointing-loss moment
$E[Z_{m_1} Z_{m_2} \cdots Z_{m_{n_0}}] = \int_0^{2\pi} \int_0^\infty \prod_{i=1}^{n_0} Z_{m_i}
  \cdot \frac{\delta}{2\pi \sigma_s^2} e^{-\frac{\delta^2}{2\sigma_s^2}}\, d\delta\, d\theta$
(`Eq. (26)`). -/
def jointPointingMomentIntegral {n_0 : ℕ} (A_0 w σ_s : ℝ) (s φ : Fin n_0 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    ∫ δ in Ioi (0 : ℝ),
      (∏ i : Fin n_0,
        gaussianBeamPointingLoss A_0 w
          (superpositionVec (polarVec (s i) (φ i)) (polarVec δ θ))) *
        (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2)))

theorem jointPointingMomentIntegral_def {n_0 : ℕ} (A_0 w σ_s : ℝ) (s φ : Fin n_0 → ℝ) :
    jointPointingMomentIntegral A_0 w σ_s s φ =
      ∫ θ in (0 : ℝ)..(2 * π),
        ∫ δ in Ioi (0 : ℝ),
          (∏ i : Fin n_0,
            gaussianBeamPointingLoss A_0 w
              (superpositionVec (polarVec (s i) (φ i)) (polarVec δ θ))) *
            (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2))) := by rfl

/-- Resultant spatial-phase parameter
$K = \sqrt{\left(\sum_{i=1}^{n_0} \frac{4 s_{m_i}\sin\phi_{m_i}}{w^2}\right)^2
  + \left(\sum_{i=1}^{n_0} \frac{4 s_{m_i}\cos\phi_{m_i}}{w^2}\right)^2}$
in Theorem 1. -/
def jointPointingK {n_0 : ℕ} (w : ℝ) (s φ : Fin n_0 → ℝ) : ℝ :=
  Real.sqrt
    ((∑ i : Fin n_0, 4 * s i * Real.sin (φ i) / w ^ 2) ^ 2 +
      (∑ i : Fin n_0, 4 * s i * Real.cos (φ i) / w ^ 2) ^ 2)

theorem jointPointingK_def {n_0 : ℕ} (w : ℝ) (s φ : Fin n_0 → ℝ) :
    jointPointingK w s φ =
      Real.sqrt
        ((∑ i : Fin n_0, 4 * s i * Real.sin (φ i) / w ^ 2) ^ 2 +
          (∑ i : Fin n_0, 4 * s i * Real.cos (φ i) / w ^ 2) ^ 2) := by rfl

theorem jointPointingK_nonneg {n_0 : ℕ} (w : ℝ) (s φ : Fin n_0 → ℝ) :
    0 ≤ jointPointingK w s φ :=
  Real.sqrt_nonneg _

/-- Polar-coordinate expectation bridge for the centered isotropic bivariate Gaussian beam
displacement measure $\mathbf{d} \sim \mathcal{N}(\mathbf{0}, \sigma_s^2 I_2)$: for any
$\sigma_s > 0$ and `beamDisplacementMeasure σ_s 0`-integrable function
$f : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2) \to \mathbb{R}$,
$\mathbb{E}[f(\mathbf{d})] = \int_0^{2\pi} \int_0^\infty f(\delta \cos\theta, \delta \sin\theta)
  \frac{\delta}{2\pi \sigma_s^2} e^{-\frac{\delta^2}{2\sigma_s^2}}\, d\delta\, d\theta$. -/
theorem integral_beamDisplacementMeasure_zero_eq_polar {σ_s : ℝ} (hσ : 0 < σ_s)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f (beamDisplacementMeasure σ_s 0)) :
    ∫ d, f d ∂beamDisplacementMeasure σ_s 0 =
      ∫ θ in (0 : ℝ)..(2 * π),
        ∫ δ in Ioi (0 : ℝ),
          f (polarVec δ θ) *
            (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2))) := by
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    TauCeti.Probability.multivariateGaussianPDF 0 (isotropicCovMatrix σ_s)
  have hmeas : beamDisplacementMeasure σ_s 0 = volume.withDensity ρ := by
    rw [beamDisplacementMeasure_def]
    exact TauCeti.Probability.multivariateGaussian_eq_withDensity
      (isotropicCovMatrix_posDef hσ.ne') 0
  have hf' : Integrable f (volume.withDensity ρ) := by rwa [← hmeas]
  have hρ_meas : Measurable ρ :=
    TauCeti.Probability.measurable_multivariateGaussianPDF 0 (isotropicCovMatrix σ_s)
  have hρ_lt : ∀ᵐ d ∂volume, ρ d < ⊤ :=
    Filter.Eventually.of_forall
      (TauCeti.Probability.multivariateGaussianPDF_lt_top 0 (isotropicCovMatrix σ_s))
  have hρ_toReal : ∀ d : EuclideanSpace ℝ (Fin 2), (ρ d).toReal = beamDisplacementPdf σ_s 0 d :=
    fun d ↦ by
      rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
        beamDisplacementPdf_eq_multivariateGaussianPDFReal hσ 0 d]
  have hh_int : Integrable (fun d ↦ beamDisplacementPdf σ_s 0 d * f d) volume := by
    have hf_vol := (MeasureTheory.integrable_withDensity_iff hρ_meas hρ_lt).mp hf'
    refine hf_vol.congr (Filter.Eventually.of_forall fun d ↦ ?_)
    dsimp only
    rw [hρ_toReal d, mul_comm]
  have hint_density :
      ∫ d, f d ∂beamDisplacementMeasure σ_s 0 =
        ∫ d, beamDisplacementPdf σ_s 0 d * f d ∂volume := by
    rw [hmeas, integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hρ_toReal d]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (@MeasurableEquiv.finTwoArrow ℝ _)
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have he_polar : ∀ δ θ : ℝ, e.symm (polarCoord.symm (δ, θ)) = polarVec δ θ := fun δ θ ↦ by
    ext i
    fin_cases i <;> simp [e, polarVec_def]
  let g : ℝ × ℝ → ℝ := fun p ↦ beamDisplacementPdf σ_s 0 (e.symm p) * f (e.symm p)
  have hg_int : Integrable g volume :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hh_int
  have hint_polar :
      ∫ d, beamDisplacementPdf σ_s 0 d * f d ∂volume =
        ∫ p in polarCoord.target, p.1 • g (polarCoord.symm p) := by
    rw [← he_mp.symm.integral_comp' (fun d ↦ beamDisplacementPdf σ_s 0 d * f d)]
    exact (integral_comp_polarCoord_symm g).symm
  have hint_target :
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (polarCoord.symm p)) polarCoord.target := by
    have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      polarCoord.open_target.measurableSet
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn g
    rw [polarCoord.symm_image_target_eq_source] at hiff
    have hint_abs := hiff.mp hg_int.integrableOn
    refine hint_abs.congr_fun (fun p hp ↦ ?_) polarCoord.open_target.measurableSet
    dsimp only
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  have hint_prod :
      Integrable (fun p : ℝ × ℝ ↦ p.1 • g (polarCoord.symm p))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
    change Integrable (fun p : ℝ × ℝ ↦ p.1 • g (polarCoord.symm p))
      ((volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) at hint_target
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_target
  have hint_swap :
      ∫ p in polarCoord.target, p.1 • g (polarCoord.symm p) =
        ∫ θ in Ioo (-π) π,
          ∫ δ in Ioi (0 : ℝ),
            f (polarVec δ θ) *
              (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2))) := by
    have hswap := MeasureTheory.integral_prod_symm
      (fun p : ℝ × ℝ ↦ p.1 • g (polarCoord.symm p)) hint_prod
    change ∫ p in (Ioi (0 : ℝ) ×ˢ Ioo (-π) π), p.1 • g (polarCoord.symm p) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, hswap]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
    dsimp [g]
    rw [he_polar δ θ, beamDisplacementPdf_def, sub_zero, norm_polarVec_sq]
    ring
  let F : ℝ → ℝ := fun θ ↦
    ∫ δ in Ioi (0 : ℝ),
      f (polarVec δ θ) * (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2)))
  have hF_per : Function.Periodic F (2 * π) := fun θ ↦ by
    dsimp [F]
    refine setIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
    have hvec : polarVec δ (θ + 2 * π) = polarVec δ θ := by
      simp only [polarVec_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hvec]
  have hint_shift : ∫ θ in Ioo (-π) π, F θ = ∫ θ in (0 : ℝ)..(2 * π), F θ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (-π : ℝ) ≤ π)]
    have hper := hF_per.intervalIntegral_add_eq (-π) 0
    have h1 : (-π : ℝ) + 2 * π = π := by ring
    have h2 : (0 : ℝ) + 2 * π = 2 * π := by ring
    rwa [h1, h2] at hper
  rw [hint_density, hint_polar, hint_swap]
  exact hint_shift

/-- **Eq. (26)**: Equivalence between the bivariate Gaussian
expectation of the $n_0$-fold pointing-loss product under
$\mathbf{d} \sim \mathcal{N}(\mathbf{0}, \sigma_s^2 I_2)$ and `jointPointingMomentIntegral`. -/
theorem integral_prod_gaussianBeamPointingLoss_eq_jointPointingMomentIntegral {n_0 : ℕ}
    (A_0 w : ℝ) {σ_s : ℝ} (hσ : 0 < σ_s) (s_vec : Fin n_0 → EuclideanSpace ℝ (Fin 2)) :
    ∫ d, (∏ i : Fin n_0,
        gaussianBeamPointingLoss A_0 w (superpositionVec (s_vec i) d))
      ∂beamDisplacementMeasure σ_s 0 =
      jointPointingMomentIntegral A_0 w σ_s (fun i ↦ ‖s_vec i‖) (fun i ↦ vecArg (s_vec i)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun d ↦
    ∏ i : Fin n_0, gaussianBeamPointingLoss A_0 w (superpositionVec (s_vec i) d)
  have : IsProbabilityMeasure (beamDisplacementMeasure σ_s 0) := by
    rw [beamDisplacementMeasure_def]
    infer_instance
  have hf_cont : Continuous f := by
    dsimp [f]
    simp_rw [gaussianBeamPointingLoss_def, superpositionVec_def]
    fun_prop
  have hf_bound : ∀ d : EuclideanSpace ℝ (Fin 2), ‖f d‖ ≤ |A_0| ^ n_0 := fun d ↦ by
    dsimp [f]
    rw [Finset.abs_prod]
    calc
      ∏ i : Fin n_0, |gaussianBeamPointingLoss A_0 w (superpositionVec (s_vec i) d)|
        ≤ ∏ _i : Fin n_0, |A_0| := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
          rw [gaussianBeamPointingLoss_def, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (-2 * ‖superpositionVec (s_vec i) d‖ ^ 2 / w ^ 2) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg w)
          exact mul_le_of_le_one_right (abs_nonneg A_0) hexp
      _ = |A_0| ^ n_0 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hf_int : Integrable f (beamDisplacementMeasure σ_s 0) :=
    Integrable.of_bound hf_cont.aestronglyMeasurable (|A_0| ^ n_0)
      (Filter.Eventually.of_forall hf_bound)
  rw [integral_beamDisplacementMeasure_zero_eq_polar hσ hf_int, jointPointingMomentIntegral_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [polarVec_norm_vecArg (s_vec i)]

/-! ### Section III-B and Appendix A: Exact Joint Pointing-Loss Moment (`Theorem 1`) -/

/-- Pointwise factorization of the product of $n_0$ Gaussian beam pointing-loss factors in polar
coordinates:
$\prod_{i=1}^{n_0} Z_{m_i}(\delta, \theta) = A_0^{n_0}
  e^{-\sum_{i=1}^{n_0}\frac{2 s_{m_i}^2}{w^2}}
  e^{-\frac{2 n_0}{w^2}\delta^2}
  e^{-\sum_{i=1}^{n_0}\frac{4 s_{m_i}\delta\cos(\phi_{m_i}-\theta)}{w^2}}$. -/
theorem prod_gaussianBeamPointingLoss_polar {n_0 : ℕ} (A_0 w : ℝ) (s φ : Fin n_0 → ℝ)
    (δ θ : ℝ) :
    (∏ i : Fin n_0,
        gaussianBeamPointingLoss A_0 w
          (superpositionVec (polarVec (s i) (φ i)) (polarVec δ θ))) =
      A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * s i ^ 2 / w ^ 2) *
        Real.exp (-(2 * (n_0 : ℝ) / w ^ 2) * δ ^ 2) *
        Real.exp (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2) := by
  simp_rw [gaussianBeamPointingLoss_polar]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  have hsum :
      (∑ i : Fin n_0, -2 * (s i ^ 2 + δ ^ 2 + 2 * s i * δ * Real.cos (φ i - θ)) / w ^ 2) =
        (-∑ i : Fin n_0, 2 * s i ^ 2 / w ^ 2) +
          ((-∑ _i : Fin n_0, 2 * δ ^ 2 / w ^ 2) +
            (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2)) := by
    rw [← neg_add, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Inner angular Bessel $I_0$ integral identity used in Appendix A:
$\int_0^{2\pi} \exp\left(-\sum_{i=1}^{n_0}
  \frac{4 s_{m_i} \delta \cos(\phi_{m_i} - \theta)}{w^2}\right) d\theta
  = 2\pi I_0(K \delta)$ for all $\delta \in \mathbb{R}$. -/
theorem integral_exp_neg_sum_cos_eq_two_pi_besselI_zero {n_0 : ℕ} (w : ℝ) (s φ : Fin n_0 → ℝ)
    (δ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
        Real.exp (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2) =
      2 * π * Real.besselI 0 (jointPointingK w s φ * δ) := by
  let A : ℝ := ∑ i : Fin n_0, 4 * s i * Real.cos (φ i) / w ^ 2
  let B : ℝ := ∑ i : Fin n_0, 4 * s i * Real.sin (φ i) / w ^ 2
  let z : ℂ := ⟨-A, -B⟩
  have hnorm_z : ‖z‖ = jointPointingK w s φ := by
    rw [Complex.norm_def, Complex.normSq_mk, jointPointingK_def]
    congr 1
    dsimp [A, B]
    ring
  have hcos_arg : jointPointingK w s φ * Real.cos z.arg = -A := by
    rw [← hnorm_z]
    exact Complex.norm_mul_cos_arg z
  have hsin_arg : jointPointingK w s φ * Real.sin z.arg = -B := by
    rw [← hnorm_z]
    exact Complex.norm_mul_sin_arg z
  have hexponent : ∀ θ : ℝ,
      (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2) =
        (jointPointingK w s φ * δ) * Real.cos (θ - z.arg) := fun θ ↦ by
    have h1 :
        (∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2) =
          δ * (A * Real.cos θ + B * Real.sin θ) := by
      dsimp [A, B]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.cos_sub]
      ring
    rw [h1, Real.cos_sub]
    linear_combination -δ * Real.cos θ * hcos_arg - δ * Real.sin θ * hsin_arg
  simp_rw [hexponent]
  let κ : ℝ := jointPointingK w s φ * δ
  let f : ℝ → ℝ := fun θ ↦ Real.exp (κ * Real.cos θ)
  have hf_per : Function.Periodic f (2 * π) := fun θ ↦ by
    dsimp [f]
    rw [Real.cos_add_two_pi]
  have hcomp :
      ∫ θ in (0 : ℝ)..(2 * π), Real.exp (κ * Real.cos (θ - z.arg)) =
        ∫ u in (-z.arg)..(2 * π - z.arg), f u := by
    simpa [f] using
      (intervalIntegral.integral_comp_sub_right f z.arg (a := (0 : ℝ)) (b := 2 * π))
  have hper_eq :
      ∫ u in (-z.arg)..(2 * π - z.arg), f u = ∫ u in (-π)..π, f u := by
    have h := hf_per.intervalIntegral_add_eq (-z.arg) (-π)
    have h1 : -z.arg + 2 * π = 2 * π - z.arg := by ring
    have h2 : -π + 2 * π = π := by ring
    rwa [h1, h2] at h
  have hbessel := Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hbessel
  rw [hcomp, hper_eq]
  exact hbessel

/-- Appendix A intermediate Fubini factorization (`Eq. (32)`):
for $w \neq 0$ and $\sigma_s \neq 0$,
$E[Z_{m_1}\cdots Z_{m_{n_0}}] = A_0^{n_0} e^{-\sum_{i=1}^{n_0}\frac{2s_{m_i}^2}{w^2}}
  \int_0^\infty e^{-\left(\frac{2n_0}{w^2} + \frac{1}{2\sigma_s^2}\right)\delta^2}
  \frac{\delta}{2\pi\sigma_s^2}
  \int_0^{2\pi}
  e^{-\sum_{i=1}^{n_0}\frac{4s_{m_i}\delta\cos(\phi_{m_i}-\theta)}{w^2}}\,d\theta\,d\delta$. -/
theorem jointPointingMomentIntegral_eq_iterated_proof {n_0 : ℕ} (A_0 : ℝ) {w σ_s : ℝ}
    (hw : w ≠ 0) (hσ : σ_s ≠ 0) (s φ : Fin n_0 → ℝ) :
    jointPointingMomentIntegral A_0 w σ_s s φ =
      A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * s i ^ 2 / w ^ 2) *
        ∫ δ in Ioi (0 : ℝ),
          Real.exp (-((2 * (n_0 : ℝ) / w ^ 2) + (1 / (2 * σ_s ^ 2))) * δ ^ 2) *
            (δ / (2 * π * σ_s ^ 2)) *
            ∫ θ in (0 : ℝ)..(2 * π),
              Real.exp (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2) := by
  rw [jointPointingMomentIntegral_def]
  let C : ℝ := A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * s i ^ 2 / w ^ 2)
  let c_0 : ℝ := 2 * (n_0 : ℝ) / w ^ 2 + 1 / (2 * σ_s ^ 2)
  have hc_0 : 0 < c_0 := by
    dsimp [c_0]
    have : 0 < σ_s ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  let g_δ : ℝ → ℝ := fun δ ↦ Real.exp (-c_0 * δ ^ 2) * (δ / (2 * π * σ_s ^ 2))
  let h_θδ : ℝ → ℝ → ℝ := fun θ δ ↦
    Real.exp (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2)
  have hfactor : ∀ θ δ : ℝ,
      (∏ i : Fin n_0,
        gaussianBeamPointingLoss A_0 w
          (superpositionVec (polarVec (s i) (φ i)) (polarVec δ θ))) *
        (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2))) =
      C * (g_δ δ * h_θδ θ δ) := fun θ δ ↦ by
    rw [prod_gaussianBeamPointingLoss_polar]
    dsimp [C, g_δ, h_θδ, c_0]
    have hexp :
        Real.exp (-(2 * (n_0 : ℝ) / w ^ 2) * δ ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2)) =
          Real.exp (-(2 * (n_0 : ℝ) / w ^ 2 + 1 / (2 * σ_s ^ 2)) * δ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * s i ^ 2 / w ^ 2) *
          Real.exp (-(2 * (n_0 : ℝ) / w ^ 2) * δ ^ 2) *
          Real.exp (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2) *
          (δ / (2 * π * σ_s ^ 2) * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2)))
        = A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * s i ^ 2 / w ^ 2) *
            ((Real.exp (-(2 * (n_0 : ℝ) / w ^ 2) * δ ^ 2) *
              Real.exp (-δ ^ 2 / (2 * σ_s ^ 2))) *
              (δ / (2 * π * σ_s ^ 2)) *
              Real.exp (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2)) := by
          ring
      _ = _ := by rw [hexp]
  simp_rw [hfactor, integral_const_mul, intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  let μ_1 : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  let μ_2 : Measure ℝ := volume.restrict (Ioi 0)
  let L : ℝ := ∑ i : Fin n_0, 4 * |s i| / w ^ 2
  let M_const : ℝ := Real.exp ((L + 1) ^ 2 / (4 * c_0)) / (2 * π * σ_s ^ 2)
  have hdom_int :
      Integrable (fun δ : ℝ ↦ M_const * (δ ^ ((2 : ℝ) - 1) * Real.exp (-(1 * δ)))) μ_2 :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos two_pos one_pos le_rfl).const_mul M_const
  have hbound : ∀ θ : ℝ, ∀ δ > (0 : ℝ),
      ‖g_δ δ * h_θδ θ δ‖ ≤ M_const * (δ ^ ((2 : ℝ) - 1) * Real.exp (-(1 * δ))) := by
    intro θ δ hδ
    have : 0 < 2 * π * σ_s ^ 2 := mul_pos Real.two_pi_pos (sq_pos_of_ne_zero hσ)
    rw [Real.norm_of_nonneg (by dsimp [g_δ, h_θδ]; positivity)]
    have hsum_le :
        (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2) ≤ L * δ := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        -(4 * s i * δ * Real.cos (φ i - θ) / w ^ 2)
          ≤ |4 * s i * δ * Real.cos (φ i - θ) / w ^ 2| := neg_le_abs _
        _ = (4 * |s i| / w ^ 2) * δ * |Real.cos (φ i - θ)| := by
            rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_pos hδ, abs_of_pos (sq_pos_of_ne_zero hw)]
            ring
        _ ≤ (4 * |s i| / w ^ 2) * δ * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = (4 * |s i| / w ^ 2) * δ := mul_one _
    have hquad : -c_0 * δ ^ 2 + L * δ ≤ (L + 1) ^ 2 / (4 * c_0) + -(1 * δ) := by
      have hid :
          ((L + 1) ^ 2 / (4 * c_0) + -(1 * δ)) - (-c_0 * δ ^ 2 + L * δ) =
            (2 * c_0 * δ - (L + 1)) ^ 2 / (4 * c_0) := by
        field_simp [hc_0.ne']
        ring
      linarith [div_nonneg (sq_nonneg (2 * c_0 * δ - (L + 1))) (by positivity : 0 ≤ 4 * c_0)]
    dsimp [g_δ, h_θδ, M_const]
    rw [show δ ^ ((2 : ℝ) - 1) = δ by norm_num]
    calc
      Real.exp (-c_0 * δ ^ 2) * (δ / (2 * π * σ_s ^ 2)) *
          Real.exp (-∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2)
        = Real.exp (-c_0 * δ ^ 2 + -∑ i : Fin n_0, 4 * s i * δ * Real.cos (φ i - θ) / w ^ 2) *
            (δ / (2 * π * σ_s ^ 2)) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp ((L + 1) ^ 2 / (4 * c_0) + -(1 * δ)) * (δ / (2 * π * σ_s ^ 2)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = Real.exp ((L + 1) ^ 2 / (4 * c_0)) / (2 * π * σ_s ^ 2) *
            (δ * Real.exp (-(1 * δ))) := by rw [Real.exp_add]; ring
  have hcont_uncurry : Continuous fun p : ℝ × ℝ ↦ g_δ p.2 * h_θδ p.1 p.2 := by
    dsimp [g_δ, h_θδ]
    fun_prop
  have hint_prod : Integrable (Function.uncurry fun θ δ ↦ g_δ δ * h_θδ θ δ) (μ_1.prod μ_2) := by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mul_prod
      hdom_int).mono' hcont_uncurry.aestronglyMeasurable ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_restrict_mem measurableSet_Ioi)] with p hp
    rw [one_mul]
    exact hbound p.1 p.2 hp
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- **Theorem 1** (`\label{theo1}`, `Eq. (27)`): Exact single-integral
form of the joint pointing-loss moment $E[Z_{m_1} Z_{m_2} \cdots Z_{m_{n_0}}]$ in polar
coordinates: for $w \neq 0$ and $\sigma_s \neq 0$,
$E[Z_{m_1}\cdots Z_{m_{n_0}}] = A_0^{n_0} e^{-\sum_{i=1}^{n_0}\frac{2s_{m_i}^2}{w^2}}
  \int_0^\infty e^{-\left(\frac{2n_0}{w^2} + \frac{1}{2\sigma_s^2}\right)\delta^2}
  \frac{\delta}{\sigma_s^2} I_0(K \delta)\, d\delta$. -/
theorem jointPointingMomentIntegral_eq_exact {n_0 : ℕ} (A_0 : ℝ) {w σ_s : ℝ}
    (hw : w ≠ 0) (hσ : σ_s ≠ 0) (s φ : Fin n_0 → ℝ) :
    jointPointingMomentIntegral A_0 w σ_s s φ =
      A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * s i ^ 2 / w ^ 2) *
        ∫ δ in Ioi (0 : ℝ),
          Real.exp (-((2 * (n_0 : ℝ) / w ^ 2) + (1 / (2 * σ_s ^ 2))) * δ ^ 2) *
            (δ / σ_s ^ 2) * Real.besselI 0 (jointPointingK w s φ * δ) := by
  rw [jointPointingMomentIntegral_eq_iterated_proof A_0 hw hσ s φ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun δ _ ↦ ?_
  rw [integral_exp_neg_sum_cos_eq_two_pi_besselI_zero w s φ δ]
  have : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  field_simp

/-- **Theorem 1** (`\label{theo1}`, `Eq. (27)`) directly on
`EuclideanSpace ℝ (Fin 2)` under the bivariate Gaussian beam displacement measure
$\mathbf{d} \sim \mathcal{N}(\mathbf{0}, \sigma_s^2 I_2)$: for $w \neq 0$ and $\sigma_s > 0$,
$\mathbb{E}\left[\prod_{i=1}^{n_0} Z_i(\mathbf{s}_i + \mathbf{d})\right] =
  A_0^{n_0} e^{-\sum_{i=1}^{n_0}\frac{2\|\mathbf{s}_i\|^2}{w^2}}
  \int_0^\infty e^{-\left(\frac{2n_0}{w^2} + \frac{1}{2\sigma_s^2}\right)\delta^2}
  \frac{\delta}{\sigma_s^2} I_0(K \delta)\, d\delta$. -/
theorem integral_prod_gaussianBeamPointingLoss_eq_exact {n_0 : ℕ} (A_0 : ℝ) {w σ_s : ℝ}
    (hw : w ≠ 0) (hσ : 0 < σ_s) (s_vec : Fin n_0 → EuclideanSpace ℝ (Fin 2)) :
    ∫ d, (∏ i : Fin n_0,
        gaussianBeamPointingLoss A_0 w (superpositionVec (s_vec i) d))
      ∂beamDisplacementMeasure σ_s 0 =
      A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * ‖s_vec i‖ ^ 2 / w ^ 2) *
        ∫ δ in Ioi (0 : ℝ),
          Real.exp (-((2 * (n_0 : ℝ) / w ^ 2) + (1 / (2 * σ_s ^ 2))) * δ ^ 2) *
            (δ / σ_s ^ 2) *
            Real.besselI 0
              (jointPointingK w (fun i ↦ ‖s_vec i‖) (fun i ↦ vecArg (s_vec i)) * δ) := by
  rw [integral_prod_gaussianBeamPointingLoss_eq_jointPointingMomentIntegral A_0 w hσ s_vec,
    jointPointingMomentIntegral_eq_exact A_0 hw hσ.ne']

/-- Indexed CCR-selection form of **Theorem 1** (`\label{theo1}`, `Eq. (27)`) for $M$ deployed
CCRs $\mathbf{s}_1, \dots, \mathbf{s}_M \in \mathbb{R}^2$ and an index sequence
$m : \mathrm{Fin}\, n_0 \to \mathrm{Fin}\, M$. -/
theorem integral_prod_gaussianBeamPointingLoss_indexed_eq_exact {M n_0 : ℕ} (A_0 : ℝ)
    {w σ_s : ℝ} (hw : w ≠ 0) (hσ : 0 < σ_s) (s_vec : Fin M → EuclideanSpace ℝ (Fin 2))
    (m : Fin n_0 → Fin M) :
    ∫ d, (∏ i : Fin n_0,
        gaussianBeamPointingLoss A_0 w (superpositionVec (s_vec (m i)) d))
      ∂beamDisplacementMeasure σ_s 0 =
      A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * ‖s_vec (m i)‖ ^ 2 / w ^ 2) *
        ∫ δ in Ioi (0 : ℝ),
          Real.exp (-((2 * (n_0 : ℝ) / w ^ 2) + (1 / (2 * σ_s ^ 2))) * δ ^ 2) *
            (δ / σ_s ^ 2) *
            Real.besselI 0
              (jointPointingK w (fun i ↦ ‖s_vec (m i)‖) (fun i ↦ vecArg (s_vec (m i))) * δ) :=
  integral_prod_gaussianBeamPointingLoss_eq_exact A_0 hw hσ (s_vec ∘ m)

end Papers.arxiv_2303_09151

end
