module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruchira Ray, Marco Avella Medina, Cynthia
   Rush, "Asymptotics for power posterior mean estimation", arXiv:2310.07900 (v1),
   https://arxiv.org/abs/2310.07900, DOI: https://doi.org/10.1109/Allerton58177.2023.10313460.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07900.MomentConvergence

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Unscaled Moment Convergence and Asymptotic Normality of the Bayes Estimator

Formalizes Remark 2, Theorem 2 (`\label{thm:BayesEstimator}`), and Remark 3 of Ruchira Ray,
Marco Avella Medina, and Cynthia Rush, *Asymptotics for power posterior mean estimation*
(`arXiv:2310.07900v1`, Sections II-C, II-D, and IV-B).

## Main declarations

* `Papers.«arxiv-2310.07900».tendstoInProbability_unscaled_firstMomentDiff`,
  `Papers.«arxiv-2310.07900».tendstoInProbability_unscaled_secondMomentDiff`: **Remark 2**,
  convergence in $P_{0,n}$-probability of the unscaled first and second moment discrepancies
  when $k_0 \ge 2$.
* `Papers.«arxiv-2310.07900».tendstoInProbability_sqrt_mul_bayesEstimator_sub_mle`: asymptotic
  equivalence $\sqrt{n}(\hat{\theta}^B - \hat{\theta}^{ML}_n) = o_{P_{0,n}}(1)$
  (Eq. 23).
* `Papers.«arxiv-2310.07900».tendstoInDistribution_sqrt_mul_bayesEstimator_sub_true`: **Theorem 2**
  (`\label{thm:BayesEstimator}`), asymptotic normality
  $\sqrt{n}(\hat{\theta}^B - \theta^*) \xrightarrow{d} \mathcal{N}(0, \tilde{V}_{\theta^*})$.
* `Papers.«arxiv-2310.07900».tendstoInDistribution_sqrt_mul_bayesEstimator_sub_true_sandwich`:
  **Remark 3**, specialization of Theorem 2 to the misspecified sandwich covariance
  $\tilde{V}_{\theta^*} = V_{\theta^*}^{-1} M_{\theta^*}^{-1}$ (written
  $\tilde{V}_{\theta^*} = V_{\theta^*}^{-1} M_{\theta^*} V_{\theta^*}^{-1}$).

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07900v1`):

* Section II-C, Remark 2: `tendstoInProbability_unscaled_firstMomentDiff`,
  `tendstoInProbability_unscaled_secondMomentDiff`.
* Section II-D, Theorem 2 (`\label{thm:BayesEstimator}`) & Section V-B (Eq. 23):
  `tendstoInProbability_sqrt_mul_bayesEstimator_sub_mle`,
  `tendstoInDistribution_sqrt_mul_bayesEstimator_sub_true`.
* Section II-D, Remark 3: `tendstoInDistribution_sqrt_mul_bayesEstimator_sub_true_sandwich`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_07900

/-! ### 1. Remark 2: Convergence of Unscaled First and Second Moment Differences -/

section UnscaledMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private lemma inv_inv_smul_posDef' {α : ℝ} (hα : 0 < α) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    (α⁻¹ • V⁻¹)⁻¹ = α • V :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul,
      Matrix.nonsing_inv_mul V hV.det_pos.ne'.isUnit]

private lemma rpow_mul_unscaledGaussian_eq_scaledLimitingGaussian
    {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) (θHat θStar : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (h : EuclideanSpace ℝ ι) :
    (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
      multivariateGaussianPDFReal θHat (((n : ℝ) * α)⁻¹ • V⁻¹) (θStar + (Real.sqrt n)⁻¹ • h) =
      scaledLimitingGaussianDensity α n θHat θStar V h := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [scaledLimitingGaussianDensity_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def, inv_inv_smul_posDef' (mul_pos hn_pos hα) hV,
    inv_inv_smul_posDef' hα hV]
  dsimp only
  have hdet_eq : (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
      ((((n : ℝ) * α)⁻¹ • V⁻¹).det ^ (-(1 : ℝ) / 2)) = (α⁻¹ • V⁻¹).det ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.det_smul, Matrix.det_smul,
      Real.mul_rpow (pow_nonneg (by positivity) _) hV.inv.det_pos.le,
      Real.mul_rpow (pow_nonneg (by positivity) _) hV.inv.det_pos.le, ← mul_assoc]
    congr 1
    rw [mul_inv, mul_pow,
      Real.mul_rpow (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _),
      ← mul_assoc, ← Real.rpow_natCast ((n : ℝ)⁻¹), ← Real.rpow_mul (by positivity),
      Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
    have hexp : -(Fintype.card ι : ℝ) / 2 + -((Fintype.card ι : ℝ) * (-(1 : ℝ) / 2)) = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
  have hdiff_eq : (θStar + (Real.sqrt n)⁻¹ • h) - θHat =
      (Real.sqrt n)⁻¹ • (h - Real.sqrt n • (θHat - θStar)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]; abel
  have hquad_eq : ⟪(θStar + (Real.sqrt n)⁻¹ • h) - θHat,
        (((n : ℝ) * α) • V).toEuclideanLin ((θStar + (Real.sqrt n)⁻¹ • h) - θHat)⟫ =
      ⟪h - Real.sqrt n • (θHat - θStar),
        (α • V).toEuclideanLin (h - Real.sqrt n • (θHat - θStar))⟫ := by
    rw [hdiff_eq]; set u := h - Real.sqrt n • (θHat - θStar)
    have hlin : (((n : ℝ) * α) • V).toEuclideanLin ((Real.sqrt n)⁻¹ • u) =
        ((n : ℝ) * (Real.sqrt n)⁻¹) • (α • V).toEuclideanLin u := by
      have hm : (((n : ℝ) * α) • V) = (n : ℝ) • (α • V) := by rw [smul_smul]
      rw [hm, map_smul, map_smul, LinearMap.smul_apply, smul_smul]; congr 1; ring
    rw [hlin, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real, ← mul_assoc]
    have hcoeff : (Real.sqrt n)⁻¹ * ((n : ℝ) * (Real.sqrt n)⁻¹) = 1 := by
      calc (Real.sqrt n)⁻¹ * ((n : ℝ) * (Real.sqrt n)⁻¹) =
            (Real.sqrt n)⁻¹ * ((Real.sqrt n * Real.sqrt n) * (Real.sqrt n)⁻¹) := by
              rw [Real.mul_self_sqrt hn_pos.le]
        _ = 1 := by field_simp [hsqrt_ne]
    rw [mul_assoc (Real.sqrt n)⁻¹, hcoeff, one_mul]
  rw [hquad_eq, ← mul_assoc ((n : ℝ) ^ _)]
  exact congrArg (· * Real.exp _) (by rw [mul_left_comm ((n : ℝ) ^ _), hdet_eq])

private lemma unscaled_momentDiff_eq_scaled
    {f π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) (θHat θStar : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {w₁ w₂ : EuclideanSpace ℝ ι → ℝ}
    (hw : ∀ h, w₁ (θStar + (Real.sqrt n)⁻¹ • h) = w₂ h) :
    (∫ θ, w₁ θ * |powerPosteriorDensity f π Θ α θ -
      multivariateGaussianPDFReal θHat (((n : ℝ) * α)⁻¹ • V⁻¹) θ| ∂volume) =
    ∫ h, w₂ h * |scaledPowerPosteriorDensity f π Θ α n θStar h -
      scaledLimitingGaussianDensity α n θHat θStar V h| ∂volume := by
  rw [← integral_scaled_eq_integral _ hn θStar]; refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  have habs : (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
      |powerPosteriorDensity f π Θ α (θStar + (Real.sqrt n)⁻¹ • h) -
        multivariateGaussianPDFReal θHat (((n : ℝ) * α)⁻¹ • V⁻¹) (θStar + (Real.sqrt n)⁻¹ • h)| =
      |scaledPowerPosteriorDensity f π Θ α n θStar h -
        scaledLimitingGaussianDensity α n θHat θStar V h| := by
    rw [← abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← abs_mul, mul_sub,
      scaledPowerPosteriorDensity_def]
    dsimp only; rw [rpow_mul_unscaledGaussian_eq_scaledLimitingGaussian hα hn θHat θStar hV h]
  dsimp only; rw [← habs, ← hw h]; ring

/-- **Remark 2 (First Moment)** (lines 170–179): when $k_0 \ge 2$, the unscaled first-moment
discrepancy $\int_{\mathbb{R}^p} \sqrt{n}\|\theta - \theta^*\|_1
|\pi_{n,\alpha}(\theta \mid X^n) -
\phi(\theta \mid \hat{\theta}^{ML}_n, \frac{V_{\theta^*}^{-1}}{n\alpha})|\,d\theta$
converges to $0$ in $P_{0,n}$-probability. -/
theorem tendstoInProbability_unscaled_firstMomentDiff
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V V_tilde : Matrix ι ι ℝ} {k₀ : ℕ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hA0 : AssumptionA0 P₀ Θ θHat θStar V_tilde)
    (hA1 : AssumptionA1 π Θ θStar)
    (hA2 : AssumptionA2 P₀ f θHat θStar V)
    (hA3 : AssumptionA3 P₀ f π Θ α θStar k₀)
    (hk₀ : 2 ≤ k₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P₀ n).real
      {ω | ε < ∫ θ, Real.sqrt n * (∑ i : ι, |(θ - θStar).ofLp i|) *
        |powerPosteriorDensity (f n ω) π Θ α θ -
          multivariateGaussianPDFReal (θHat n ω) (((n : ℝ) * α)⁻¹ • V⁻¹) θ| ∂volume})
      atTop (𝓝 0) := by
  obtain ⟨hα, _⟩ := (isRegularStatisticalModel_def ..).mp hReg
  obtain ⟨hV, _⟩ := (assumptionA2_def ..).mp hA2
  refine (tendstoInProbability_tensorMomentDiff hReg hA0 hA1 hA2 hA3 le_rfl (by omega) hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hw : ∀ h : EuclideanSpace ℝ ι,
      Real.sqrt n * (∑ i : ι, |((θStar + (Real.sqrt n)⁻¹ • h) - θStar).ofLp i|) =
        tensorOneNorm 1 h := fun h ↦ by
    rw [add_sub_cancel_left, tensorOneNorm_one]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), ← Finset.mul_sum]
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  congr 1; ext ω; simp only [mem_ofPred_eq]
  rw [unscaled_momentDiff_eq_scaled hα hn (θHat n ω) θStar hV hw]

/-- **Remark 2 (Second Moment)** (lines 170–179): when $k_0 \ge 2$, the unscaled second-moment
discrepancy $\int_{\mathbb{R}^p} n \|(\theta - \theta^*)(\theta - \theta^*)^T\|_1
|\pi_{n,\alpha}(\theta \mid X^n) -
\phi(\theta \mid \hat{\theta}^{ML}_n, \frac{V_{\theta^*}^{-1}}{n\alpha})|\,d\theta$
converges to $0$ in $P_{0,n}$-probability. -/
theorem tendstoInProbability_unscaled_secondMomentDiff
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V V_tilde : Matrix ι ι ℝ} {k₀ : ℕ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hA0 : AssumptionA0 P₀ Θ θHat θStar V_tilde)
    (hA1 : AssumptionA1 π Θ θStar)
    (hA2 : AssumptionA2 P₀ f θHat θStar V)
    (hA3 : AssumptionA3 P₀ f π Θ α θStar k₀)
    (hk₀ : 2 ≤ k₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P₀ n).real
      {ω | ε < ∫ θ, (n : ℝ) * (∑ i : ι, ∑ j : ι,
          |(θ - θStar).ofLp i * (θ - θStar).ofLp j|) *
        |powerPosteriorDensity (f n ω) π Θ α θ -
          multivariateGaussianPDFReal (θHat n ω) (((n : ℝ) * α)⁻¹ • V⁻¹) θ| ∂volume})
      atTop (𝓝 0) := by
  obtain ⟨hα, _⟩ := (isRegularStatisticalModel_def ..).mp hReg
  obtain ⟨hV, _⟩ := (assumptionA2_def ..).mp hA2
  refine (tendstoInProbability_tensorMomentDiff hReg hA0 hA1 hA2 hA3 (by omega) hk₀ hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hw : ∀ h : EuclideanSpace ℝ ι,
      (n : ℝ) * (∑ i : ι, ∑ j : ι,
        |((θStar + (Real.sqrt n)⁻¹ • h) - θStar).ofLp i *
          ((θStar + (Real.sqrt n)⁻¹ • h) - θStar).ofLp j|) = tensorOneNorm 2 h := fun h ↦ by
    rw [add_sub_cancel_left, tensorOneNorm_two]
    have hterm : ∀ i j : ι,
        |((Real.sqrt n)⁻¹ • h).ofLp i * ((Real.sqrt n)⁻¹ • h).ofLp j| =
          ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) * |h.ofLp i * h.ofLp j| := fun i j ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hcoeff : (n : ℝ) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) = 1 := by
      calc (n : ℝ) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) =
            (Real.sqrt n * Real.sqrt n) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) := by
              rw [Real.mul_self_sqrt hn_pos.le]
        _ = 1 := by field_simp [hsqrt_pos.ne']
    rw [← mul_assoc (n : ℝ), hcoeff, one_mul]
  congr 1; ext ω; simp only [mem_ofPred_eq]
  rw [unscaled_momentDiff_eq_scaled hα hn (θHat n ω) θStar hV hw]

end UnscaledMoments

/-! ### 2. Theorem 2 & Remark 3: Asymptotic Normality of the Bayes Estimator -/

section BayesEstimatorHelpers

variable {ι : Type*} [Fintype ι] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private lemma integrable_powerPosteriorDensity_smul_id
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    (hReg : IsRegularStatisticalModel f π Θ α) {n : ℕ} (hn : 1 ≤ n) (ω : Ω n)
    (θStar : EuclideanSpace ℝ ι)
    (hint1 : Integrable (fun h ↦ ‖h‖ *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) volume) :
    Integrable (fun θ ↦ powerPosteriorDensity (f n ω) π Θ α θ • θ) volume := by
  obtain ⟨_, hΘ, hπ_meas, hπ_nn, hf_meas, hf_nn, hint_dens, hZ_pos⟩ :=
    (isRegularStatisticalModel_def ..).mp hReg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ne : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
  have hdens_int := integrable_powerPosteriorDensity hΘ (hint_dens n ω)
  have hmeas_dens : Measurable (powerPosteriorDensity (f n ω) π Θ α) := by
    rw [powerPosteriorDensity_def]
    exact ((((hf_meas n).comp (measurable_const.prodMk measurable_id)).pow_const α).mul
      hπ_meas |>.div_const _).indicator hΘ
  have h_shift_int : Integrable (fun θ ↦ powerPosteriorDensity (f n ω) π Θ α θ *
      ‖Real.sqrt n • (θ - θStar)‖) volume := by
    refine (((hint1.comp_smul hsqrt_ne).comp_sub_right θStar).const_mul
      ((n : ℝ) ^ ((Fintype.card ι : ℝ) / 2))).congr (ae_of_all _ fun θ ↦ ?_)
    rw [scaledPowerPosteriorDensity_def]; dsimp only
    rw [smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul, add_sub_cancel]
    have hpow_prod : (n : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
        (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hn_pos]; ring_nf; simp
    calc (n : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * (‖Real.sqrt n • (θ - θStar)‖ *
          ((n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) * powerPosteriorDensity (f n ω) π Θ α θ)) =
        ((n : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (powerPosteriorDensity (f n ω) π Θ α θ * ‖Real.sqrt n • (θ - θStar)‖) := by ring
      _ = powerPosteriorDensity (f n ω) π Θ α θ * ‖Real.sqrt n • (θ - θStar)‖ := by
        rw [hpow_prod, one_mul]
  refine ((hdens_int.const_mul ‖θStar‖).add (h_shift_int.const_mul (Real.sqrt n)⁻¹)).mono'
    (hmeas_dens.aestronglyMeasurable.smul aemeasurable_id.aestronglyMeasurable)
    (ae_of_all _ fun θ ↦ ?_)
  have hpd_nn := powerPosteriorDensity_nonneg (hf_nn n ω) hπ_nn (hZ_pos n ω).le θ
  rw [Pi.add_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpd_nn]
  have hnorm_θ : ‖θ‖ ≤ ‖θStar‖ + (Real.sqrt n)⁻¹ * ‖Real.sqrt n • (θ - θStar)‖ := by
    conv_lhs => rw [show θ = θStar + (Real.sqrt n)⁻¹ • (Real.sqrt n • (θ - θStar)) by
      rw [smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul, add_sub_cancel]]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)])
  nlinarith

private lemma norm_le_tensorOneNorm_one (h : EuclideanSpace ℝ ι) : ‖h‖ ≤ tensorOneNorm 1 h := by
  rw [tensorOneNorm_one]
  refine (sq_le_sq₀ (norm_nonneg h) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (h.ofLp i))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, show ∑ i : ι, h.ofLp i ^ 2 = ∑ i : ι, |h.ofLp i| ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (h.ofLp i)

private lemma tendstoInDistribution_of_tendstoInProbability_sub
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {Ω' : Type*} [MeasurableSpace Ω']
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {X Y : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z P₀ μ')
    (hXY : ∀ ε > 0, Tendsto (fun n ↦ (P₀ n).real {ω | ε < ‖Y n ω - X n ω‖}) atTop (𝓝 0))
    (hY : ∀ n, AEMeasurable (Y n) (P₀ n)) : TendstoInDistribution Y atTop Z P₀ μ' := by
  have hZ := hXZ.aemeasurable_limit; have hX := hXZ.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  refine ⟨hY, hZ, (tendsto_iff_forall_lipschitz_integral_tendsto
    (μs := fun n ↦ (⟨(P₀ n).map (Y n), inferInstance⟩ : ProbabilityMeasure E))
    (μ := (⟨μ'.map Z, inferInstance⟩ : ProbabilityMeasure E))).mpr ?_⟩
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip; specialize hF_lip x₀
    simp only [← hF_lip, integral_const, smul_eq_mul]; simp
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε > 0, ∀ᶠ n in atTop,
      |∫ ω, F ω ∂((P₀ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)| < L * ε by
    intro ε hε
    simpa only [ProbabilityMeasure.coe_mk, mul_div_cancel₀ ε (NNReal.coe_ne_zero.mpr hL.ne')] using
      this (ε / L) (by positivity)
  intro ε hε
  have h_int_bound : ∀ (n : ℕ) (W : Ω n → E), AEMeasurable W (P₀ n) →
      Integrable (fun x ↦ F (W x)) (P₀ n) := fun n W hW ↦
    Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ by
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (W a)) (F x₀)).trans (hF_bounded (W a) x₀))
  have h_le : ∀ n : ℕ, |∫ ω, F ω ∂((P₀ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)| ≤
      L * (ε / 2) + M * (P₀ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} +
        |∫ ω, F ω ∂((P₀ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)| := fun n ↦ by
    refine (abs_sub_le (∫ ω, F ω ∂((P₀ n).map (Y n))) (∫ ω, F ω ∂((P₀ n).map (X n)))
      (∫ ω, F ω ∂(μ'.map Z))).trans ?_
    gcongr
    have h_int_Y := h_int_bound n (Y n) (hY n); have h_int_X := h_int_bound n (X n) (hX n)
    have h_int_sub : Integrable (fun a ↦ ‖F (Y n a) - F (X n a)‖) (P₀ n) := by
      rw [integrable_norm_iff (by fun_prop)]; exact h_int_Y.sub h_int_X
    rw [integral_map (hY n) hF_cont.aestronglyMeasurable,
      integral_map (hX n) hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
    calc ‖∫ a, F (Y n a) - F (X n a) ∂(P₀ n)‖ ≤ ∫ a, ‖F (Y n a) - F (X n a)‖ ∂(P₀ n) :=
          norm_integral_le_integral_norm _
      _ = ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, ‖F (Y n a) - F (X n a)‖ ∂(P₀ n) +
          ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, ‖F (Y n a) - F (X n a)‖ ∂(P₀ n) := by
        symm; simp_rw [← not_lt]
        exact integral_add_compl₀ (nullMeasurableSet_lt (by fun_prop) (by fun_prop)) h_int_sub
      _ ≤ ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, L * (ε / 2) ∂(P₀ n) +
          ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, M ∂(P₀ n) := by
        gcongr ?_ + ?_
        · exact setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const
            (nullMeasurableSet_lt (by fun_prop) (by fun_prop))
            fun x hx ↦ hF_lip.norm_sub_le_of_le hx.le
        · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
          rw [← dist_eq_norm]; convert hF_bounded _ _
      _ = L * (ε / 2) * (P₀ n).real {x | ‖Y n x - X n x‖ < ε / 2} +
          M * (P₀ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
          Set.univ_inter, smul_eq_mul]; ring
      _ ≤ L * (ε / 2) + M * (P₀ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
        rw [mul_assoc]; gcongr; grw [measureReal_le_one, mul_one]
  have hM_nn : 0 ≤ M := by have := hF_bounded x₀ x₀; simpa using this
  have h_prob_tendsto : Tendsto (fun n ↦ (P₀ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖})
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hXY (ε / 4) (by positivity))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ measureReal_mono
        (Set.ofPred_subset_ofPred.mpr fun ω hω ↦ by linarith))
  have hXZ_lip := tendsto_iff_forall_lipschitz_integral_tendsto.mp hXZ.tendsto
    F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  rw [tendsto_iff_dist_tendsto_zero] at hXZ_lip
  have h_tendsto : Tendsto (fun n ↦ L * (ε / 2) + M * (P₀ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} +
      |∫ ω, F ω ∂((P₀ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) atTop (𝓝 (L * ε / 2)) := by
    rw [← show L * (ε / 2) + M * 0 + 0 = L * ε / 2 by ring]
    exact (tendsto_const_nhds.add (h_prob_tendsto.const_mul M)).add hXZ_lip
  filter_upwards [h_tendsto.eventually_lt_const (half_lt_self (by positivity : 0 < L * ε))]
    with n hn using (h_le n).trans_lt hn

end BayesEstimatorHelpers

section BayesEstimatorAsymptotics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private lemma integral_scaledLimitingGaussianDensity_smul_id
    {α : ℝ} (hα : 0 < α) (n : ℕ) (θHat θStar : EuclideanSpace ℝ ι)
    {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    ∫ h, scaledLimitingGaussianDensity α n θHat θStar V h • h ∂volume =
      Real.sqrt n • (θHat - θStar) := by
  set Δ := Real.sqrt (n : ℝ) • (θHat - θStar); set cov := α⁻¹ • V⁻¹
  have hCov : cov.PosDef := hV.inv.smul (inv_pos.mpr hα)
  have h_with : (∫ h, scaledLimitingGaussianDensity α n θHat θStar V h • h ∂volume) =
      ∫ h, h ∂multivariateGaussian Δ cov := by
    rw [scaledLimitingGaussianDensity_def]
    have h_int := integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (measurable_multivariateGaussianPDFReal Δ cov).aemeasurable
      (ae_of_all _ fun h ↦ multivariateGaussianPDFReal_nonneg Δ cov h) (fun h ↦ h)
    simp only [← multivariateGaussianPDF_def] at h_int
    rw [← h_int, multivariateGaussian_eq_withDensity hCov Δ]
  have h_shift : multivariateGaussian Δ cov =
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) cov).map (fun z ↦ Δ + z) := by
    simpa [one_smul] using (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      hCov.posSemidef Δ 1).symm
  have hint_id : Integrable (fun z : EuclideanSpace ℝ ι ↦ z)
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) cov) :=
    (integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      hCov.posSemidef zero_le_one).mono' aemeasurable_id.aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Real.rpow_one ‖z‖).ge)
  have h_sym : ∫ z : EuclideanSpace ℝ ι, z ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) cov =
      0 := by
    have h_neg_map : multivariateGaussian (0 : EuclideanSpace ℝ ι) cov =
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) cov).map (fun z ↦ -z) := by
      simpa using (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
        hCov.posSemidef (0 : EuclideanSpace ℝ ι) (-1 : ℝ)).symm
    have h_eq : ∫ z : EuclideanSpace ℝ ι, z ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) cov =
        -(∫ z : EuclideanSpace ℝ ι, z ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) cov) := by
      conv_lhs => rw [h_neg_map]
      rw [integral_map (by fun_prop) (by fun_prop), integral_neg]
    exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h_eq :
      (2 : ℝ) • ∫ z, z ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) cov = 0)).resolve_left
      two_ne_zero
  rw [h_with, h_shift, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const Δ) hint_id, integral_const, h_sym,
    probReal_univ, one_smul, add_zero]

/-- **Asymptotic equivalence of the Bayes estimator and the MLE** (Eq. 23 & line 196):
under `IsRegularStatisticalModel` and Assumptions `(A0)`–`(A3)` with $1 \le k_0$,
$\sqrt{n}(\hat{\theta}^B - \hat{\theta}^{ML}_n) \to 0$ in $P_{0,n}$-probability as
$n \to \infty$. -/
theorem tendstoInProbability_sqrt_mul_bayesEstimator_sub_mle
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V V_tilde : Matrix ι ι ℝ} {k₀ : ℕ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hA0 : AssumptionA0 P₀ Θ θHat θStar V_tilde)
    (hA1 : AssumptionA1 π Θ θStar)
    (hA2 : AssumptionA2 P₀ f θHat θStar V)
    (hA3 : AssumptionA3 P₀ f π Θ α θStar k₀)
    (hk₀ : 1 ≤ k₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P₀ n).real
      {ω | ε < ‖Real.sqrt n • (bayesEstimator (f n ω) π Θ α - θHat n ω)‖})
      atTop (𝓝 0) := by
  obtain ⟨hα, hΘ, _, hπ_nn, _, hf_nn, hint_dens, hZ_pos⟩ :=
    (isRegularStatisticalModel_def ..).mp hReg
  obtain ⟨hV, _⟩ := (assumptionA2_def ..).mp hA2
  obtain ⟨γ, hγ, _, _, hint_in, _, _⟩ := (assumptionA3_def ..).mp hA3
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInProbability_tensorMomentDiff hReg hA0 hA1 hA2 hA3 le_rfl hk₀ hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono fun ω hω ↦ ?_; rw [mem_ofPred_eq] at hω ⊢
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hint_φ_1r : Integrable (fun h ↦ ‖h‖ ^ (1 : ℝ) *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) volume :=
    integrable_norm_rpow_mul_scaledPowerPosteriorDensity_of_le hReg hn ω θStar zero_le_one
      (le_trans (by exact_mod_cast hk₀) (le_mul_of_one_le_right hk₀_pos.le (by linarith)))
      (hint_in n ω)
  have hint_φ_1 : Integrable (fun h ↦ ‖h‖ *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) volume := by
    simpa only [Real.rpow_one] using hint_φ_1r
  have hint_ψ_1 : Integrable (fun h ↦ ‖h‖ *
      scaledLimitingGaussianDensity α n (θHat n ω) θStar V h) volume := by
    simpa only [Real.rpow_one] using
      integrable_norm_rpow_mul_scaledLimitingGaussianDensity hα n (θHat n ω) θStar hV zero_le_one
  have h_bayes := bayesEstimator_eq_add_scaled_integral hn hΘ (hZ_pos n ω)
    (integrable_powerPosteriorDensity hΘ (hint_dens n ω))
    (integrable_powerPosteriorDensity_smul_id hReg hn ω θStar hint_φ_1) θStar
  have h_diff_eq : Real.sqrt n • (bayesEstimator (f n ω) π Θ α - θHat n ω) =
      ∫ h, (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
        scaledLimitingGaussianDensity α n (θHat n ω) θStar V h) • h ∂volume := by
    have h1 : Real.sqrt n • (bayesEstimator (f n ω) π Θ α - θStar) =
        ∫ h, scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h • h ∂volume := by
      rw [h_bayes, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]
    have h2 := (integral_scaledLimitingGaussianDensity_smul_id hα n (θHat n ω) θStar hV).symm
    have h3 : Real.sqrt n • (bayesEstimator (f n ω) π Θ α - θHat n ω) =
        Real.sqrt n • (bayesEstimator (f n ω) π Θ α - θStar) -
          Real.sqrt n • (θHat n ω - θStar) := by rw [← smul_sub, sub_sub_sub_cancel_right]
    have hint_vec_φ : Integrable (fun h ↦
        scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h • h) volume :=
      hint_φ_1.mono' ((measurable_scaledPowerPosteriorDensity hReg n ω θStar).aestronglyMeasurable
        |>.smul aemeasurable_id.aestronglyMeasurable) (ae_of_all _ fun h ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scaledPowerPosteriorDensity_nonneg n θStar
            (hf_nn n ω) hπ_nn (hZ_pos n ω).le h), mul_comm])
    have hint_vec_ψ : Integrable (fun h ↦
        scaledLimitingGaussianDensity α n (θHat n ω) θStar V h • h) volume :=
      hint_ψ_1.mono' ((measurable_scaledLimitingGaussianDensity α n
        (θHat n ω) θStar V).aestronglyMeasurable.smul aemeasurable_id.aestronglyMeasurable)
        (ae_of_all _ fun h ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (scaledLimitingGaussianDensity_nonneg α n
            (θHat n ω) θStar V h), mul_comm])
    rw [h3, h1, h2, ← integral_sub hint_vec_φ hint_vec_ψ]
    exact integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only; rw [sub_smul])
  have hdom_1 : Integrable (fun h ↦ tensorOneNorm 1 h *
      |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
        scaledLimitingGaussianDensity α n (θHat n ω) θStar V h|) volume := by
    have hmeas_1 : Measurable (fun h : EuclideanSpace ℝ ι ↦ tensorOneNorm 1 h *
        |scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
          scaledLimitingGaussianDensity α n (θHat n ω) θStar V h|) := by
      simp_rw [tensorOneNorm_one]
      exact (Finset.measurable_sum _ fun i _ ↦
        (EuclideanSpace.proj i).continuous.measurable.norm).mul
        ((measurable_scaledPowerPosteriorDensity hReg n ω θStar).sub
          (measurable_scaledLimitingGaussianDensity α n (θHat n ω) θStar V)).norm
    refine ((integrable_norm_rpow_mul_abs_sub_densities hReg n ω (θHat n ω) θStar hV
      zero_le_one hint_φ_1r).const_mul ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2))).mono'
      hmeas_1.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tensorOneNorm_nonneg 1 h) (abs_nonneg _)),
      Real.rpow_one]
    have htn : tensorOneNorm 1 h ≤ (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2) * ‖h‖ := by
      simpa using tensorOneNorm_le_card_rpow_mul_norm_pow 1 h
    nlinarith [abs_nonneg (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h -
      scaledLimitingGaussianDensity α n (θHat n ω) θStar V h)]
  rw [h_diff_eq] at hω
  exact lt_of_lt_of_le hω ((norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun h ↦ norm_nonneg _) hdom_1 (ae_of_all _ fun h ↦ by
      dsimp only; rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_tensorOneNorm_one h) (abs_nonneg _))))

/-- **Theorem 2** (`\label{thm:BayesEstimator}`, lines 186–190): under
`IsRegularStatisticalModel` and Assumptions `(A0)`–`(A3)` with $1 \le k_0$, the
$\alpha$-posterior mean estimator
$\hat{\theta}^B = \int_{\mathbb{R}^p} \theta\,\pi_{n,\alpha}(\theta \mid X^n)\,d\theta$
satisfies $\sqrt{n}(\hat{\theta}^B - \theta^*) \xrightarrow{d} \mathcal{N}(0, \tilde{V}_{\theta^*})$
under $P_{0,n}$. -/
theorem tendstoInDistribution_sqrt_mul_bayesEstimator_sub_true
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V V_tilde : Matrix ι ι ℝ} {k₀ : ℕ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hA0 : AssumptionA0 P₀ Θ θHat θStar V_tilde)
    (hA1 : AssumptionA1 π Θ θStar)
    (hA2 : AssumptionA2 P₀ f θHat θStar V)
    (hA3 : AssumptionA3 P₀ f π Θ α θStar k₀)
    (hk₀ : 1 ≤ k₀) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦ Real.sqrt (n : ℝ) • (bayesEstimator (f n ω) π Θ α - θStar))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P₀
      (multivariateGaussian 0 V_tilde) := by
  obtain ⟨_, _, _, _, h_mle_conv⟩ := (assumptionA0_def ..).mp hA0
  have hY_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ Real.sqrt (n : ℝ) • (bayesEstimator (f n ω) π Θ α - θStar)) (P₀ n) := by
    intro n
    obtain ⟨_, hΘ, hπ_meas, _, hf_meas, _, _, _⟩ := (isRegularStatisticalModel_def ..).mp hReg
    have hZ_meas : Measurable (fun ω ↦ powerPosteriorNormConst (f n ω) π Θ α) := by
      simpa only [powerPosteriorNormConst_def, Function.uncurry_apply_pair, Pi.mul_apply,
        Function.comp_apply] using (StronglyMeasurable.integral_prod_right'
          (ν := volume.restrict Θ)
          (((hf_meas n).pow_const α).mul (hπ_meas.comp measurable_snd)).stronglyMeasurable
          ).measurable
    let g_quot : Ω n × EuclideanSpace ℝ ι → ℝ := fun p ↦
      f n p.1 p.2 ^ α * π p.2 / powerPosteriorNormConst (f n p.1) π Θ α
    have h_quot : Measurable g_quot :=
      (((hf_meas n).pow_const α).mul (hπ_meas.comp measurable_snd)).div
        (hZ_meas.comp measurable_fst)
    have h_dens_joint : Measurable (Function.uncurry fun ω θ ↦
        powerPosteriorDensity (f n ω) π Θ α θ) := by
      have h_eq : Function.uncurry (fun ω θ ↦
          powerPosteriorDensity (f n ω) π Θ α θ) = (Set.univ ×ˢ Θ).indicator g_quot := by
        ext ⟨ω, θ⟩
        by_cases hθ : θ ∈ Θ <;> simp [powerPosteriorDensity_apply_of_mem,
          powerPosteriorDensity_apply_of_notMem, g_quot, hθ]
      rw [h_eq]; exact h_quot.indicator (MeasurableSet.univ.prod hΘ)
    have h_bayes_meas : Measurable (fun ω ↦ bayesEstimator (f n ω) π Θ α) := by
      have h_smul : Measurable (fun ω ↦ ∫ θ : EuclideanSpace ℝ ι,
          powerPosteriorDensity (f n ω) π Θ α θ • θ ∂volume) :=
        (StronglyMeasurable.integral_prod_right' (ν := volume)
          (h_dens_joint.stronglyMeasurable.smul measurable_snd.stronglyMeasurable)).measurable
      simpa only [bayesEstimator_def] using h_smul
    exact ((h_bayes_meas.sub measurable_const).const_smul (Real.sqrt (n : ℝ))).aemeasurable
  refine tendstoInDistribution_of_tendstoInProbability_sub h_mle_conv (fun ε hε ↦ ?_) hY_meas
  have h_eq : (fun n : ℕ ↦ (P₀ n).real
      {ω | ε < ‖Real.sqrt (n : ℝ) • (bayesEstimator (f n ω) π Θ α - θStar) -
        Real.sqrt (n : ℝ) • (θHat n ω - θStar)‖}) =
      fun n : ℕ ↦ (P₀ n).real
        {ω | ε < ‖Real.sqrt (n : ℝ) • (bayesEstimator (f n ω) π Θ α - θHat n ω)‖} := by
    ext n; congr 2; ext ω; simp only [← smul_sub, sub_sub_sub_cancel_right]
  rw [h_eq]
  exact tendstoInProbability_sqrt_mul_bayesEstimator_sub_mle hReg hA0 hA1 hA2 hA3 hk₀ hε

/-- **Remark 3 (Misspecified Sandwich Covariance)** (lines 192–194): when the asymptotic
covariance of the (pseudo) MLE has the sandwich form
$\tilde{V}_{\theta^*} = V_{\theta^*}^{-1} M_{\theta^*} V_{\theta^*}^{-1}$, Theorem 2 yields
$\sqrt{n}(\hat{\theta}^B - \theta^*) \xrightarrow{d}
\mathcal{N}(0, V_{\theta^*}^{-1} M_{\theta^*} V_{\theta^*}^{-1})$ under $P_{0,n}$. -/
theorem tendstoInDistribution_sqrt_mul_bayesEstimator_sub_true_sandwich
    {P₀ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {θStar : EuclideanSpace ℝ ι} {V M : Matrix ι ι ℝ} {k₀ : ℕ}
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hA0 : AssumptionA0 P₀ Θ θHat θStar (V⁻¹ * M * V⁻¹))
    (hA1 : AssumptionA1 π Θ θStar)
    (hA2 : AssumptionA2 P₀ f θHat θStar V)
    (hA3 : AssumptionA3 P₀ f π Θ α θStar k₀)
    (hk₀ : 1 ≤ k₀) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦ Real.sqrt (n : ℝ) • (bayesEstimator (f n ω) π Θ α - θStar))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P₀
      (multivariateGaussian 0 (V⁻¹ * M * V⁻¹)) :=
  tendstoInDistribution_sqrt_mul_bayesEstimator_sub_true hReg hA0 hA1 hA2 hA3 hk₀

end BayesEstimatorAsymptotics

end Papers.arxiv_2310_07900
