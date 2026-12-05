module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Quétant, Yury Belousov, Vitaliy
   Kinakh, Slava Voloshynovskiy, "TURBO: The Swiss Knife of Auto-Encoders", arXiv:2311.06527
   (v1), https://arxiv.org/abs/2311.06527v1, DOI: https://doi.org/10.3390/e25101471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Papers.arxiv_2311_06527.Bottleneck
public import Papers.arxiv_2311_06527.TurboBounds

/-!
# TURBO Objective Functions, Model Specializations, Flows, and Gaussian Threshold

Formalizes Section 4 (`sec:turbo`) of Quétant, Belousov, Kinakh, and Voloshynovskiy
(`arXiv:2311.06527v1`), together with the independence case (`sec:notations`), exponential-deviation
likelihoods (`sec:background`, `sec:turbo`), normalizing flow pushforward and change-of-variables
equivalence (`eq:loss_flow`), and the Gaussian differential entropy positivity threshold
(`app:turbo_direct_encoder`).

## Main declarations

* `Papers.arxiv_2311_06527.turboDirectLoss`, `Papers.arxiv_2311_06527.turboReverseLoss`,
  `Papers.arxiv_2311_06527.turboLoss`, `Papers.arxiv_2311_06527.weightedTurboLoss`: direct,
  reverse, full, and weighted term-switching TURBO objectives (`eq:loss_direct`, `eq:loss_reverse`,
  `eq:loss_turbo`), their eight-term expansion, and the connected mutual-information and
  entropy-shifted variational bounds (`neg_turboLoss_le_mutualInfo`, `neg_turboLoss_le_sub_entropy`)
  derived from `TurboBounds.lean`.
* `Papers.arxiv_2311_06527.aaeLoss`, `Papers.arxiv_2311_06527.ganLoss`,
  `Papers.arxiv_2311_06527.pix2pixLoss`, `Papers.arxiv_2311_06527.cycleganLoss`,
  `Papers.arxiv_2311_06527.flowPushforwardMeasure`,
  `Papers.arxiv_2311_06527.flowPushforwardDensity`, `Papers.arxiv_2311_06527.flowMeasLoss`,
  `Papers.arxiv_2311_06527.flowLoss`, `Papers.arxiv_2311_06527.alaeLoss`: specializations to
  AAE (`eq:loss_aae`), GAN/WGAN (`eq:loss_gan`), pix2pix/SRGAN (`eq:loss_pix2pix`), CycleGAN
  (`eq:loss_cyclegan`), Normalizing Flows (`eq:loss_flow`, including Dirac-kernel pushforward,
  Jacobian change of variables, and KLD-vs-MLE equivalence), and ALAE (`eq:loss_alae`).
* `Papers.arxiv_2311_06527.gaussianPDFReal_densityDiffEntropy`,
  `Papers.arxiv_2311_06527.gaussianPDFReal_densityDiffEntropy_nonneg_iff`: Gaussian differential
  entropy $h(\mathcal{N}(\mu,\sigma^2)) = \frac{1}{2}\log(2\pi e\sigma^2)$ bridged from
  `InformationTheory.diffEntropy_gaussianReal` and non-negativity criterion
  $\sigma^2 \ge (2\pi e)^{-1}$ (`app:turbo_direct_encoder`, lines 58--60).

## Source correspondence

* `\label{sec:notations}` (`tex/notations.tex`, line 9):
  independent random variables specialization.
* `\label{sec:turbo}` (`tex/turbo.tex`): direct loss
  `\label{eq:loss_direct}`, reverse loss `\label{eq:loss_reverse}`, full TURBO loss
  `\label{eq:loss_turbo}`, and specializations `\label{eq:loss_aae}`,
  `\label{eq:loss_alae}`.
* `\label{app:turbo_direct_encoder}` (`tex/appendix/turbo.tex`,
  lines 58--60): Gaussian differential entropy positivity threshold.

## Formalization Notes

None.
-/

public section

open MeasureTheory InformationTheory PaperLib.InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2311_06527

section Independence

variable {X Z : Type*}

/-- **First marginal under independence** (`sec:notations`, line 9): when
$p(\mathbf{x},\mathbf{z}) = p(\mathbf{x})p(\mathbf{z})$ and $\int p(\mathbf{z})\,d\mu_Z = 1$,
marginalizing over $\mathbf{z}$ recovers $p(\mathbf{x})$. -/
theorem dataMarginalX_of_prod [MeasurableSpace Z] (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ)
    (hpZ_one : ∫ z, pZ z ∂μZ = 1) :
    dataMarginalX μZ (fun xz ↦ pX xz.1 * pZ xz.2) = pX := by
  ext x
  rw [dataMarginalX_apply]
  dsimp only
  rw [integral_const_mul, hpZ_one, mul_one]

/-- **Second marginal under independence** (`sec:notations`, line 9): when
$p(\mathbf{x},\mathbf{z}) = p(\mathbf{x})p(\mathbf{z})$ and $\int p(\mathbf{x})\,d\mu_X = 1$,
marginalizing over $\mathbf{x}$ recovers $p(\mathbf{z})$. -/
theorem dataMarginalZ_of_prod [MeasurableSpace X] (μX : Measure X) (pX : X → ℝ) (pZ : Z → ℝ)
    (hpX_one : ∫ x, pX x ∂μX = 1) :
    dataMarginalZ μX (fun xz ↦ pX xz.1 * pZ xz.2) = pZ := by
  ext z
  rw [dataMarginalZ_apply]
  dsimp only
  rw [integral_mul_const, hpX_one, one_mul]

/-- **Vanishing mutual information under independence** (`sec:notations`, line 9): when
$p(\mathbf{x},\mathbf{z}) = p(\mathbf{x})p(\mathbf{z})$, $I(\mathbf{X};\mathbf{Z}) = 0$. -/
theorem densityMutualInfo_of_prod [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (pZ : Z → ℝ) :
    densityMutualInfo μX μZ (fun xz ↦ pX xz.1 * pZ xz.2) pX pZ = 0 := by
  rw [densityMutualInfo_def]
  refine integral_eq_zero_of_ae (ae_of_all _ fun xz ↦ ?_)
  by_cases hx : pX xz.1 = 0
  · simp [hx]
  · by_cases hz : pZ xz.2 = 0
    · simp [hz]
    · simp [div_self (mul_ne_zero hx hz)]

end Independence

section TurboLosses

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- **TURBO direct-path loss** (`eq:loss_direct`):
$\mathcal{L}^{\mathrm{direct}}(\phi,\theta) = -\mathcal{I}_\phi^{\mathrm{z}}(\mathbf{X};\mathbf{Z})
- \lambda_D\,\mathcal{I}_{\phi,\theta}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}})$. -/
@[expose] noncomputable def turboDirectLoss (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD : ℝ) : ℝ :=
  -miBoundDirectZ μX μZ pXZ pX pZ q - lambdaD * miBoundDirectX μX μZ pX q p

/-- Definitional unfolding of `turboDirectLoss`. -/
theorem turboDirectLoss_def (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD : ℝ) :
    turboDirectLoss μX μZ pXZ pX pZ q p lambdaD =
      -miBoundDirectZ μX μZ pXZ pX pZ q - lambdaD * miBoundDirectX μX μZ pX q p :=
  rfl

/-- **Four-term expansion of the direct-path loss** (`eq:loss_direct`):
$\mathcal{L}^{\mathrm{direct}}(\phi,\theta) = \mathcal{L}_{\tilde{\mathrm{z}}} +
\mathcal{D}_{\tilde{\mathrm{z}}} + \lambda_D \mathcal{L}_{\hat{\mathrm{x}}} +
\lambda_D \mathcal{D}_{\hat{\mathrm{x}}}$. -/
theorem turboDirectLoss_eq_expanded (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD : ℝ) :
    turboDirectLoss μX μZ pXZ pX pZ q p lambdaD =
      lossZtilde μX μZ pXZ q + divZtilde μX μZ pX pZ q +
        lambdaD * lossXhat μX μZ pX q p + lambdaD * divXhat μX μZ pX q p := by
  rw [turboDirectLoss_def, miBoundDirectZ_def, miBoundDirectX_def]
  ring

/-- **TURBO reverse-path loss** (`eq:loss_reverse`):
$\mathcal{L}^{\mathrm{reverse}}(\phi,\theta) =
-\mathcal{I}_\theta^{\mathrm{x}}(\mathbf{X};\mathbf{Z})
- \lambda_R\,\mathcal{I}_{\phi,\theta}^{\mathrm{z}}(\tilde{\mathbf{X}};\mathbf{Z})$. -/
@[expose] noncomputable def turboReverseLoss (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaR : ℝ) : ℝ :=
  -miBoundReverseX μX μZ pXZ pX pZ p - lambdaR * miBoundReverseZ μX μZ pZ p q

/-- Definitional unfolding of `turboReverseLoss`. -/
theorem turboReverseLoss_def (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaR : ℝ) :
    turboReverseLoss μX μZ pXZ pX pZ q p lambdaR =
      -miBoundReverseX μX μZ pXZ pX pZ p - lambdaR * miBoundReverseZ μX μZ pZ p q :=
  rfl

/-- **Four-term expansion of the reverse-path loss** (`eq:loss_reverse`):
$\mathcal{L}^{\mathrm{reverse}}(\phi,\theta) = \mathcal{L}_{\tilde{\mathrm{x}}} +
\mathcal{D}_{\tilde{\mathrm{x}}} + \lambda_R \mathcal{L}_{\hat{\mathrm{z}}} +
\lambda_R \mathcal{D}_{\hat{\mathrm{z}}}$. -/
theorem turboReverseLoss_eq_expanded (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaR : ℝ) :
    turboReverseLoss μX μZ pXZ pX pZ q p lambdaR =
      lossXtilde μX μZ pXZ p + divXtilde μX μZ pX pZ p +
        lambdaR * lossZhat μX μZ pZ p q + lambdaR * divZhat μX μZ pZ p q := by
  rw [turboReverseLoss_def, miBoundReverseX_def, miBoundReverseZ_def]
  ring

/-- **Complete TURBO loss** (`eq:loss_turbo`):
$\mathcal{L}^{\mathrm{TURBO}}(\phi,\theta) = \mathcal{L}^{\mathrm{direct}}(\phi,\theta) +
\lambda_T\,\mathcal{L}^{\mathrm{reverse}}(\phi,\theta)$. -/
@[expose] noncomputable def turboLoss (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD lambdaR lambdaT : ℝ) : ℝ :=
  turboDirectLoss μX μZ pXZ pX pZ q p lambdaD +
    lambdaT * turboReverseLoss μX μZ pXZ pX pZ q p lambdaR

/-- Definitional unfolding of `turboLoss`. -/
theorem turboLoss_def (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD lambdaR lambdaT : ℝ) :
    turboLoss μX μZ pXZ pX pZ q p lambdaD lambdaR lambdaT =
      turboDirectLoss μX μZ pXZ pX pZ q p lambdaD +
        lambdaT * turboReverseLoss μX μZ pXZ pX pZ q p lambdaR :=
  rfl

/-- **Eight-term expansion of the complete TURBO loss** (`eq:loss_turbo`):
$$\mathcal{L}^{\mathrm{TURBO}}(\phi,\theta) = \mathcal{L}_{\tilde{\mathrm{z}}} +
\mathcal{D}_{\tilde{\mathrm{z}}} + \lambda_D \mathcal{L}_{\hat{\mathrm{x}}} +
\lambda_D \mathcal{D}_{\hat{\mathrm{x}}} + \lambda_T \mathcal{L}_{\tilde{\mathrm{x}}} +
\lambda_T \mathcal{D}_{\tilde{\mathrm{x}}} + \lambda_T\lambda_R \mathcal{L}_{\hat{\mathrm{z}}} +
\lambda_T\lambda_R \mathcal{D}_{\hat{\mathrm{z}}}.$$ -/
theorem turboLoss_eq_eight_terms (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD lambdaR lambdaT : ℝ) :
    turboLoss μX μZ pXZ pX pZ q p lambdaD lambdaR lambdaT =
      lossZtilde μX μZ pXZ q + divZtilde μX μZ pX pZ q +
        lambdaD * lossXhat μX μZ pX q p + lambdaD * divXhat μX μZ pX q p +
        lambdaT * lossXtilde μX μZ pXZ p + lambdaT * divXtilde μX μZ pX pZ p +
        lambdaT * lambdaR * lossZhat μX μZ pZ p q +
        lambdaT * lambdaR * divZhat μX μZ pZ p q := by
  rw [turboLoss_def, turboDirectLoss_eq_expanded, turboReverseLoss_eq_expanded]
  ring

/-- **Weighted TURBO objective** (`eq:loss_turbo`, `sec:turbo` line 8): parametric eight-weight
extension of `turboLoss` enabling model specializations by switching individual terms on or off. -/
@[expose] noncomputable def weightedTurboLoss (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ : ℝ) : ℝ :=
  w₁ * lossZtilde μX μZ pXZ q + w₂ * divZtilde μX μZ pX pZ q +
    w₃ * lossXhat μX μZ pX q p + w₄ * divXhat μX μZ pX q p +
    w₅ * lossXtilde μX μZ pXZ p + w₆ * divXtilde μX μZ pX pZ p +
    w₇ * lossZhat μX μZ pZ p q + w₈ * divZhat μX μZ pZ p q

/-- Definitional unfolding of `weightedTurboLoss`. -/
theorem weightedTurboLoss_def (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ : ℝ) :
    weightedTurboLoss μX μZ pXZ pX pZ q p w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ =
      w₁ * lossZtilde μX μZ pXZ q + w₂ * divZtilde μX μZ pX pZ q +
        w₃ * lossXhat μX μZ pX q p + w₄ * divXhat μX μZ pX q p +
        w₅ * lossXtilde μX μZ pXZ p + w₆ * divXtilde μX μZ pX pZ p +
        w₇ * lossZhat μX μZ pZ p q + w₈ * divZhat μX μZ pZ p q :=
  rfl

/-- At canonical TURBO weights `(1, 1, λ_D, λ_D, λ_T, λ_T, λ_T λ_R, λ_T λ_R)`,
`weightedTurboLoss` coincides with `turboLoss`. -/
theorem weightedTurboLoss_eq_turboLoss (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD lambdaR lambdaT : ℝ) :
    weightedTurboLoss μX μZ pXZ pX pZ q p
        1 1 lambdaD lambdaD lambdaT lambdaT (lambdaT * lambdaR) (lambdaT * lambdaR) =
      turboLoss μX μZ pXZ pX pZ q p lambdaD lambdaR lambdaT := by
  rw [weightedTurboLoss_def, turboLoss_eq_eight_terms]
  ring

private theorem neg_turboLoss_le_of_bounds (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    {lambdaD lambdaR lambdaT b₁ b₂ b₃ b₄ : ℝ}
    (hD : 0 ≤ lambdaD) (hR : 0 ≤ lambdaR) (hT : 0 ≤ lambdaT)
    (hb1 : miBoundDirectZ μX μZ pXZ pX pZ q ≤ b₁)
    (hb2 : miBoundDirectX μX μZ pX q p ≤ b₂)
    (hb3 : miBoundReverseX μX μZ pXZ pX pZ p ≤ b₃)
    (hb4 : miBoundReverseZ μX μZ pZ p q ≤ b₄) :
    -turboLoss μX μZ pXZ pX pZ q p lambdaD lambdaR lambdaT ≤
      b₁ + lambdaD * b₂ + lambdaT * b₃ + lambdaT * lambdaR * b₄ := by
  rw [turboLoss_def, turboDirectLoss_def, turboReverseLoss_def]
  have h1 := mul_le_mul_of_nonneg_left hb2 hD
  have h2 := mul_le_mul_of_nonneg_left hb4 hR
  have h3 := mul_le_mul_of_nonneg_left (add_le_add hb3 h2) hT
  linarith

/-- **Variational mutual-information upper bound for the negated TURBO loss** (`eq:loss_turbo`,
`sec:turbo` lines 126--139): under valid density, chain-factorization, support, integrability,
and cross-entropy non-negativity assumptions with $\lambda_D, \lambda_R, \lambda_T \ge 0$,
$-\mathcal{L}^{\mathrm{TURBO}}(\phi,\theta) \le I(\mathbf{X};\mathbf{Z}) +
\lambda_D I_\phi(\mathbf{X};\tilde{\mathbf{Z}}) + \lambda_T I(\mathbf{X};\mathbf{Z}) +
\lambda_T\lambda_R I_\theta(\tilde{\mathbf{X}};\mathbf{Z})$. -/
theorem neg_turboLoss_le_mutualInfo {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pXZ : X × Z → ℝ} {pX : X → ℝ} {pZ : Z → ℝ}
    {pZGivenX : X → Z → ℝ} {pXGivenZ : Z → X → ℝ} {q : X → Z → ℝ} {p : Z → X → ℝ}
    {lambdaD lambdaR lambdaT : ℝ} (hD : 0 ≤ lambdaD) (hR : 0 ≤ lambdaR) (hT : 0 ≤ lambdaT)
    (hpX₀ : ∀ x, 0 ≤ pX x) (hpZ₀ : ∀ z, 0 ≤ pZ z)
    (hpZGivenX₀ : ∀ x z, 0 ≤ pZGivenX x z) (hpXGivenZ₀ : ∀ z x, 0 ≤ pXGivenZ z x)
    (hq₀ : ∀ x z, 0 ≤ q x z) (hp₀ : ∀ z x, 0 ≤ p z x)
    (hpZGivenX_one : ∀ x, 0 < pX x → ∫ z, pZGivenX x z ∂μZ = 1)
    (hpXGivenZ_one : ∀ z, 0 < pZ z → ∫ x, pXGivenZ z x ∂μX = 1)
    (hq_one : ∀ x, ∫ z, q x z ∂μZ = 1) (hp_one : ∀ z, ∫ x, p z x ∂μX = 1)
    (hp_chain_z : ∀ x z, pXZ (x, z) = pZGivenX x z * pX x)
    (hp_chain_x : ∀ x z, pXZ (x, z) = pXGivenZ z x * pZ z)
    (hfst : ∀ x, ∫ z, pXZ (x, z) ∂μZ = pX x) (hsnd : ∀ z, ∫ x, pXZ (x, z) ∂μX = pZ z)
    (hsupp_q : ∀ x z, pZGivenX x z ≠ 0 → q x z ≠ 0)
    (hsupp_p_rev_q : ∀ z x, encoderReverseCond μX pX q z x ≠ 0 → p z x ≠ 0)
    (hsupp_p : ∀ z x, pXGivenZ z x ≠ 0 → p z x ≠ 0)
    (hsupp_q_rev_p : ∀ x z, decoderReverseCond μZ pZ p x z ≠ 0 → q x z ≠ 0)
    (hsupp_qTil : ∀ z, pZ z ≠ 0 → encoderLatentMarginal μX pX q z ≠ 0)
    (hsupp_qTil_zero : ∀ x z, encoderLatentMarginal μX pX q z = 0 → encoderJoint pX q (x, z) = 0)
    (hsupp_pHat : ∀ x, pX x ≠ 0 → decoderReconMarginal μX μZ pX q p x ≠ 0)
    (hsupp_pTil : ∀ x, pX x ≠ 0 → decoderDataMarginal μZ pZ p x ≠ 0)
    (hsupp_pTil_zero : ∀ x z, decoderDataMarginal μZ pZ p x = 0 → decoderJoint pZ p (x, z) = 0)
    (hsupp_qHat : ∀ z, pZ z ≠ 0 → encoderReconMarginal μX μZ pZ p q z ≠ 0)
    (hint_pXZ_pX : Integrable (fun xz ↦ pXZ xz * Real.log (pX xz.1)) (μX.prod μZ))
    (hint_pXZ_pZ : Integrable (fun xz ↦ pXZ xz * Real.log (pZ xz.2)) (μX.prod μZ))
    (hint_pXZ_q : Integrable (fun xz ↦ pXZ xz * Real.log (q xz.1 xz.2)) (μX.prod μZ))
    (hint_pXZ_p : Integrable (fun xz ↦ pXZ xz * Real.log (p xz.2 xz.1)) (μX.prod μZ))
    (hint_pXZ_qTil : Integrable
      (fun xz ↦ pXZ xz * Real.log (encoderLatentMarginal μX pX q xz.2)) (μX.prod μZ))
    (hint_pXZ_pTil : Integrable
      (fun xz ↦ pXZ xz * Real.log (decoderDataMarginal μZ pZ p xz.1)) (μX.prod μZ))
    (hint_pXZ_z : Integrable
      (fun xz ↦ pXZ xz * Real.log (pZGivenX xz.1 xz.2 / q xz.1 xz.2)) (μX.prod μZ))
    (hint_pXZ_x : Integrable
      (fun xz ↦ pXZ xz * Real.log (pXGivenZ xz.2 xz.1 / p xz.2 xz.1)) (μX.prod μZ))
    (hint_enc_pX : Integrable
      (fun xz ↦ encoderJoint pX q xz * Real.log (pX xz.1)) (μX.prod μZ))
    (hint_enc_p : Integrable
      (fun xz ↦ encoderJoint pX q xz * Real.log (p xz.2 xz.1)) (μX.prod μZ))
    (hint_enc_pHat : Integrable
      (fun xz ↦ encoderJoint pX q xz * Real.log (decoderReconMarginal μX μZ pX q p xz.1))
      (μX.prod μZ))
    (hint_enc_rev : Integrable (fun xz ↦ encoderJoint pX q xz *
      Real.log (encoderReverseCond μX pX q xz.2 xz.1 / p xz.2 xz.1)) (μX.prod μZ))
    (hint_dec_pZ : Integrable
      (fun xz ↦ decoderJoint pZ p xz * Real.log (pZ xz.2)) (μX.prod μZ))
    (hint_dec_q : Integrable
      (fun xz ↦ decoderJoint pZ p xz * Real.log (q xz.1 xz.2)) (μX.prod μZ))
    (hint_dec_qHat : Integrable
      (fun xz ↦ decoderJoint pZ p xz * Real.log (encoderReconMarginal μX μZ pZ p q xz.2))
      (μX.prod μZ))
    (hint_dec_rev : Integrable (fun xz ↦ decoderJoint pZ p xz *
      Real.log (decoderReverseCond μZ pZ p xz.1 xz.2 / q xz.1 xz.2)) (μX.prod μZ))
    (hceZ_til : 0 ≤ densityCrossEntropy μZ pZ (encoderLatentMarginal μX pX q))
    (hceX_hat : 0 ≤ densityCrossEntropy μX pX (decoderReconMarginal μX μZ pX q p))
    (hceX_til : 0 ≤ densityCrossEntropy μX pX (decoderDataMarginal μZ pZ p))
    (hceZ_hat : 0 ≤ densityCrossEntropy μZ pZ (encoderReconMarginal μX μZ pZ p q)) :
    -turboLoss μX μZ pXZ pX pZ q p lambdaD lambdaR lambdaT ≤
      densityMutualInfo μX μZ pXZ pX pZ +
        lambdaD * evolvingMutualInfoEncoder μX μZ pX q +
        lambdaT * densityMutualInfo μX μZ pXZ pX pZ +
        lambdaT * lambdaR * evolvingMutualInfoDecoder μX μZ pZ p := by
  have hsupp_pZ : ∀ xz, pXZ xz ≠ 0 → pZ xz.2 ≠ 0 := fun xz h0 ↦ by
    rw [hp_chain_x xz.1 xz.2] at h0
    exact right_ne_zero_of_mul h0
  have hsupp_pX : ∀ xz, pXZ xz ≠ 0 → pX xz.1 ≠ 0 := fun xz h0 ↦ by
    rw [hp_chain_z xz.1 xz.2] at h0
    exact right_ne_zero_of_mul h0
  exact neg_turboLoss_le_of_bounds μX μZ pXZ pX pZ q p hD hR hT
    (miBoundDirectZ_le_mutualInfo hsupp_pZ hint_pXZ_pZ hint_pXZ_q hsnd hsupp_qTil
      hint_pXZ_qTil hp_chain_z hint_pXZ_z hpX₀ hpZGivenX₀ hq₀ hpZGivenX_one hq_one
      hsupp_q hceZ_til)
    (miBoundDirectX_le_evolvingMutualInfo hint_enc_pX hint_enc_p hq_one hsupp_pHat
      hint_enc_pHat hsupp_qTil_zero hint_enc_rev hpX₀ hq₀ hp₀ hp_one hsupp_p_rev_q hceX_hat)
    (miBoundReverseX_le_mutualInfo hsupp_pX hint_pXZ_pX hint_pXZ_p hfst hsupp_pTil
      hint_pXZ_pTil hp_chain_x hint_pXZ_x hpZ₀ hpXGivenZ₀ hp₀ hpXGivenZ_one hp_one
      hsupp_p hceX_til)
    (miBoundReverseZ_le_evolvingMutualInfo hint_dec_pZ hint_dec_q hp_one hsupp_qHat
      hint_dec_qHat hsupp_pTil_zero hint_dec_rev hpZ₀ hp₀ hq₀ hq_one hsupp_q_rev_p hceZ_hat)

/-- **Unconditional entropy-shifted upper bound for the negated TURBO loss** (`sec:turbo`,
`app:turbo_direct_encoder`--`app:turbo_reverse_encoder`): valid for both discrete and continuous
normalized densities without cross-entropy non-negativity assumptions. -/
theorem neg_turboLoss_le_sub_entropy {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pXZ : X × Z → ℝ} {pX : X → ℝ} {pZ : Z → ℝ}
    {pZGivenX : X → Z → ℝ} {pXGivenZ : Z → X → ℝ} {q : X → Z → ℝ} {p : Z → X → ℝ}
    {lambdaD lambdaR lambdaT : ℝ} (hD : 0 ≤ lambdaD) (hR : 0 ≤ lambdaR) (hT : 0 ≤ lambdaT)
    (hpX₀ : ∀ x, 0 ≤ pX x) (hpZ₀ : ∀ z, 0 ≤ pZ z)
    (hpZGivenX₀ : ∀ x z, 0 ≤ pZGivenX x z) (hpXGivenZ₀ : ∀ z x, 0 ≤ pXGivenZ z x)
    (hq₀ : ∀ x z, 0 ≤ q x z) (hp₀ : ∀ z x, 0 ≤ p z x)
    (hpX_one : ∫ x, pX x ∂μX = 1) (hpZ_one : ∫ z, pZ z ∂μZ = 1)
    (hqTil_one : ∫ z, encoderLatentMarginal μX pX q z ∂μZ = 1)
    (hpHat_one : ∫ x, decoderReconMarginal μX μZ pX q p x ∂μX = 1)
    (hpTil_one : ∫ x, decoderDataMarginal μZ pZ p x ∂μX = 1)
    (hqHat_one : ∫ z, encoderReconMarginal μX μZ pZ p q z ∂μZ = 1)
    (hpZGivenX_one : ∀ x, 0 < pX x → ∫ z, pZGivenX x z ∂μZ = 1)
    (hpXGivenZ_one : ∀ z, 0 < pZ z → ∫ x, pXGivenZ z x ∂μX = 1)
    (hq_one : ∀ x, ∫ z, q x z ∂μZ = 1) (hp_one : ∀ z, ∫ x, p z x ∂μX = 1)
    (hp_chain_z : ∀ x z, pXZ (x, z) = pZGivenX x z * pX x)
    (hp_chain_x : ∀ x z, pXZ (x, z) = pXGivenZ z x * pZ z)
    (hfst : ∀ x, ∫ z, pXZ (x, z) ∂μZ = pX x) (hsnd : ∀ z, ∫ x, pXZ (x, z) ∂μX = pZ z)
    (hsupp_q : ∀ x z, pZGivenX x z ≠ 0 → q x z ≠ 0)
    (hsupp_p_rev_q : ∀ z x, encoderReverseCond μX pX q z x ≠ 0 → p z x ≠ 0)
    (hsupp_p : ∀ z x, pXGivenZ z x ≠ 0 → p z x ≠ 0)
    (hsupp_q_rev_p : ∀ x z, decoderReverseCond μZ pZ p x z ≠ 0 → q x z ≠ 0)
    (hsupp_qTil : ∀ z, pZ z ≠ 0 → encoderLatentMarginal μX pX q z ≠ 0)
    (hsupp_qTil_zero : ∀ x z, encoderLatentMarginal μX pX q z = 0 → encoderJoint pX q (x, z) = 0)
    (hsupp_pHat : ∀ x, pX x ≠ 0 → decoderReconMarginal μX μZ pX q p x ≠ 0)
    (hsupp_pTil : ∀ x, pX x ≠ 0 → decoderDataMarginal μZ pZ p x ≠ 0)
    (hsupp_pTil_zero : ∀ x z, decoderDataMarginal μZ pZ p x = 0 → decoderJoint pZ p (x, z) = 0)
    (hsupp_qHat : ∀ z, pZ z ≠ 0 → encoderReconMarginal μX μZ pZ p q z ≠ 0)
    (hint_pXZ_pX : Integrable (fun xz ↦ pXZ xz * Real.log (pX xz.1)) (μX.prod μZ))
    (hint_pXZ_pZ : Integrable (fun xz ↦ pXZ xz * Real.log (pZ xz.2)) (μX.prod μZ))
    (hint_pXZ_q : Integrable (fun xz ↦ pXZ xz * Real.log (q xz.1 xz.2)) (μX.prod μZ))
    (hint_pXZ_p : Integrable (fun xz ↦ pXZ xz * Real.log (p xz.2 xz.1)) (μX.prod μZ))
    (hint_pXZ_qTil : Integrable
      (fun xz ↦ pXZ xz * Real.log (encoderLatentMarginal μX pX q xz.2)) (μX.prod μZ))
    (hint_pXZ_pTil : Integrable
      (fun xz ↦ pXZ xz * Real.log (decoderDataMarginal μZ pZ p xz.1)) (μX.prod μZ))
    (hint_pXZ_z : Integrable
      (fun xz ↦ pXZ xz * Real.log (pZGivenX xz.1 xz.2 / q xz.1 xz.2)) (μX.prod μZ))
    (hint_pXZ_x : Integrable
      (fun xz ↦ pXZ xz * Real.log (pXGivenZ xz.2 xz.1 / p xz.2 xz.1)) (μX.prod μZ))
    (hint_enc_pX : Integrable
      (fun xz ↦ encoderJoint pX q xz * Real.log (pX xz.1)) (μX.prod μZ))
    (hint_enc_p : Integrable
      (fun xz ↦ encoderJoint pX q xz * Real.log (p xz.2 xz.1)) (μX.prod μZ))
    (hint_enc_pHat : Integrable
      (fun xz ↦ encoderJoint pX q xz * Real.log (decoderReconMarginal μX μZ pX q p xz.1))
      (μX.prod μZ))
    (hint_enc_rev : Integrable (fun xz ↦ encoderJoint pX q xz *
      Real.log (encoderReverseCond μX pX q xz.2 xz.1 / p xz.2 xz.1)) (μX.prod μZ))
    (hint_dec_pZ : Integrable
      (fun xz ↦ decoderJoint pZ p xz * Real.log (pZ xz.2)) (μX.prod μZ))
    (hint_dec_q : Integrable
      (fun xz ↦ decoderJoint pZ p xz * Real.log (q xz.1 xz.2)) (μX.prod μZ))
    (hint_dec_qHat : Integrable
      (fun xz ↦ decoderJoint pZ p xz * Real.log (encoderReconMarginal μX μZ pZ p q xz.2))
      (μX.prod μZ))
    (hint_dec_rev : Integrable (fun xz ↦ decoderJoint pZ p xz *
      Real.log (decoderReverseCond μZ pZ p xz.1 xz.2 / q xz.1 xz.2)) (μX.prod μZ)) :
    -turboLoss μX μZ pXZ pX pZ q p lambdaD lambdaR lambdaT ≤
      (densityMutualInfo μX μZ pXZ pX pZ - densityDiffEntropy μZ pZ) +
        lambdaD * (evolvingMutualInfoEncoder μX μZ pX q - densityDiffEntropy μX pX) +
        lambdaT * (densityMutualInfo μX μZ pXZ pX pZ - densityDiffEntropy μX pX) +
        lambdaT * lambdaR * (evolvingMutualInfoDecoder μX μZ pZ p - densityDiffEntropy μZ pZ) := by
  have hsupp_pZ : ∀ xz, pXZ xz ≠ 0 → pZ xz.2 ≠ 0 := fun xz h0 ↦ by
    rw [hp_chain_x xz.1 xz.2] at h0
    exact right_ne_zero_of_mul h0
  have hsupp_pX : ∀ xz, pXZ xz ≠ 0 → pX xz.1 ≠ 0 := fun xz h0 ↦ by
    rw [hp_chain_z xz.1 xz.2] at h0
    exact right_ne_zero_of_mul h0
  exact neg_turboLoss_le_of_bounds μX μZ pXZ pX pZ q p hD hR hT
    (miBoundDirectZ_le_sub_entropy hsupp_pZ hint_pXZ_pZ hint_pXZ_q hsnd hsupp_qTil
      hint_pXZ_qTil hp_chain_z hint_pXZ_z hpX₀ hpZGivenX₀ hq₀ hpZGivenX_one hq_one
      hsupp_q hpZ₀ hpZ_one hqTil_one)
    (miBoundDirectX_le_sub_entropy hint_enc_pX hint_enc_p hq_one hsupp_pHat
      hint_enc_pHat hsupp_qTil_zero hint_enc_rev hpX₀ hq₀ hp₀ hp_one hsupp_p_rev_q
      hpX_one hpHat_one)
    (miBoundReverseX_le_sub_entropy hsupp_pX hint_pXZ_pX hint_pXZ_p hfst hsupp_pTil
      hint_pXZ_pTil hp_chain_x hint_pXZ_x hpZ₀ hpXGivenZ₀ hp₀ hpXGivenZ_one hp_one
      hsupp_p hpX₀ hpX_one hpTil_one)
    (miBoundReverseZ_le_sub_entropy hint_dec_pZ hint_dec_q hp_one hsupp_qHat
      hint_dec_qHat hsupp_pTil_zero hint_dec_rev hpZ₀ hp₀ hq₀ hq_one hsupp_q_rev_p
      hpZ_one hqHat_one)

end TurboLosses

section ModelSpecializations

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- **Adversarial Auto-Encoder (AAE) loss** (`eq:loss_aae`):
$\mathcal{L}^{\mathrm{AAE}}(\phi,\theta) = \mathcal{D}_{\tilde{\mathrm{z}}} +
\lambda_D\,\mathcal{L}_{\hat{\mathrm{x}}}$. -/
@[expose] noncomputable def aaeLoss (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ) (lambdaD : ℝ) : ℝ :=
  divZtilde μX μZ pX pZ q + lambdaD * lossXhat μX μZ pX q p

/-- Definitional unfolding of `aaeLoss`. -/
theorem aaeLoss_def (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ) (lambdaD : ℝ) :
    aaeLoss μX μZ pX pZ q p lambdaD =
      divZtilde μX μZ pX pZ q + lambdaD * lossXhat μX μZ pX q p :=
  rfl

/-- **AAE as the second and third terms of `turboDirectLoss`** (`eq:loss_aae`). -/
theorem turboDirectLoss_eq_aaeLoss_add (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD : ℝ) :
    turboDirectLoss μX μZ pXZ pX pZ q p lambdaD =
      aaeLoss μX μZ pX pZ q p lambdaD +
        lossZtilde μX μZ pXZ q + lambdaD * divXhat μX μZ pX q p := by
  rw [turboDirectLoss_eq_expanded, aaeLoss_def]
  ring

/-- **Restriction of `weightedTurboLoss` to AAE** (`eq:loss_aae`, `fig/related_aae.pdf`): keeping
only $\mathcal{D}_{\tilde{\mathrm{z}}}$ and $\lambda_D \mathcal{L}_{\hat{\mathrm{x}}}$
(`w₂ = 1, w₃ = λ_D`, all other term weights `0`) recovers `aaeLoss`. -/
theorem weightedTurboLoss_restrict_aae (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD : ℝ) :
    weightedTurboLoss μX μZ pXZ pX pZ q p 0 1 lambdaD 0 0 0 0 0 =
      aaeLoss μX μZ pX pZ q p lambdaD := by
  rw [weightedTurboLoss_def, aaeLoss_def]
  ring

/-- **GAN loss in TURBO notation** (`eq:loss_gan`):
$\mathcal{L}^{\mathrm{GAN}}(\theta) = \mathcal{D}_{\tilde{\mathrm{x}}}$. -/
@[expose] noncomputable def ganLoss (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (p : Z → X → ℝ) : ℝ :=
  divXtilde μX μZ pX pZ p

/-- Definitional unfolding of `ganLoss`. -/
theorem ganLoss_def (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (p : Z → X → ℝ) :
    ganLoss μX μZ pX pZ p = divXtilde μX μZ pX pZ p :=
  rfl

/-- **GAN as the second term of `turboReverseLoss`** (`eq:loss_gan`). -/
theorem turboReverseLoss_eq_ganLoss_add (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaR : ℝ) :
    turboReverseLoss μX μZ pXZ pX pZ q p lambdaR =
      ganLoss μX μZ pX pZ p + lossXtilde μX μZ pXZ p +
        lambdaR * lossZhat μX μZ pZ p q + lambdaR * divZhat μX μZ pZ p q := by
  rw [turboReverseLoss_eq_expanded, ganLoss_def]
  ring

/-- **Restriction of `weightedTurboLoss` to GAN** (`eq:loss_gan`, `fig/related_gan.pdf`): keeping
only $\mathcal{D}_{\tilde{\mathrm{x}}}$ (`w₆ = 1`, other weights `0`) recovers `ganLoss`. -/
theorem weightedTurboLoss_restrict_gan (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ) :
    weightedTurboLoss μX μZ pXZ pX pZ q p 0 0 0 0 0 1 0 0 = ganLoss μX μZ pX pZ p := by
  rw [weightedTurboLoss_def, ganLoss_def]
  ring

/-- **Equivalence of TURBO GAN loss and BIB-AE GAN loss under exact encoder marginal**
(`sec:background` §3.1.2, `eq:loss_gan`): when $\tilde{q}_\phi(\mathbf{z}) = p(\mathbf{z})$,
`ganLoss` coincides with `ganBibaeLoss`. -/
theorem ganLoss_eq_ganBibaeLoss_of_exact_encoder (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (hqT : ∀ z, encoderLatentMarginal μX pX q z = pZ z) :
    ganLoss μX μZ pX pZ p = ganBibaeLoss μX μZ pX q p := by
  rw [ganLoss_def, divXtilde_def, ganBibaeLoss_eq_reverse_of_exact_encoder μX μZ pX pZ q p hqT]

/-- **pix2pix and SRGAN loss** (`eq:loss_pix2pix`):
$\mathcal{L}^{\mathrm{pix2pix}}(\theta) = \mathcal{L}_{\tilde{\mathrm{x}}} +
\mathcal{D}_{\tilde{\mathrm{x}}}$. -/
@[expose] noncomputable def pix2pixLoss (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (p : Z → X → ℝ) : ℝ :=
  lossXtilde μX μZ pXZ p + divXtilde μX μZ pX pZ p

/-- Definitional unfolding of `pix2pixLoss`. -/
theorem pix2pixLoss_def (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (p : Z → X → ℝ) :
    pix2pixLoss μX μZ pXZ pX pZ p = lossXtilde μX μZ pXZ p + divXtilde μX μZ pX pZ p :=
  rfl

/-- **pix2pix / SRGAN as the reverse-path loss at $\lambda_R = 0$** (`eq:loss_pix2pix`). -/
theorem turboReverseLoss_zero_eq_pix2pixLoss (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ) :
    turboReverseLoss μX μZ pXZ pX pZ q p 0 = pix2pixLoss μX μZ pXZ pX pZ p := by
  rw [turboReverseLoss_eq_expanded, pix2pixLoss_def]
  ring

/-- **Restriction of `weightedTurboLoss` to pix2pix / SRGAN** (`eq:loss_pix2pix`,
`fig/related_pix2pix.pdf`). -/
theorem weightedTurboLoss_restrict_pix2pix (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ) :
    weightedTurboLoss μX μZ pXZ pX pZ q p 0 0 0 0 1 1 0 0 =
      pix2pixLoss μX μZ pXZ pX pZ p := by
  rw [weightedTurboLoss_def, pix2pixLoss_def]
  ring

/-- **CycleGAN loss** (`eq:loss_cyclegan`):
$\mathcal{L}^{\mathrm{CycleGAN}}(\phi,\theta) = \mathcal{D}_{\tilde{\mathrm{z}}} +
\lambda_D\,\mathcal{L}_{\hat{\mathrm{x}}} + \lambda_T\,\mathcal{D}_{\tilde{\mathrm{x}}} +
\lambda_T\lambda_R\,\mathcal{L}_{\hat{\mathrm{z}}}$. -/
@[expose] noncomputable def cycleganLoss (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD lambdaR lambdaT : ℝ) : ℝ :=
  divZtilde μX μZ pX pZ q + lambdaD * lossXhat μX μZ pX q p +
    lambdaT * divXtilde μX μZ pX pZ p + lambdaT * lambdaR * lossZhat μX μZ pZ p q

/-- Definitional unfolding of `cycleganLoss`. -/
theorem cycleganLoss_def (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD lambdaR lambdaT : ℝ) :
    cycleganLoss μX μZ pX pZ q p lambdaD lambdaR lambdaT =
      divZtilde μX μZ pX pZ q + lambdaD * lossXhat μX μZ pX q p +
        lambdaT * divXtilde μX μZ pX pZ p + lambdaT * lambdaR * lossZhat μX μZ pZ p q :=
  rfl

/-- **CycleGAN decomposition inside `turboLoss`** (`eq:loss_cyclegan`): `turboLoss` equals
`cycleganLoss` plus the four paired/reconstructed terms omitted in unpaired translation. -/
theorem turboLoss_eq_cycleganLoss_add (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD lambdaR lambdaT : ℝ) :
    turboLoss μX μZ pXZ pX pZ q p lambdaD lambdaR lambdaT =
      cycleganLoss μX μZ pX pZ q p lambdaD lambdaR lambdaT +
        lossZtilde μX μZ pXZ q + lambdaD * divXhat μX μZ pX q p +
        lambdaT * lossXtilde μX μZ pXZ p + lambdaT * lambdaR * divZhat μX μZ pZ p q := by
  rw [turboLoss_eq_eight_terms, cycleganLoss_def]
  ring

/-- **Restriction of `weightedTurboLoss` to CycleGAN** (`eq:loss_cyclegan`,
`fig/related_cyclegan.pdf`). -/
theorem weightedTurboLoss_restrict_cyclegan (μX : Measure X) (μZ : Measure Z)
    (pXZ : X × Z → ℝ) (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (lambdaD lambdaR lambdaT : ℝ) :
    weightedTurboLoss μX μZ pXZ pX pZ q p 0 1 lambdaD 0 0 lambdaT (lambdaT * lambdaR) 0 =
      cycleganLoss μX μZ pX pZ q p lambdaD lambdaR lambdaT := by
  rw [weightedTurboLoss_def, cycleganLoss_def]
  ring

/-- **Symmetric CycleGAN specialization** (`sec:turbo` §4.2.4, line 252): when $\lambda_T = 1$
and $\lambda_D = \lambda_R = \lambda$, `cycleganLoss` combines the two marginal divergences and
the $\lambda$-weighted cycle-consistency cross-entropies. -/
theorem cycleganLoss_symmetric (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ) (lambda : ℝ) :
    cycleganLoss μX μZ pX pZ q p lambda lambda 1 =
      divZtilde μX μZ pX pZ q + divXtilde μX μZ pX pZ p +
        lambda * (lossXhat μX μZ pX q p + lossZhat μX μZ pZ p q) := by
  rw [cycleganLoss_def]
  ring

/-- **Normalizing Flow pushforward measure** (`sec:turbo` §4.2.5, `fig/related_flow.pdf`):
pushing forward the latent distribution with density $p_Z$ along a measurable bijection
$T : Z \simeq X$ yields $T_* (p_Z\,\mu_Z)$. -/
@[expose] noncomputable def flowPushforwardMeasure (μZ : Measure Z) (pZ : Z → ℝ)
    (T : Z ≃ᵐ X) : Measure X :=
  (μZ.withDensity (fun z ↦ ENNReal.ofReal (pZ z))).map T

/-- Definitional unfolding of `flowPushforwardMeasure`. -/
theorem flowPushforwardMeasure_def (μZ : Measure Z) (pZ : Z → ℝ) (T : Z ≃ᵐ X) :
    flowPushforwardMeasure μZ pZ T = (μZ.withDensity (fun z ↦ ENNReal.ofReal (pZ z))).map T :=
  rfl

/-- **Dirac conditional representation of a Normalizing Flow** (`sec:turbo` §4.2.5,
`fig/related_flow.pdf`): the pushforward measure coincides with composing the prior measure
$p_Z\,\mu_Z$ with the deterministic Dirac Markov kernel
$\mathbf{z} \mapsto \delta_{T(\mathbf{z})}$. -/
theorem flowPushforwardMeasure_eq_bind_deterministic (μZ : Measure Z) (pZ : Z → ℝ)
    (T : Z ≃ᵐ X) :
    flowPushforwardMeasure μZ pZ T =
      ProbabilityTheory.Kernel.deterministic T T.measurable ∘ₘ
        (μZ.withDensity (fun z ↦ ENNReal.ofReal (pZ z))) := by
  rw [flowPushforwardMeasure_def, Measure.deterministic_comp_eq_map]

/-- **Measure-theoretic Normalizing Flow loss** (`eq:loss_flow`): KLD between the data measure
$p_X\,\mu_X$ and the Dirac-pushforward model measure $T_*(p_Z\,\mu_Z)$. -/
@[expose] noncomputable def flowMeasLoss (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (T : Z ≃ᵐ X) : ℝ :=
  (InformationTheory.klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (pX x)))
    (flowPushforwardMeasure μZ pZ T)).toReal

/-- Definitional unfolding of `flowMeasLoss`. -/
theorem flowMeasLoss_def (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (T : Z ≃ᵐ X) :
    flowMeasLoss μX μZ pX pZ T =
      (InformationTheory.klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (pX x)))
        (flowPushforwardMeasure μZ pZ T)).toReal :=
  rfl

section FlowJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Change-of-variables pushforward density for a Normalizing Flow** (`tex/turbo.tex:274`):
$\tilde{p}_\theta(\mathbf{x}) = p_Z(T^{-1}(\mathbf{x}))\,\lvert \det J_{T^{-1}}(\mathbf{x})\rvert$.
-/
@[expose] noncomputable def flowPushforwardDensity (pZ : E → ℝ) (Tinv : E → E)
    (Tinv' : E → E →L[ℝ] E) (x : E) : ℝ :=
  pZ (Tinv x) * |(Tinv' x).det|

/-- Evaluation lemma for `flowPushforwardDensity`. -/
@[simp, grind =]
theorem flowPushforwardDensity_apply (pZ : E → ℝ) (Tinv : E → E)
    (Tinv' : E → E →L[ℝ] E) (x : E) :
    flowPushforwardDensity pZ Tinv Tinv' x = pZ (Tinv x) * |(Tinv' x).det| :=
  rfl

/-- **Normalizing Flow objective via change of variables** (`eq:loss_flow`):
$\mathcal{L}^{\mathrm{Flow}}(\theta) = D_{\mathrm{KL}}\!\left(p(\mathbf{x}) \;\middle\Vert\;
p_Z(T^{-1}(\mathbf{x}))\,\lvert \det J_{T^{-1}}(\mathbf{x})\rvert\right)$. -/
@[expose] noncomputable def flowLoss [MeasurableSpace E] (μ : Measure E) (pX pZ : E → ℝ)
    (Tinv : E → E) (Tinv' : E → E →L[ℝ] E) : ℝ :=
  densityKLDiv μ pX (flowPushforwardDensity pZ Tinv Tinv')

/-- Definitional unfolding of `flowLoss`. -/
theorem flowLoss_def [MeasurableSpace E] (μ : Measure E) (pX pZ : E → ℝ) (Tinv : E → E)
    (Tinv' : E → E →L[ℝ] E) :
    flowLoss μ pX pZ Tinv Tinv' = densityKLDiv μ pX (flowPushforwardDensity pZ Tinv Tinv') :=
  rfl

private lemma integrable_flowPushforwardDensity [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃ᵐ E) {Tinv' : E → E →L[ℝ] E} {pZ : E → ℝ}
    (hpZ_int : Integrable pZ μ) (hTinv' : ∀ x, HasFDerivAt T.symm (Tinv' x) x) :
    Integrable (flowPushforwardDensity pZ T.symm Tinv') μ := by
  have hint : IntegrableOn pZ (T.symm '' Set.univ) μ := by
    rw [Set.image_univ_of_surjective T.symm.surjective]
    exact hpZ_int.integrableOn
  have hcov := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ
    MeasurableSet.univ (fun x _ ↦ (hTinv' x).hasFDerivWithinAt) T.symm.injective.injOn pZ).mp hint
  rw [← integrableOn_univ]
  refine hcov.congr_fun (fun x _ ↦ ?_) MeasurableSet.univ
  simp only [smul_eq_mul, flowPushforwardDensity_apply, mul_comm]

private lemma integral_flowPushforwardDensity [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃ᵐ E) {Tinv' : E → E →L[ℝ] E} {pZ : E → ℝ}
    (hTinv' : ∀ x, HasFDerivAt T.symm (Tinv' x) x) :
    ∫ x, flowPushforwardDensity pZ T.symm Tinv' x ∂μ = ∫ z, pZ z ∂μ := by
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul μ
    MeasurableSet.univ (fun x _ ↦ (hTinv' x).hasFDerivWithinAt) T.symm.injective.injOn pZ
  rw [Set.image_univ_of_surjective T.symm.surjective, setIntegral_univ, setIntegral_univ] at hcov
  simp_rw [smul_eq_mul] at hcov
  calc
    ∫ x, flowPushforwardDensity pZ T.symm Tinv' x ∂μ
        = ∫ x, |(Tinv' x).det| * pZ (T.symm x) ∂μ := by
          congr 1 with x
          rw [flowPushforwardDensity_apply, mul_comm]
    _ = ∫ z, pZ z ∂μ := hcov.symm

/-- **Jacobian density theorem for Normalizing Flows** (`sec:turbo` §4.2.5): the Dirac pushforward
measure $T_*(p_Z\,\mu)$ coincides with the weighted Haar measure having change-of-variables
density $\tilde{p}_\theta(\mathbf{x}) = p_Z(T^{-1}(\mathbf{x}))\,
\lvert \det J_{T^{-1}}(\mathbf{x})\rvert$. -/
theorem flowPushforwardMeasure_eq_withDensity_jacobian [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃ᵐ E) {Tinv' : E → E →L[ℝ] E} {pZ : E → ℝ}
    (hpZ₀ : ∀ z, 0 ≤ pZ z) (hpZ_int : Integrable pZ μ)
    (hTinv' : ∀ x, HasFDerivAt T.symm (Tinv' x) x) :
    flowPushforwardMeasure μ pZ T =
      μ.withDensity (fun x ↦ ENNReal.ofReal (flowPushforwardDensity pZ T.symm Tinv' x)) := by
  have hint_pf := integrable_flowPushforwardDensity μ T hpZ_int hTinv'
  ext s hs
  rw [flowPushforwardMeasure_def]
  have hmap := MeasurableEquiv.withDensity_ofReal_map_symm_apply_eq_integral_abs_det_fderiv_mul
    (μ := μ) hs T.symm (ae_of_all _ fun x _ ↦ hpZ₀ x) hpZ_int.integrableOn
    (fun x _ ↦ (hTinv' x).hasFDerivWithinAt)
  simp only [MeasurableEquiv.symm_symm] at hmap
  rw [hmap, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint_pf.integrableOn
      (ae_of_all _ fun x ↦ mul_nonneg (hpZ₀ (T.symm x)) (abs_nonneg _))]
  congr 1
  refine setIntegral_congr_fun hs fun x _ ↦ ?_
  rw [flowPushforwardDensity_apply, mul_comm]

/-- **Measure-theoretic vs change-of-variables Normalizing Flow loss equivalence** (`eq:loss_flow`):
under the regularity conditions of `flowPushforwardMeasure_eq_withDensity_jacobian` and support
inclusion $\mathrm{supp}(p_X) \subseteq \mathrm{supp}(\tilde{p}_\theta)$, `flowMeasLoss` equals
`flowLoss`. -/
theorem flowMeasLoss_eq_flowLoss [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃ᵐ E) {Tinv' : E → E →L[ℝ] E} {pX pZ : E → ℝ}
    (hpX_meas : Measurable pX) (hpZ_meas : Measurable pZ)
    (hpX₀ : ∀ x, 0 ≤ pX x) (hpZ₀ : ∀ z, 0 ≤ pZ z)
    (hpX_int : Integrable pX μ) (hpZ_int : Integrable pZ μ)
    (hpX₁ : ∫ x, pX x ∂μ = 1) (hpZ₁ : ∫ z, pZ z ∂μ = 1)
    (hTinv' : ∀ x, HasFDerivAt T.symm (Tinv' x) x)
    (hsupp : ∀ x, pX x ≠ 0 → flowPushforwardDensity pZ T.symm Tinv' x ≠ 0)
    (hlog_int : Integrable
      (fun x ↦ pX x * Real.log (pX x / flowPushforwardDensity pZ T.symm Tinv' x)) μ) :
    flowMeasLoss μ μ pX pZ T = flowLoss μ pX pZ T.symm Tinv' := by
  have hTinv'_eq : Tinv' = fderiv ℝ T.symm := funext fun x ↦ (hTinv' x).fderiv.symm
  have hpf_meas : Measurable (flowPushforwardDensity pZ T.symm Tinv') := by
    rw [hTinv'_eq]
    exact (hpZ_meas.comp T.symm.measurable).mul
      (continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ T.symm)))
  have hpf₀ : ∀ x, 0 ≤ flowPushforwardDensity pZ T.symm Tinv' x :=
    fun x ↦ mul_nonneg (hpZ₀ (T.symm x)) (abs_nonneg _)
  have hpf_int := integrable_flowPushforwardDensity μ T hpZ_int hTinv'
  have hpf₁ : ∫ x, flowPushforwardDensity pZ T.symm Tinv' x ∂μ = 1 :=
    (integral_flowPushforwardDensity μ T hTinv').trans hpZ₁
  rw [flowMeasLoss_def, flowPushforwardMeasure_eq_withDensity_jacobian μ T hpZ₀ hpZ_int hTinv',
    flowLoss_def]
  exact (densityKLDiv_eq_toReal_klDiv hpX_meas hpf_meas hpX₀ hpf₀ hpX_int hpf_int
    hpX₁ hpf₁ hsupp hlog_int).symm

/-- **Flow KLD and log-likelihood identity** (`sec:turbo` §4.2.5, line 276):
$$\mathcal{L}^{\mathrm{Flow}}(\theta) = -H(p(\mathbf{x})) - \mathbb{E}_{p(\mathbf{x})}\!\left[
\log p_Z(T^{-1}(\mathbf{x})) + \log\lvert\det J_{T^{-1}}(\mathbf{x})\rvert\right].$$ -/
theorem flowLoss_eq_neg_entropy_sub_expected_log [MeasurableSpace E] (μ : Measure E)
    {pX pZ : E → ℝ} {Tinv : E → E} {Tinv' : E → E →L[ℝ] E}
    (hsupp : ∀ x, pX x ≠ 0 → flowPushforwardDensity pZ Tinv Tinv' x ≠ 0)
    (hp_logp : Integrable (fun x ↦ pX x * Real.log (pX x)) μ)
    (hp_logpZ : Integrable (fun x ↦ pX x * Real.log (pZ (Tinv x))) μ)
    (hp_logdet : Integrable (fun x ↦ pX x * Real.log |(Tinv' x).det|) μ) :
    flowLoss μ pX pZ Tinv Tinv' =
      -densityDiffEntropy μ pX -
        ∫ x, pX x * (Real.log (pZ (Tinv x)) + Real.log |(Tinv' x).det|) ∂μ := by
  have hp_log_pf : Integrable (fun x ↦ pX x * Real.log (flowPushforwardDensity pZ Tinv Tinv' x))
      μ := by
    have hpt : (fun x ↦ pX x * Real.log (flowPushforwardDensity pZ Tinv Tinv' x)) =
        fun x ↦ pX x * Real.log (pZ (Tinv x)) + pX x * Real.log |(Tinv' x).det| := by
      ext x
      by_cases hx : pX x = 0
      · simp [hx]
      · obtain ⟨hpZ, hdet⟩ := mul_ne_zero_iff.mp (hsupp x hx)
        rw [flowPushforwardDensity_apply, Real.log_mul hpZ hdet, mul_add]
    exact hpt ▸ hp_logpZ.add hp_logdet
  have hint_eq : (∫ x, pX x * Real.log (flowPushforwardDensity pZ Tinv Tinv' x) ∂μ) =
      ∫ x, pX x * (Real.log (pZ (Tinv x)) + Real.log |(Tinv' x).det|) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : pX x = 0
    · simp [hx]
    · obtain ⟨hpZ, hdet⟩ := mul_ne_zero_iff.mp (hsupp x hx)
      rw [flowPushforwardDensity_apply, Real.log_mul hpZ hdet]
  have hce := densityCrossEntropy_eq_densityDiffEntropy_add_densityKLDiv hsupp hp_logp hp_log_pf
  rw [flowLoss_def]
  rw [densityCrossEntropy_def, hint_eq] at hce
  linarith

/-- **Equivalence of KLD minimization and maximum-likelihood estimation for Normalizing Flows**
(`sec:turbo` §4.2.5, line 276): for fixed data distribution $p(\mathbf{x})$,
$\mathcal{L}^{\mathrm{Flow}}(\theta_1) \le \mathcal{L}^{\mathrm{Flow}}(\theta_2)$ if and only if
$\mathbb{E}_{p(\mathbf{x})}[\log p_{Z,2}(T_2^{-1}(\mathbf{x})) +
\log\lvert\det J_{T_2^{-1}}(\mathbf{x})\rvert] \le
\mathbb{E}_{p(\mathbf{x})}[\log p_{Z,1}(T_1^{-1}(\mathbf{x})) +
\log\lvert\det J_{T_1^{-1}}(\mathbf{x})\rvert]$. -/
theorem flowLoss_le_iff_expected_log_ge [MeasurableSpace E] (μ : Measure E)
    {pX pZ₁ pZ₂ : E → ℝ} {Tinv₁ Tinv₂ : E → E} {Tinv₁' Tinv₂' : E → E →L[ℝ] E}
    (hsupp₁ : ∀ x, pX x ≠ 0 → flowPushforwardDensity pZ₁ Tinv₁ Tinv₁' x ≠ 0)
    (hsupp₂ : ∀ x, pX x ≠ 0 → flowPushforwardDensity pZ₂ Tinv₂ Tinv₂' x ≠ 0)
    (hp_logp : Integrable (fun x ↦ pX x * Real.log (pX x)) μ)
    (hp_logpZ₁ : Integrable (fun x ↦ pX x * Real.log (pZ₁ (Tinv₁ x))) μ)
    (hp_logdet₁ : Integrable (fun x ↦ pX x * Real.log |(Tinv₁' x).det|) μ)
    (hp_logpZ₂ : Integrable (fun x ↦ pX x * Real.log (pZ₂ (Tinv₂ x))) μ)
    (hp_logdet₂ : Integrable (fun x ↦ pX x * Real.log |(Tinv₂' x).det|) μ) :
    flowLoss μ pX pZ₁ Tinv₁ Tinv₁' ≤ flowLoss μ pX pZ₂ Tinv₂ Tinv₂' ↔
      (∫ x, pX x * (Real.log (pZ₂ (Tinv₂ x)) + Real.log |(Tinv₂' x).det|) ∂μ) ≤
        ∫ x, pX x * (Real.log (pZ₁ (Tinv₁ x)) + Real.log |(Tinv₁' x).det|) ∂μ := by
  rw [flowLoss_eq_neg_entropy_sub_expected_log μ hsupp₁ hp_logp hp_logpZ₁ hp_logdet₁,
    flowLoss_eq_neg_entropy_sub_expected_log μ hsupp₂ hp_logp hp_logpZ₂ hp_logdet₂]
  constructor <;> intro h <;> linarith

/-- When a stochastic decoder marginal matches the Normalizing Flow pushforward density
(`eq:loss_flow`, line 285), `flowLoss` agrees with `ganLoss`. -/
theorem flowLoss_eq_ganLoss_of_marginal [MeasurableSpace E] (μ : Measure E) (pX pZ : E → ℝ)
    (Tinv : E → E) (Tinv' : E → E →L[ℝ] E) (p : E → E → ℝ)
    (hmarg : decoderDataMarginal μ pZ p = flowPushforwardDensity pZ Tinv Tinv') :
    flowLoss μ pX pZ Tinv Tinv' = ganLoss μ μ pX pZ p := by
  rw [flowLoss_def, ganLoss_def, divXtilde_def, hmarg]

end FlowJacobian

/-- **Adversarial Latent Auto-Encoder (ALAE) loss** (`eq:loss_alae`):
$\mathcal{L}^{\mathrm{ALAE}}(\phi,\theta) = \mathcal{L}_{\hat{\mathrm{z}}} +
\bar{\mathcal{D}}_{\hat{\mathrm{z}}}$. -/
@[expose] noncomputable def alaeLoss (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ) : ℝ :=
  lossZhat μX μZ pZ p q + alaeDivZhat μX μZ pX pZ q p

/-- Definitional unfolding of `alaeLoss`. -/
theorem alaeLoss_def (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ) :
    alaeLoss μX μZ pX pZ q p = lossZhat μX μZ pZ p q + alaeDivZhat μX μZ pX pZ q p :=
  rfl

/-- **ALAE reduction under exact latent marginal matching** (`sec:turbo` §4.3.1, `eq:loss_alae`):
when $\tilde{q}_\phi(\mathbf{z}) = p(\mathbf{z})$, $\bar{\mathcal{D}}_{\hat{\mathrm{z}}} =
\mathcal{D}_{\hat{\mathrm{z}}}$ and $\mathcal{L}^{\mathrm{ALAE}}$ agrees with the reverse-encoder
terms $\mathcal{L}_{\hat{\mathrm{z}}} + \mathcal{D}_{\hat{\mathrm{z}}}$. -/
theorem alaeLoss_eq_reverse_encoder_of_exact_marginal (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (q : X → Z → ℝ) (p : Z → X → ℝ)
    (hqT : encoderLatentMarginal μX pX q = pZ) :
    alaeLoss μX μZ pX pZ q p = lossZhat μX μZ pZ p q + divZhat μX μZ pZ p q := by
  rw [alaeLoss_def, alaeDivZhat_def, divZhat_def, hqT]

end ModelSpecializations

section ExponentialAndGaussian

/-- **Exponential-deviation log-likelihood expectation** (`sec:background` line 75,
`sec:turbo` line 46): when $p_\theta(\mathbf{x}\mid\mathbf{z}) > 0$ satisfies
$\log p_\theta(\mathbf{x}\mid\mathbf{z}) = -\alpha\,d(\mathbf{x},\mathbf{z}) + C$ on a
normalized joint density $\iint q_\phi(\mathbf{x},\mathbf{z})\,d\mu_Z\,d\mu_X = 1$,
the negative expected log-likelihood reduces to the weighted distortion plus $-C$. -/
theorem neg_expected_log_of_exponential_density {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] (μX : Measure X) (μZ : Measure Z)
    {pX : X → ℝ} {q : X → Z → ℝ} {p : Z → X → ℝ} {d : X → Z → ℝ} {α C : ℝ}
    (hp_pos : ∀ x z, 0 < p z x) (hlog : ∀ x z, Real.log (p z x) = -α * d x z + C)
    (hq_int : Integrable (fun xz : X × Z ↦ encoderJoint pX q xz) (μX.prod μZ))
    (hd_int : Integrable (fun xz : X × Z ↦ encoderJoint pX q xz * d xz.1 xz.2) (μX.prod μZ))
    (hq_one : ∫ xz, encoderJoint pX q xz ∂(μX.prod μZ) = 1) :
    -(∫ xz, encoderJoint pX q xz * Real.log (p xz.2 xz.1) ∂(μX.prod μZ)) =
      α * (∫ xz, encoderJoint pX q xz * d xz.1 xz.2 ∂(μX.prod μZ)) - C := by
  have hexp : ∀ x z, p z x = Real.exp (-α * d x z + C) := fun x z ↦ by
    rw [← hlog x z, Real.exp_log (hp_pos x z)]
  have hpt : (fun xz : X × Z ↦ encoderJoint pX q xz * Real.log (p xz.2 xz.1)) =
      fun xz ↦ (-α) * (encoderJoint pX q xz * d xz.1 xz.2) + C * encoderJoint pX q xz := by
    ext ⟨x, z⟩
    rw [hexp x z, Real.log_exp]
    ring
  rw [hpt, integral_add (hd_int.const_mul (-α)) (hq_int.const_mul C),
    integral_const_mul, integral_const_mul, hq_one]
  ring

private lemma integrable_gaussianPDFReal_mul_id (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ v x * x) := by
  have hm := (ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable le_rfl
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv,
    integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF μ v)
      (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hm
  refine hm.congr (ae_of_all _ fun x ↦ ?_)
  simp [ProbabilityTheory.toReal_gaussianPDF, mul_comm]

private lemma integrable_gaussianPDFReal_mul_sq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ v x * x ^ 2) := by
  have hm := (ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 2).integrable_norm_rpow
    two_ne_zero ENNReal.ofNat_ne_top
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv,
    integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF μ v)
      (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hm
  refine hm.congr (ae_of_all _ fun x ↦ ?_)
  simp [ProbabilityTheory.toReal_gaussianPDF, Real.norm_eq_abs, sq_abs, mul_comm]

/-- Integrability of $p(x)\log p(x)$ for a non-degenerate Gaussian density. -/
theorem gaussianPDFReal_integrable_mul_log (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦
      ProbabilityTheory.gaussianPDFReal μ v x *
        Real.log (ProbabilityTheory.gaussianPDFReal μ v x)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi * v := by positivity
  have hi1 := integrable_gaussianPDFReal_mul_sq μ hv
  have hi2 := integrable_gaussianPDFReal_mul_id μ hv
  have hi3 := ProbabilityTheory.integrable_gaussianPDFReal μ v
  have hpt : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ v x *
      Real.log (ProbabilityTheory.gaussianPDFReal μ v x)) =
      fun x ↦ -(2 * (v : ℝ))⁻¹ * (ProbabilityTheory.gaussianPDFReal μ v x * x ^ 2) +
        (μ / v) * (ProbabilityTheory.gaussianPDFReal μ v x * x) -
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi * v) + μ ^ 2 / (2 * v)) *
          ProbabilityTheory.gaussianPDFReal μ v x := by
    ext x
    rw [ProbabilityTheory.gaussianPDFReal_def,
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr h2pi_pos).ne') (Real.exp_ne_zero _),
      Real.log_inv, Real.log_sqrt h2pi_pos.le, Real.log_exp]
    field_simp [hv_pos.ne']
    ring
  rw [hpt]
  exact ((hi1.const_mul _).add (hi2.const_mul _)).sub (hi3.const_mul _)

/-- **Differential entropy of a univariate Gaussian density** (`app:turbo_direct_encoder`,
lines 58--59): for $\sigma^2 = v > 0$,
$h(\mathcal{N}(\mu, v)) = \frac{1}{2}\log(2\pi e v)$. Derived via
`InformationTheory.diffEntropy_gaussianReal` and
`InformationTheory.relDiffEntropy_withDensity_eq_densityDiffEntropy`. -/
theorem gaussianPDFReal_densityDiffEntropy (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    densityDiffEntropy volume (ProbabilityTheory.gaussianPDFReal μ v) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  have hbridge := PaperLib.InformationTheory.relDiffEntropy_withDensity_eq_densityDiffEntropy
    (μ := (volume : Measure ℝ))
    (ProbabilityTheory.measurable_gaussianPDFReal μ v).aemeasurable
    (ae_of_all _ fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg μ v x)
    (gaussianPDFReal_integrable_mul_log μ hv)
  have hwm : PaperLib.InformationTheory.weightedMeasure (volume : Measure ℝ)
      (ProbabilityTheory.gaussianPDFReal μ v) = ProbabilityTheory.gaussianReal μ v := by
    rw [PaperLib.InformationTheory.weightedMeasure_def,
      ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv]
    congr 1 with x
  have hde := InformationTheory.diffEntropy_gaussianReal μ hv
  rw [InformationTheory.diffEntropy_def, ← hwm, hbridge] at hde
  simpa [one_div] using EReal.coe_injective hde

/-- **Gaussian differential entropy non-negativity threshold** (`app:turbo_direct_encoder`,
lines 59--60): $h(\mathcal{N}(\mu, \sigma^2)) \ge 0$ if and only if
$\sigma^2 \ge \frac{1}{2\pi e}$. -/
theorem gaussianPDFReal_densityDiffEntropy_nonneg_iff (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 ≤ densityDiffEntropy volume (ProbabilityTheory.gaussianPDFReal μ v) ↔
      (2 * Real.pi * Real.exp 1)⁻¹ ≤ (v : ℝ) := by
  have hc_pos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  rw [gaussianPDFReal_densityDiffEntropy μ hv]
  constructor
  · intro h
    have hlog_nonneg : 0 ≤ Real.log (2 * Real.pi * Real.exp 1 * v) := by linarith
    have hge1 : 1 ≤ 2 * Real.pi * Real.exp 1 * v :=
      (Real.log_nonneg_iff (by positivity)).mp hlog_nonneg
    rw [inv_le_iff_one_le_mul₀' hc_pos]
    linarith
  · intro hv_ge
    have hge1 : 1 ≤ 2 * Real.pi * Real.exp 1 * v := by
      have := (inv_le_iff_one_le_mul₀' hc_pos).mp hv_ge
      linarith
    have hlog_nonneg : 0 ≤ Real.log (2 * Real.pi * Real.exp 1 * v) :=
      (Real.log_nonneg_iff (by positivity)).mpr hge1
    linarith

end ExponentialAndGaussian

end Papers.arxiv_2311_06527
