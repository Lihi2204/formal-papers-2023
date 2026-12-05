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

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.NoncentralChi.PDF

import PaperLib.Analysis.SpecialFunctions.MarcumQBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.NoncentralChi.Gaussian

/-!
# System Model for Passive Retro-Reflector Based Fine Tracking in FSO Communications

This module formalizes Section II of `arXiv:2303.09151v1` under standard Lean axioms, including:
* Section II-A (`\label{powmod}`, Eqs. (1)–(12)): the conventional FSO received-power model
  (Eq. (1)), the multi-CCR reflected beacon power model (Eqs. (2)–(3)), the deterministic
  channel constant and random-variable
  substitutions (Eqs. (4)–(5)), the Beer–Lambert atmospheric
  attenuation (Eq. (6)), the downlink pointing loss and beam divergence
  (Eqs. (7)–(8)), the four-factor Gamma-Gamma fading
  decomposition (Eq. (9)), the canonical unit-mean Gamma probability
  measure and density (Eqs. (10)–(11)) bridged to
  `ProbabilityTheory.gammaMeasure` / `gammaPDFReal`, and the normalized received-power random
  variable $S = P_{\mathrm{CCR}} / c$ (Eq. (12)).
* Section II-B (`PDF of $Z_i$`, Eqs. (13)–(16)): the two-dimensional Euclidean beam-footprint
  coordinate geometry and polar bridge (Eq. (13)), the far-field Gaussian beam
  pointing-loss profile (Eq. (14)), the canonical bivariate Gaussian
  beam-displacement measure and density bridged to `ProbabilityTheory.multivariateGaussian` /
  `TauCeti.Probability.multivariateGaussianPDFReal` (Eq. (15)), the radial
  Rician law bridged to `TauCeti.Probability.noncentralChiMeasure` / `noncentralChiPDFReal`, and
  the pointing-loss probability density function $f_{Z_i}(Z)$ on $(0, A_0]$ (Eq. (16)) together
  with its general normalization and exact pushforward law theorem.

## Main declarations

* `Papers.arxiv_2303_09151.conventionalReceivedPower`, `ccrReflectedPower`,
  `totalCcrReceivedPower`, `channelConstant`, `beerLambertLoss`, `downlinkDivergenceAngle`,
  `downlinkPointingLoss`, `paperChannelConstantApprox`, `channelConstant_expanded`: power model
  and deterministic link constant (Eqs. (1)–(8)).
* `Papers.arxiv_2303_09151.fadingProduct`, `normalizedGammaMeasure`, `normalizedGammaPdf`,
  `normalizedGammaPdf_eq_gammaPDFReal`, `integral_normalizedGammaPdf`,
  `integral_rpow_normalizedGammaPdf`, `integral_pow_normalizedGammaPdf`,
  `integral_pow_normalizedGammaMeasure`, `normalizedReceivedPower`: Gamma-Gamma fading marginals
  and normalized received power $S$ (Eqs. (9)–(12)).
* `Papers.arxiv_2303_09151.polarVec`, `vecArg`, `polarVec_norm_vecArg`, `superpositionVec`,
  `norm_superpositionVec_sq_polar`, `uplinkBeamwidth`, `maxPointingLoss`,
  `gaussianBeamPointingLoss`: beam-footprint polar geometry and Gaussian pointing loss
  (Eqs. (13)–(14)).
* `Papers.arxiv_2303_09151.isotropicCovMatrix`, `beamDisplacementMeasure`,
  `beamDisplacementPdf`, `beamDisplacementPdf_eq_multivariateGaussianPDFReal`, `ricianRadialPdf`,
  `ricianRadialPdf_eq_noncentralChiPDFReal`, `map_norm_beamDisplacementMeasure`,
  `integral_ricianRadialPdf_eq_one`, `pointingLossPdf`, `integral_pointingLossPdf_mul`,
  `integral_pointingLossPdf_eq_one`, `map_gaussianBeamPointingLoss_beamDisplacementMeasure`:
  bivariate Gaussian displacement, Rician radial norm law, and pointing-loss pushforward law
  (Eqs. (15)–(16)).

## Source correspondence

* `VT-2022-01863.tex` (`arXiv:2303.09151v1`, Section II):
  - Eq. (1): `conventionalReceivedPower`.
  - Eqs. (2)–(3): `totalCcrReceivedPower`, `ccrReflectedPower`.
  - Eqs. (4)–(5): `channelConstant`,
    `ccrReflectedPower_eq_channelConstant_mul`.
  - Eqs. (6)–(8):
    `beerLambertLoss`, `downlinkDivergenceAngle`, `downlinkPointingLoss`,
    `paperChannelConstantApprox`, `channelConstant_expanded`.
  - Eqs. (9)–(11):
    `fadingProduct`, `normalizedGammaMeasure`, `normalizedGammaPdf`,
    `normalizedGammaPdf_eq_gammaPDFReal`, `integral_normalizedGammaPdf`,
    `integral_pow_normalizedGammaPdf`, `integral_pow_normalizedGammaMeasure`.
  - Eq. (12): `normalizedReceivedPower`, `normalizedReceivedPower_eq_div`.
  - Eq. (13): `polarVec`, `vecArg`, `polarVec_norm_vecArg`, `superpositionVec`,
    `norm_superpositionVec_sq_polar`.
  - Eq. (14): `uplinkBeamwidth`, `maxPointingLoss`,
    `gaussianBeamPointingLoss`.
  - Eqs. (15)–(16): `isotropicCovMatrix`,
    `beamDisplacementMeasure`, `beamDisplacementPdf`,
    `beamDisplacementPdf_eq_multivariateGaussianPDFReal`, `ricianRadialPdf`,
    `ricianRadialPdf_eq_noncentralChiPDFReal`, `map_norm_beamDisplacementMeasure`,
    `integral_ricianRadialPdf_eq_one`, `pointingLossPdf`, `integral_pointingLossPdf_mul`,
    `integral_pointingLossPdf_eq_one`, `map_gaussianBeamPointingLoss_beamDisplacementMeasure`.

## Formalization Notes

* Eq. (8) omits the factor $\rho P_{\mathrm{GS}}$ present in Eq. (4) and rounds $2 / 1.22^2$ to
  $1.34$; `channelConstant_expanded` proves the exact
  algebraic expansion retaining $\rho P_{\mathrm{GS}}$ and $2 / 1.22^2$ (see also
  `Papers/arxiv_2303_09151/README.md` and `NumericalAnalysis.lean`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real NNReal ENNReal

namespace Papers.arxiv_2303_09151

/-! ### Section II-A: Signal Power Model (`\label{powmod}`, Eqs. (1)–(12)) -/

/-- Conventional FSO received signal power $P_R = h_a h_\ell h_p P_{\mathrm{T}}$ at the receiver,
where $h_a$ is channel fading, $h_\ell$ is atmospheric loss, $h_p$ is pointing loss, and
$P_{\mathrm{T}}$ is the transmit power. -/
def conventionalReceivedPower (h_a h_l h_p P_T : ℝ) : ℝ :=
  h_a * h_l * h_p * P_T

theorem conventionalReceivedPower_def (h_a h_l h_p P_T : ℝ) :
    conventionalReceivedPower h_a h_l h_p P_T = h_a * h_l * h_p * P_T := by rfl

/-- Incoming signal power $P_i = g_{a,i} g_\ell g_p \rho f_{a,i} f_\ell f_{p,i} P_{\mathrm{GS}}$
reflected from the $i$-th corner-cube reflector (CCR) and received at the optical ground station,
where $g_{a,i}, g_\ell, g_p$ denote downlink fading, atmospheric loss, and pointing loss,
$\rho$ denotes the CCR reflection factor, $f_{a,i}, f_\ell, f_{p,i}$ denote uplink fading,
atmospheric loss, and pointing loss, and $P_{\mathrm{GS}}$ denotes the ground-station transmit
power. -/
def ccrReflectedPower (g_a g_l g_p ρ f_a f_l f_p P_GS : ℝ) : ℝ :=
  g_a * g_l * g_p * ρ * f_a * f_l * f_p * P_GS

theorem ccrReflectedPower_def (g_a g_l g_p ρ f_a f_l f_p P_GS : ℝ) :
    ccrReflectedPower g_a g_l g_p ρ f_a f_l f_p P_GS =
      g_a * g_l * g_p * ρ * f_a * f_l * f_p * P_GS := by rfl

/-- Total reflected beacon signal power $P_{\mathrm{CCR}} = \sum_{i=1}^M P_i$ received at the
ground station from $M$ deployed passive corner-cube reflectors. -/
def totalCcrReceivedPower {M : ℕ} (P : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, P i

theorem totalCcrReceivedPower_def {M : ℕ} (P : Fin M → ℝ) :
    totalCcrReceivedPower P = ∑ i : Fin M, P i := by rfl

/-- Deterministic link constant $c = g_\ell g_p \rho f_\ell P_{\mathrm{GS}}$ collecting the
path-invariant downlink/uplink atmospheric losses, downlink pointing loss, CCR reflection factor,
and ground-station transmit power. -/
def channelConstant (g_l g_p ρ f_l P_GS : ℝ) : ℝ :=
  g_l * g_p * ρ * f_l * P_GS

theorem channelConstant_def (g_l g_p ρ f_l P_GS : ℝ) :
    channelConstant g_l g_p ρ f_l P_GS = g_l * g_p * ρ * f_l * P_GS := by rfl

/-- Factorization of the $i$-th CCR reflected power $P_i = c X_i Y_i Z_i$ into the deterministic
channel constant $c = g_\ell g_p \rho f_\ell P_{\mathrm{GS}}$ and the random variables
$X_i = f_{a,i}$, $Y_i = g_{a,i}$, and $Z_i = f_{p,i}$. -/
theorem ccrReflectedPower_eq_channelConstant_mul (g_a g_l g_p ρ f_a f_l f_p P_GS : ℝ) :
    ccrReflectedPower g_a g_l g_p ρ f_a f_l f_p P_GS =
      channelConstant g_l g_p ρ f_l P_GS * (f_a * g_a * f_p) := by
  rw [ccrReflectedPower_def, channelConstant_def]
  ring

/-- Beer–Lambert atmospheric propagation loss $f_\ell = g_\ell = \exp(-\sigma z)$ for attenuation
coefficient $\sigma$ and propagation distance $z$. -/
def beerLambertLoss (σ z : ℝ) : ℝ :=
  Real.exp (-σ * z)

theorem beerLambertLoss_def (σ z : ℝ) :
    beerLambertLoss σ z = Real.exp (-σ * z) := by rfl

@[simp]
theorem beerLambertLoss_pos (σ z : ℝ) : 0 < beerLambertLoss σ z :=
  Real.exp_pos _

/-- Downlink diffraction beam divergence angle
$\theta_{\mathrm{Re}} = 1.22 \lambda / a_{\mathrm{Re}}$ determined by the optical wavelength
$\lambda$ and the effective circular CCR radius $a_{\mathrm{Re}}$. -/
def downlinkDivergenceAngle (wavelength a_Re : ℝ) : ℝ :=
  (122 / 100 : ℝ) * wavelength / a_Re

theorem downlinkDivergenceAngle_def (wavelength a_Re : ℝ) :
    downlinkDivergenceAngle wavelength a_Re = (122 / 100 : ℝ) * wavelength / a_Re := by rfl

/-- Downlink geometric pointing-loss factor $g_p = 2 a_{\mathrm{GS}}^2 / (z \theta_{\mathrm{Re}})^2$
for ground-station telescope radius $a_{\mathrm{GS}}$, propagation distance $z$, and downlink beam
divergence angle $\theta_{\mathrm{Re}}$. -/
def downlinkPointingLoss (a_GS z θ_Re : ℝ) : ℝ :=
  2 * a_GS ^ 2 / (z * θ_Re) ^ 2

theorem downlinkPointingLoss_def (a_GS z θ_Re : ℝ) :
    downlinkPointingLoss a_GS z θ_Re = 2 * a_GS ^ 2 / (z * θ_Re) ^ 2 := by rfl

/-- Normalized channel constant expression
$c_{\mathrm{approx}} = \frac{1.34\, a_{\mathrm{GS}}^2 a_{\mathrm{Re}}^2}{z^2 \lambda^2}
  \exp(-2\sigma z)$
with the rounded numerical prefactor $2 / 1.22^2 \approx 1.34$ and unit $\rho P_{\mathrm{GS}}$. -/
def paperChannelConstantApprox (a_GS a_Re z wavelength σ : ℝ) : ℝ :=
  ((134 / 100 : ℝ) * a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2)) * Real.exp (-2 * σ * z)

theorem paperChannelConstantApprox_def (a_GS a_Re z wavelength σ : ℝ) :
    paperChannelConstantApprox a_GS a_Re z wavelength σ =
      ((134 / 100 : ℝ) * a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2)) *
        Real.exp (-2 * σ * z) := by rfl

/-- Exact expansion of the channel constant $c = g_\ell g_p \rho f_\ell P_{\mathrm{GS}}$ upon
substituting $f_\ell = g_\ell = \exp(-\sigma z)$,
$g_p = 2 a_{\mathrm{GS}}^2 / (z \theta_{\mathrm{Re}})^2$,
and $\theta_{\mathrm{Re}} = 1.22 \lambda / a_{\mathrm{Re}}$ for $a_{\mathrm{Re}} \neq 0$. -/
theorem channelConstant_expanded (a_GS a_Re z wavelength σ ρ P_GS : ℝ) (ha : a_Re ≠ 0) :
    channelConstant (beerLambertLoss σ z)
        (downlinkPointingLoss a_GS z (downlinkDivergenceAngle wavelength a_Re))
        ρ (beerLambertLoss σ z) P_GS =
      (2 / (122 / 100 : ℝ) ^ 2) * ρ * P_GS *
        (a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2)) * Real.exp (-2 * σ * z) := by
  rw [channelConstant_def, beerLambertLoss_def, downlinkPointingLoss_def,
    downlinkDivergenceAngle_def]
  have hexp : Real.exp (-σ * z) * Real.exp (-σ * z) = Real.exp (-2 * σ * z) := by
    rw [← Real.exp_add]; congr 1; ring
  have ha2 : a_Re ^ 2 ≠ 0 := pow_ne_zero 2 ha
  calc
    Real.exp (-σ * z) *
        (2 * a_GS ^ 2 / (z * ((122 / 100 : ℝ) * wavelength / a_Re)) ^ 2) *
        ρ * Real.exp (-σ * z) * P_GS
      = (2 * a_GS ^ 2 / ((122 / 100 : ℝ) ^ 2 * (z ^ 2 * wavelength ^ 2) / a_Re ^ 2)) *
          ρ * P_GS * (Real.exp (-σ * z) * Real.exp (-σ * z)) := by ring
    _ = (2 / (122 / 100 : ℝ) ^ 2) * ρ * P_GS *
          (a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2)) * Real.exp (-2 * σ * z) := by
        rw [hexp, div_div_eq_mul_div]; field_simp [ha2]

/-- Four-factor Gamma-Gamma round-trip fading decomposition
$U = X Y = (X^{(\alpha_1)} X^{(\beta_1)}) \cdot (Y^{(\alpha_2)} Y^{(\beta_2)})$. -/
def fadingProduct (X_α1 X_β1 Y_α2 Y_β2 : ℝ) : ℝ :=
  (X_α1 * X_β1) * (Y_α2 * Y_β2)

theorem fadingProduct_def (X_α1 X_β1 Y_α2 Y_β2 : ℝ) :
    fadingProduct X_α1 X_β1 Y_α2 Y_β2 = (X_α1 * X_β1) * (Y_α2 * Y_β2) := by rfl

/-- Canonical unit-mean Gamma probability measure `ProbabilityTheory.gammaMeasure α α` with shape
parameter $\alpha$ and rate parameter $\alpha$ (scale $1 / \alpha$). -/
def normalizedGammaMeasure (α : ℝ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure α α

theorem normalizedGammaMeasure_def (α : ℝ) :
    normalizedGammaMeasure α = ProbabilityTheory.gammaMeasure α α := by rfl

/-- For $\alpha > 0$, `normalizedGammaMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_normalizedGammaMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (normalizedGammaMeasure α) := by
  rw [normalizedGammaMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hα

/-- Marginal probability density function
$f_\alpha(x) = \frac{\alpha (\alpha x)^{\alpha - 1}}{\Gamma(\alpha)} e^{-\alpha x}$ for $x > 0$
(and $0$ for $x \le 0$) of a unit-mean Gamma random variable with shape parameter $\alpha$ and
scale parameter $1/\alpha$. -/
def normalizedGammaPdf (α x : ℝ) : ℝ :=
  if 0 < x then α * (α * x) ^ (α - 1) / Real.Gamma α * Real.exp (-α * x) else 0

theorem normalizedGammaPdf_def (α x : ℝ) :
    normalizedGammaPdf α x =
      if 0 < x then α * (α * x) ^ (α - 1) / Real.Gamma α * Real.exp (-α * x) else 0 := by rfl

@[simp]
theorem normalizedGammaPdf_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    normalizedGammaPdf α x =
      α * (α * x) ^ (α - 1) / Real.Gamma α * Real.exp (-α * x) := by
  rw [normalizedGammaPdf_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp]
theorem normalizedGammaPdf_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    normalizedGammaPdf α x = 0 := by
  rw [normalizedGammaPdf_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

theorem normalizedGammaPdf_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < normalizedGammaPdf α x := by
  rw [normalizedGammaPdf_of_pos α hx]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

theorem normalizedGammaPdf_nonneg {α : ℝ} (hα : 0 < α) (x : ℝ) :
    0 ≤ normalizedGammaPdf α x := by
  rcases lt_or_ge 0 x with hx | hx
  · exact (normalizedGammaPdf_pos hα hx).le
  · rw [normalizedGammaPdf_of_nonpos α hx]

/-- On $(0, \infty)$, `normalizedGammaPdf α` coincides with Mathlib's canonical Gamma density
`ProbabilityTheory.gammaPDFReal α α`. -/
theorem normalizedGammaPdf_eq_gammaPDFReal {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    normalizedGammaPdf α x = ProbabilityTheory.gammaPDFReal α α x := by
  rw [normalizedGammaPdf_of_pos α hx, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    Real.mul_rpow hα.le hx.le]
  have hpow : α * α ^ (α - 1) = α ^ α := by
    nth_rw 1 [← Real.rpow_one α]
    rw [← Real.rpow_add hα]
    congr 1; ring
  rw [neg_mul]
  calc
    α * (α ^ (α - 1) * x ^ (α - 1)) / Real.Gamma α * Real.exp (-(α * x))
      = (α * α ^ (α - 1)) / Real.Gamma α * x ^ (α - 1) * Real.exp (-(α * x)) := by ring
    _ = α ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(α * x)) := by rw [hpow]

/-- Almost everywhere with respect to Lebesgue measure, `normalizedGammaPdf α` equals
`ProbabilityTheory.gammaPDFReal α α`. -/
theorem normalizedGammaPdf_ae_eq_gammaPDFReal {α : ℝ} (hα : 0 < α) :
    normalizedGammaPdf α =ᵐ[volume] ProbabilityTheory.gammaPDFReal α α := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [normalizedGammaPdf_of_nonpos α hx_neg.le]
    symm
    have hpdf : ProbabilityTheory.gammaPDF α α x = 0 := ProbabilityTheory.gammaPDF_of_neg hx_neg
    have hnn : 0 ≤ ProbabilityTheory.gammaPDFReal α α x :=
      ProbabilityTheory.gammaPDFReal_nonneg hα hα x
    have hof : ENNReal.ofReal (ProbabilityTheory.gammaPDFReal α α x) = 0 := by
      simpa [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal] using hpdf
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hof) hnn
  · exact normalizedGammaPdf_eq_gammaPDFReal hα hx_pos

/-- For $\alpha > 0$ and any exponent $s > -\alpha$, the moment integral of `normalizedGammaPdf α`
over $(0, \infty)$ is
$\int_0^\infty x^s f_\alpha(x)\,dx = \frac{\Gamma(\alpha + s)}{\Gamma(\alpha)} \alpha^{-s}$. -/
theorem integral_rpow_normalizedGammaPdf {α s : ℝ} (hα : 0 < α) (hs : 0 < α + s) :
    ∫ x in Ioi (0 : ℝ), x ^ s * normalizedGammaPdf α x =
      Real.Gamma (α + s) / Real.Gamma α * α ^ (-s) := by
  have hcongr :
      ∫ x in Ioi (0 : ℝ), x ^ s * normalizedGammaPdf α x =
        ∫ x : ℝ, x ^ s ∂ProbabilityTheory.gammaMeasure α α := by
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα hα]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [normalizedGammaPdf_eq_gammaPDFReal hα hx, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
      smul_eq_mul, mul_comm]
  rw [hcongr, TauCeti.Probability.integral_rpow_gammaMeasure hα hα (by linarith)]
  ring

/-- The marginal Gamma density `normalizedGammaPdf α` integrates to $1$ on $(0, \infty)$ for
$\alpha > 0$. -/
theorem integral_normalizedGammaPdf {α : ℝ} (hα : 0 < α) :
    ∫ x in Ioi (0 : ℝ), normalizedGammaPdf α x = 1 := by
  have h := integral_rpow_normalizedGammaPdf hα (s := 0) (by linarith)
  simp only [Real.rpow_zero, one_mul, add_zero, neg_zero, mul_one] at h
  rw [h, div_self (Real.Gamma_pos_of_pos hα).ne']

/-- The $n$-th moment of the unit-mean Gamma density `normalizedGammaPdf α` is
$\int_0^\infty x^n f_\alpha(x)\,dx = \frac{\Gamma(\alpha + n)}{\Gamma(\alpha)} \alpha^{-n}$. -/
theorem integral_pow_normalizedGammaPdf {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ n * normalizedGammaPdf α x =
      Real.Gamma (α + n) / Real.Gamma α * α ^ (-(n : ℝ)) := by
  have hpos : 0 < α + (n : ℝ) := by positivity
  have hcongr :
      ∫ x in Ioi (0 : ℝ), x ^ n * normalizedGammaPdf α x =
        ∫ x in Ioi (0 : ℝ), x ^ (n : ℝ) * normalizedGammaPdf α x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.rpow_natCast]
  rw [hcongr, integral_rpow_normalizedGammaPdf hα hpos]

/-- The $n$-th moment under the canonical unit-mean Gamma measure `normalizedGammaMeasure α` is
$\int x^n\,d\mu_\alpha(x) = \frac{\Gamma(\alpha + n)}{\Gamma(\alpha)\,\alpha^n}$. -/
theorem integral_pow_normalizedGammaMeasure {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∫ x, x ^ n ∂normalizedGammaMeasure α = Real.Gamma (α + n) / (Real.Gamma α * α ^ n) := by
  rw [normalizedGammaMeasure_def]
  exact TauCeti.Probability.integral_pow_gammaMeasure hα hα n

/-- Normalized received power random variable $S = \sum_{i=1}^M U_i Z_i$. -/
def normalizedReceivedPower {M : ℕ} (U Z : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, U i * Z i

theorem normalizedReceivedPower_def {M : ℕ} (U Z : Fin M → ℝ) :
    normalizedReceivedPower U Z = ∑ i : Fin M, U i * Z i := by rfl

/-- Total CCR received power $P_{\mathrm{CCR}} = c S$ equals the deterministic channel constant $c$
times the normalized received power $S = \sum_{i=1}^M U_i Z_i$. -/
theorem totalCcrReceivedPower_eq_channelConstant_mul {M : ℕ}
    (g_a f_a f_p : Fin M → ℝ) (g_l g_p ρ f_l P_GS : ℝ) :
    totalCcrReceivedPower
        (fun i ↦ ccrReflectedPower (g_a i) g_l g_p ρ (f_a i) f_l (f_p i) P_GS) =
      channelConstant g_l g_p ρ f_l P_GS *
        normalizedReceivedPower (fun i ↦ f_a i * g_a i) f_p := by
  rw [totalCcrReceivedPower_def, normalizedReceivedPower_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    ccrReflectedPower_eq_channelConstant_mul (g_a i) g_l g_p ρ (f_a i) f_l (f_p i) P_GS

/-- For $c \neq 0$, $S = \sum_{i=1}^M U_i Z_i = P_{\mathrm{CCR}} / c$. -/
theorem normalizedReceivedPower_eq_div {M : ℕ}
    (g_a f_a f_p : Fin M → ℝ) (g_l g_p ρ f_l P_GS : ℝ)
    (hc : channelConstant g_l g_p ρ f_l P_GS ≠ 0) :
    normalizedReceivedPower (fun i ↦ f_a i * g_a i) f_p =
      totalCcrReceivedPower
          (fun i ↦ ccrReflectedPower (g_a i) g_l g_p ρ (f_a i) f_l (f_p i) P_GS) /
        channelConstant g_l g_p ρ f_l P_GS := by
  rw [totalCcrReceivedPower_eq_channelConstant_mul, mul_div_cancel_left₀ _ hc]

/-! ### Section II-B: Beam-Footprint Geometry and PDF of $Z_i$ (Eqs. (13)–(16)) -/

/-- Two-dimensional polar coordinate vector $(r \cos \varphi, r \sin \varphi)^T$ in the beam
footprint plane `EuclideanSpace ℝ (Fin 2)`. -/
def polarVec (r φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos φ, r * Real.sin φ]

theorem polarVec_def (r φ : ℝ) :
    polarVec r φ = !₂[r * Real.cos φ, r * Real.sin φ] := by rfl

@[simp]
theorem polarVec_zero_left (φ : ℝ) : polarVec 0 φ = 0 := by
  ext i
  fin_cases i <;> simp [polarVec_def]

/-- Polar angle $\arg(v_0 + i v_1) \in (-\pi, \pi]$ of a vector
$v \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$. -/
def vecArg (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ⟨v 0, v 1⟩

theorem vecArg_def (v : EuclideanSpace ℝ (Fin 2)) :
    vecArg v = Complex.arg ⟨v 0, v 1⟩ := by rfl

/-- Polar reconstruction of any two-dimensional Euclidean beam-footprint vector from its radial
norm and polar angle. -/
theorem polarVec_norm_vecArg (v : EuclideanSpace ℝ (Fin 2)) :
    polarVec ‖v‖ (vecArg v) = v := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hnorm : ‖z‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg v), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [z, sq]
  ext i
  fin_cases i
  · simp [polarVec_def, vecArg_def, ← hnorm, z]
  · simp [polarVec_def, vecArg_def, ← hnorm, z]

/-- Squared Euclidean norm $\|\mathrm{polarVec}(r, \varphi)\|^2 = r^2$. -/
theorem norm_polarVec_sq (r φ : ℝ) : ‖polarVec r φ‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, polarVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ

/-- Euclidean norm $\|\mathrm{polarVec}(r, \varphi)\| = |r|$. -/
@[simp]
theorem norm_polarVec (r φ : ℝ) : ‖polarVec r φ‖ = |r| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_polarVec_sq, sq_abs]

/-- Real inner product $\langle \mathrm{polarVec}(s, \phi), \mathrm{polarVec}(\delta, \theta)\rangle
= s \delta \cos(\phi - \theta)$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem inner_polarVec (s φ δ θ : ℝ) :
    @inner ℝ _ _ (polarVec s φ) (polarVec δ θ) = s * δ * Real.cos (φ - θ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp only [polarVec_def, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]
  ring

/-- Superposition vector $\mathbf{r}_i = \mathbf{s}_i + \mathbf{d}$ of the $i$-th CCR position
$\mathbf{s}_i$ and the beam displacement $\mathbf{d}$ from the origin. -/
def superpositionVec (s_vec d_vec : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  s_vec + d_vec

theorem superpositionVec_def (s_vec d_vec : EuclideanSpace ℝ (Fin 2)) :
    superpositionVec s_vec d_vec = s_vec + d_vec := by rfl

/-- Polar expansion of the squared radial distance:
$\|\mathbf{s}_i + \mathbf{d}\|^2 = s_i^2 + \delta^2 + 2 s_i \delta \cos(\phi_i - \theta)$ for
$\mathbf{s}_i = (s_i \cos\phi_i, s_i \sin\phi_i)^T$ and
$\mathbf{d} = (\delta \cos\theta, \delta \sin\theta)^T$. -/
theorem norm_superpositionVec_sq_polar (s φ δ θ : ℝ) :
    ‖superpositionVec (polarVec s φ) (polarVec δ θ)‖ ^ 2 =
      s ^ 2 + δ ^ 2 + 2 * s * δ * Real.cos (φ - θ) := by
  rw [superpositionVec_def, @norm_add_sq_real (EuclideanSpace ℝ (Fin 2)), norm_polarVec_sq,
    norm_polarVec_sq, inner_polarVec]
  ring

/-- Far-field uplink beamwidth $w = z \theta_{\mathrm{GS}}$ at propagation distance $z$ and uplink
beam divergence angle $\theta_{\mathrm{GS}}$. -/
def uplinkBeamwidth (z θ_GS : ℝ) : ℝ :=
  z * θ_GS

theorem uplinkBeamwidth_def (z θ_GS : ℝ) :
    uplinkBeamwidth z θ_GS = z * θ_GS := by rfl

/-- Maximum fraction of collected power (zero-displacement pointing loss)
$A_0 = 2 a_{\mathrm{Re}}^2 / w^2$ for effective CCR radius $a_{\mathrm{Re}}$ and beamwidth $w$. -/
def maxPointingLoss (a_Re w : ℝ) : ℝ :=
  2 * a_Re ^ 2 / w ^ 2

theorem maxPointingLoss_def (a_Re w : ℝ) :
    maxPointingLoss a_Re w = 2 * a_Re ^ 2 / w ^ 2 := by rfl

/-- Far-field Gaussian beam pointing-loss profile
$Z_i(\mathbf{r}_i; w) = A_0 \exp\left(-\frac{2\|\mathbf{r}_i\|^2}{w^2}\right)$. -/
def gaussianBeamPointingLoss (A_0 w : ℝ) (r_vec : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A_0 * Real.exp (-2 * ‖r_vec‖ ^ 2 / w ^ 2)

theorem gaussianBeamPointingLoss_def (A_0 w : ℝ) (r_vec : EuclideanSpace ℝ (Fin 2)) :
    gaussianBeamPointingLoss A_0 w r_vec = A_0 * Real.exp (-2 * ‖r_vec‖ ^ 2 / w ^ 2) := by rfl

/-- Polar form of the Gaussian beam pointing loss at superposition position
$\mathbf{r}_i = \mathbf{s}_i + \mathbf{d}$:
$Z_i = A_0 \exp\left(-\frac{2(s_i^2 + \delta^2 + 2 s_i \delta \cos(\phi_i - \theta))}{w^2}\right)$.
-/
theorem gaussianBeamPointingLoss_polar (A_0 w s φ δ θ : ℝ) :
    gaussianBeamPointingLoss A_0 w (superpositionVec (polarVec s φ) (polarVec δ θ)) =
      A_0 * Real.exp (-2 * (s ^ 2 + δ ^ 2 + 2 * s * δ * Real.cos (φ - θ)) / w ^ 2) := by
  rw [gaussianBeamPointingLoss_def, norm_superpositionVec_sq_polar]

theorem gaussianBeamPointingLoss_pos {A_0 : ℝ} (hA : 0 < A_0) (w : ℝ)
    (r_vec : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussianBeamPointingLoss A_0 w r_vec :=
  mul_pos hA (Real.exp_pos _)

theorem gaussianBeamPointingLoss_le {A_0 : ℝ} (hA : 0 ≤ A_0) (w : ℝ)
    (r_vec : EuclideanSpace ℝ (Fin 2)) :
    gaussianBeamPointingLoss A_0 w r_vec ≤ A_0 := by
  rw [gaussianBeamPointingLoss_def]
  have hneg : -2 * ‖r_vec‖ ^ 2 / w ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg w)
  exact mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr hneg)

/-- Isotropic two-dimensional jitter covariance matrix
$\Sigma_{\mathbf{r}} = \mathrm{diag}(\sigma_s^2, \sigma_s^2) = \sigma_s^2 I_2$. -/
def isotropicCovMatrix (σ_s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  σ_s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem isotropicCovMatrix_def (σ_s : ℝ) :
    isotropicCovMatrix σ_s = σ_s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- For $\sigma_s \neq 0$, the isotropic jitter covariance matrix $\sigma_s^2 I_2$ is positive
definite. -/
theorem isotropicCovMatrix_posDef {σ_s : ℝ} (hσ : σ_s ≠ 0) :
    (isotropicCovMatrix σ_s).PosDef := by
  rw [isotropicCovMatrix_def]
  exact Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- Canonical bivariate Gaussian probability measure of the displaced beam vector
$\mathbf{r}_i = \mathbf{s}_i + \mathbf{d} \sim \mathcal{N}(\mathbf{s}_i, \sigma_s^2 I_2)$. -/
def beamDisplacementMeasure (σ_s : ℝ) (s_vec : EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.multivariateGaussian s_vec (isotropicCovMatrix σ_s)

theorem beamDisplacementMeasure_def (σ_s : ℝ) (s_vec : EuclideanSpace ℝ (Fin 2)) :
    beamDisplacementMeasure σ_s s_vec =
      ProbabilityTheory.multivariateGaussian s_vec (isotropicCovMatrix σ_s) := by rfl

/-- Bivariate Gaussian probability density function
$f_{\mathbf{r}_i}(\mathbf{r}) = \frac{1}{2\pi \sigma_s^2}
  \exp\left(-\frac{\|\mathbf{r} - \mathbf{s}_i\|^2}{2\sigma_s^2}\right)$
of the displaced beam vector $\mathbf{r}_i = \mathbf{s}_i + \mathbf{d}$ with isotropic covariance
matrix $\Sigma_{\mathbf{r}} = \mathrm{diag}(\sigma_s^2, \sigma_s^2)$. -/
def beamDisplacementPdf (σ_s : ℝ) (s_vec r_vec : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / (2 * π * σ_s ^ 2) * Real.exp (-‖r_vec - s_vec‖ ^ 2 / (2 * σ_s ^ 2))

theorem beamDisplacementPdf_def (σ_s : ℝ) (s_vec r_vec : EuclideanSpace ℝ (Fin 2)) :
    beamDisplacementPdf σ_s s_vec r_vec =
      1 / (2 * π * σ_s ^ 2) * Real.exp (-‖r_vec - s_vec‖ ^ 2 / (2 * σ_s ^ 2)) := by rfl

/-- For $\sigma_s > 0$, `beamDisplacementPdf σ_s s_vec` coincides with the canonical multivariate
Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal s_vec (isotropicCovMatrix σ_s)`.
-/
theorem beamDisplacementPdf_eq_multivariateGaussianPDFReal {σ_s : ℝ} (hσ : 0 < σ_s)
    (s_vec r_vec : EuclideanSpace ℝ (Fin 2)) :
    beamDisplacementPdf σ_s s_vec r_vec =
      TauCeti.Probability.multivariateGaussianPDFReal s_vec (isotropicCovMatrix σ_s) r_vec := by
  have hσ2 : σ_s ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hinv : (isotropicCovMatrix σ_s)⁻¹ = (σ_s ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [isotropicCovMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hσ2, one_smul, mul_one]
  have hdet : (isotropicCovMatrix σ_s).det ^ (-(1 : ℝ) / 2) = (σ_s ^ 2)⁻¹ := by
    rw [isotropicCovMatrix_def, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Real.rpow_two (σ_s ^ 2), ← Real.rpow_mul (sq_nonneg σ_s),
      show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have h2pi : (2 * π) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * π)⁻¹ := by
    rw [Fintype.card_fin, Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hquad :
      @inner ℝ _ _ (r_vec - s_vec) ((isotropicCovMatrix σ_s)⁻¹.toEuclideanLin (r_vec - s_vec)) =
        (σ_s ^ 2)⁻¹ * ‖r_vec - s_vec‖ ^ 2 := by
    rw [hinv, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_one, LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [beamDisplacementPdf_def,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def s_vec (isotropicCovMatrix σ_s))
      r_vec,
    h2pi, hdet, hquad]
  congr 1
  · field_simp [Real.pi_ne_zero, hσ2]
  · congr 1
    field_simp [hσ2]

/-- Rician radial probability density function
$f_{R_i}(r) = \frac{r}{\sigma_s^2} \exp\left(-\frac{r^2 + s_i^2}{2\sigma_s^2}\right)
  I_0\left(\frac{r s_i}{\sigma_s^2}\right)$
of the radial distance $r = \|\mathbf{r}_i\|$. -/
def ricianRadialPdf (σ_s s_i r : ℝ) : ℝ :=
  (r / σ_s ^ 2) * Real.exp (-(r ^ 2 + s_i ^ 2) / (2 * σ_s ^ 2)) *
    Real.besselI 0 (r * s_i / σ_s ^ 2)

theorem ricianRadialPdf_def (σ_s s_i r : ℝ) :
    ricianRadialPdf σ_s s_i r =
      (r / σ_s ^ 2) * Real.exp (-(r ^ 2 + s_i ^ 2) / (2 * σ_s ^ 2)) *
        Real.besselI 0 (r * s_i / σ_s ^ 2) := by rfl

/-- For $\sigma_s > 0$, $s_i \ge 0$, and $r > 0$, `ricianRadialPdf σ_s s_i r` coincides with the
canonical two-degree-of-freedom noncentral chi density
`TauCeti.Probability.noncentralChiPDFReal 2 (s_i.toNNReal / σ_s.toNNReal) σ_s r`. -/
theorem ricianRadialPdf_eq_noncentralChiPDFReal {σ_s s_i r : ℝ} (hσ : 0 < σ_s) (hs : 0 ≤ s_i)
    (hr : 0 < r) :
    ricianRadialPdf σ_s s_i r =
      TauCeti.Probability.noncentralChiPDFReal 2 (s_i.toNNReal / σ_s.toNNReal) σ_s r := by
  rw [ricianRadialPdf_def,
    TauCeti.Probability.noncentralChiPDFReal_two_div_scale_eq_besselI s_i.toNNReal hσ hr,
    Real.coe_toNNReal s_i hs]

/-- Pushforward of the bivariate Gaussian displacement law `beamDisplacementMeasure σ_s s_vec`
under the Euclidean norm is the canonical noncentral chi (Rician) measure with $k = 2$ degrees
of freedom, noncentrality $\|\mathbf{s}_i\| / \sigma_s$, and scale $\sigma_s$. -/
theorem map_norm_beamDisplacementMeasure {σ_s : ℝ} (hσ : 0 < σ_s)
    (s_vec : EuclideanSpace ℝ (Fin 2)) :
    (beamDisplacementMeasure σ_s s_vec).map (fun r ↦ ‖r‖) =
      TauCeti.Probability.noncentralChiMeasure 2 (‖s_vec‖₊ / σ_s.toNNReal) σ_s := by
  rw [beamDisplacementMeasure_def, isotropicCovMatrix_def,
    TauCeti.Probability.map_norm_multivariateGaussian_noncentral_of_scale s_vec hσ]
  simp

/-- The Rician radial density integrates to $1$ over $(0, \infty)$ for every $\sigma_s > 0$ and
$s_i \ge 0$. -/
theorem integral_ricianRadialPdf_eq_one {σ_s s_i : ℝ} (hσ : 0 < σ_s) (hs : 0 ≤ s_i) :
    ∫ r in Ioi (0 : ℝ), ricianRadialPdf σ_s s_i r = 1 := by
  have hσ' : 0 < √2 * σ_s := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hsq : (√2 * σ_s) ^ 2 = 2 * σ_s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hcongr :
      (fun r ↦ ricianRadialPdf σ_s s_i r) =
        (fun r ↦ (2 * r / (√2 * σ_s) ^ 2) * Real.exp (-(r ^ 2 + s_i ^ 2) / (√2 * σ_s) ^ 2) *
          Real.besselI 0 (2 * s_i * r / (√2 * σ_s) ^ 2)) := by
    ext r
    have h1 : r / σ_s ^ 2 = 2 * r / (2 * σ_s ^ 2) := by field_simp [hσ.ne']
    have h2 : r * s_i / σ_s ^ 2 = 2 * s_i * r / (2 * σ_s ^ 2) := by field_simp [hσ.ne']
    rw [ricianRadialPdf_def, hsq, h1, h2]
  rw [hcongr]
  exact Real.integral_Ioi_besselI_zero_rician_eq_one hσ' hs

/-- Pointing-loss probability density function
$f_{Z_i}(Z) = \frac{w^2}{4\sigma_s^2} \cdot \frac{1}{Z}
  \left(\frac{Z}{A_0}\right)^{\frac{w^2}{4\sigma_s^2}}
  e^{-\frac{s_i^2}{2\sigma_s^2}}
  I_0\left(\frac{s_i}{\sigma_s^2}\sqrt{-\frac{w^2}{2}\ln\frac{Z}{A_0}}\right)$
for $0 < Z \le A_0$ (and $0$ outside $(0, A_0]$). -/
def pointingLossPdf (A_0 w σ_s s_i Z : ℝ) : ℝ :=
  if 0 < Z ∧ Z ≤ A_0 then
    (w ^ 2 / (4 * σ_s ^ 2)) * (1 / Z) * (Z / A_0) ^ (w ^ 2 / (4 * σ_s ^ 2)) *
      Real.exp (-(s_i ^ 2 / (2 * σ_s ^ 2))) *
      Real.besselI 0 ((s_i / σ_s ^ 2) * Real.sqrt (-(w ^ 2 / 2) * Real.log (Z / A_0)))
  else 0

theorem pointingLossPdf_def (A_0 w σ_s s_i Z : ℝ) :
    pointingLossPdf A_0 w σ_s s_i Z =
      if 0 < Z ∧ Z ≤ A_0 then
        (w ^ 2 / (4 * σ_s ^ 2)) * (1 / Z) * (Z / A_0) ^ (w ^ 2 / (4 * σ_s ^ 2)) *
          Real.exp (-(s_i ^ 2 / (2 * σ_s ^ 2))) *
          Real.besselI 0 ((s_i / σ_s ^ 2) * Real.sqrt (-(w ^ 2 / 2) * Real.log (Z / A_0)))
      else 0 := by rfl

theorem pointingLossPdf_of_mem {A_0 w σ_s s_i Z : ℝ} (hZ : Z ∈ Ioc 0 A_0) :
    pointingLossPdf A_0 w σ_s s_i Z =
      (w ^ 2 / (4 * σ_s ^ 2)) * (1 / Z) * (Z / A_0) ^ (w ^ 2 / (4 * σ_s ^ 2)) *
        Real.exp (-(s_i ^ 2 / (2 * σ_s ^ 2))) *
        Real.besselI 0 ((s_i / σ_s ^ 2) * Real.sqrt (-(w ^ 2 / 2) * Real.log (Z / A_0))) := by
  rw [pointingLossPdf_def, ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioc.mp hZ) h]

@[simp]
theorem pointingLossPdf_of_not_mem {A_0 w σ_s s_i Z : ℝ} (hZ : Z ∉ Ioc 0 A_0) :
    pointingLossPdf A_0 w σ_s s_i Z = 0 := by
  rw [pointingLossPdf_def, ite_eq_right_iff.mpr fun h ↦ absurd (mem_Ioc.mpr h) hZ]

theorem pointingLossPdf_pos {A_0 w σ_s s_i Z : ℝ} (hA : 0 < A_0) (hw : w ≠ 0) (hσ : σ_s ≠ 0)
    (hZ : Z ∈ Ioc 0 A_0) : 0 < pointingLossPdf A_0 w σ_s s_i Z := by
  rw [pointingLossPdf_of_mem hZ]
  have hZ0 : 0 < Z := hZ.1
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  have hσ2 : 0 < σ_s ^ 2 := sq_pos_of_ne_zero hσ
  have hZA : 0 < Z / A_0 := div_pos hZ0 hA
  have hI0 : 0 < Real.besselI 0
      ((s_i / σ_s ^ 2) * Real.sqrt (-(w ^ 2 / 2) * Real.log (Z / A_0))) :=
    Real.besselI_zero_left_pos _
  positivity

theorem pointingLossPdf_nonneg {A_0 w σ_s s_i : ℝ} (hA : 0 < A_0) (hw : w ≠ 0) (hσ : σ_s ≠ 0)
    (Z : ℝ) : 0 ≤ pointingLossPdf A_0 w σ_s s_i Z := by
  by_cases hZ : Z ∈ Ioc 0 A_0
  · exact (pointingLossPdf_pos hA hw hσ hZ).le
  · rw [pointingLossPdf_of_not_mem hZ]

private theorem continuousOn_pointingLossPdf {A_0 w σ_s s_i : ℝ} (hA : 0 < A_0) :
    ContinuousOn (pointingLossPdf A_0 w σ_s s_i) (Ioc 0 A_0) := by
  let f : ℝ → ℝ := fun Z ↦
    (w ^ 2 / (4 * σ_s ^ 2)) * (1 / Z) * (Z / A_0) ^ (w ^ 2 / (4 * σ_s ^ 2)) *
      Real.exp (-(s_i ^ 2 / (2 * σ_s ^ 2))) *
      Real.besselI 0 ((s_i / σ_s ^ 2) * Real.sqrt (-(w ^ 2 / 2) * Real.log (Z / A_0)))
  refine ContinuousOn.congr ?_ (fun Z hZ ↦ pointingLossPdf_of_mem hZ)
  intro Z (hZ : Z ∈ Ioc 0 A_0)
  have hZ0 : Z ≠ 0 := hZ.1.ne'
  have hZA : Z / A_0 ≠ 0 := (div_pos hZ.1 hA).ne'
  have hcont_bessel : Continuous (Real.besselI (0 : ℝ)) := by
    simpa using Real.continuous_besselI_natCast 0
  have harg : ContinuousAt
      (fun x : ℝ ↦ (s_i / σ_s ^ 2) * Real.sqrt (-(w ^ 2 / 2) * Real.log (x / A_0))) Z :=
    continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.mul ((continuousAt_id.div_const A_0).log hZA)))
  exact (((((continuousAt_const.mul (continuousAt_const.div continuousAt_id hZ0)).mul
    ((continuousAt_id.div_const A_0).rpow_const (Or.inl hZA))).mul continuousAt_const).mul
    (hcont_bessel.continuousAt.comp harg))).continuousWithinAt

/-- Jacobian change-of-variables identity between the pointing-loss density $f_{Z_i}(Z)$ and the
Rician radial density $f_{R_i}(r)$ under $Z(r) = A_0 \exp(-2 r^2 / w^2)$: for $A_0 > 0$,
$w > 0$, $\sigma_s \neq 0$, and $r \ge 0$,
$f_{Z_i}(Z(r)) \cdot |Z'(r)| = f_{R_i}(r)$ where $|Z'(r)| = \frac{4 r}{w^2} Z(r)$. -/
theorem pointingLossPdf_jacobian_eq_ricianRadialPdf {A_0 w σ_s : ℝ} (hA : 0 < A_0)
    (hw : 0 < w) (hσ : σ_s ≠ 0) (s_i : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    pointingLossPdf A_0 w σ_s s_i (A_0 * Real.exp (-2 * r ^ 2 / w ^ 2)) *
        (4 * r / w ^ 2 * (A_0 * Real.exp (-2 * r ^ 2 / w ^ 2))) =
      ricianRadialPdf σ_s s_i r := by
  set Z := A_0 * Real.exp (-2 * r ^ 2 / w ^ 2)
  have hZ_pos : 0 < Z := mul_pos hA (Real.exp_pos _)
  have hZ_le : Z ≤ A_0 := mul_le_of_le_one_right hA.le <| Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg r)) (sq_nonneg w)
  rw [pointingLossPdf_of_mem ⟨hZ_pos, hZ_le⟩, ricianRadialPdf_def]
  have hZA : Z / A_0 = Real.exp (-2 * r ^ 2 / w ^ 2) := mul_div_cancel_left₀ _ hA.ne'
  have hsqrt : Real.sqrt (-(w ^ 2 / 2) * Real.log (Z / A_0)) = r := by
    rw [hZA, Real.log_exp]
    have harg : -(w ^ 2 / 2) * (-2 * r ^ 2 / w ^ 2) = r ^ 2 := by field_simp [hw.ne']
    rw [harg, Real.sqrt_sq hr]
  have hrpow : (Z / A_0) ^ (w ^ 2 / (4 * σ_s ^ 2)) = Real.exp (-(r ^ 2 / (2 * σ_s ^ 2))) := by
    rw [hZA, ← Real.exp_mul]; congr 1; field_simp [hw.ne', hσ]; ring
  have hexp_comb :
      Real.exp (-(r ^ 2 / (2 * σ_s ^ 2))) * Real.exp (-(s_i ^ 2 / (2 * σ_s ^ 2))) =
        Real.exp (-(r ^ 2 + s_i ^ 2) / (2 * σ_s ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsqrt, hrpow, show (s_i / σ_s ^ 2) * r = r * s_i / σ_s ^ 2 by ring]
  calc
    w ^ 2 / (4 * σ_s ^ 2) * (1 / Z) * Real.exp (-(r ^ 2 / (2 * σ_s ^ 2))) *
        Real.exp (-(s_i ^ 2 / (2 * σ_s ^ 2))) * Real.besselI 0 (r * s_i / σ_s ^ 2) *
        (4 * r / w ^ 2 * Z)
      = (w ^ 2 / (4 * σ_s ^ 2) * (4 * r / w ^ 2) * (Z / Z)) *
          (Real.exp (-(r ^ 2 / (2 * σ_s ^ 2))) * Real.exp (-(s_i ^ 2 / (2 * σ_s ^ 2)))) *
          Real.besselI 0 (r * s_i / σ_s ^ 2) := by ring
    _ = r / σ_s ^ 2 * Real.exp (-(r ^ 2 + s_i ^ 2) / (2 * σ_s ^ 2)) *
          Real.besselI 0 (r * s_i / σ_s ^ 2) := by
        rw [div_self hZ_pos.ne', hexp_comb]; field_simp [hw.ne', hσ]

/-- Change-of-variables formula on $[0, R]$ relating integrals against the pointing-loss PDF
$f_{Z_i}(Z)$ and integrals against the Rician radial density $f_{R_i}(r)$: for every continuous test
function $g : \mathbb{R} \to \mathbb{R}$ and $R \ge 0$,
$\int_{A_0 e^{-2 R^2 / w^2}}^{A_0} g(Z) f_{Z_i}(Z)\, dZ
  = \int_0^R g(A_0 e^{-2 r^2 / w^2}) f_{R_i}(r)\, dr$. -/
theorem integral_pointingLossPdf_mul {A_0 w σ_s : ℝ} (hA : 0 < A_0) (hw : 0 < w)
    (hσ : σ_s ≠ 0) (s_i : ℝ) {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ Z in (A_0 * Real.exp (-2 * R ^ 2 / w ^ 2))..A_0,
        g Z * pointingLossPdf A_0 w σ_s s_i Z =
      ∫ r in (0 : ℝ)..R,
        g (A_0 * Real.exp (-2 * r ^ 2 / w ^ 2)) * ricianRadialPdf σ_s s_i r := by
  let φ : ℝ → ℝ := fun r ↦ A_0 * Real.exp (-2 * r ^ 2 / w ^ 2)
  let φ' : ℝ → ℝ := fun r ↦ -(4 * r / w ^ 2 * φ r)
  have hφ_cont : ContinuousOn φ (uIcc 0 R) := by dsimp [φ]; fun_prop
  have hφ'_cont : ContinuousOn φ' (uIcc 0 R) := by dsimp [φ', φ]; fun_prop
  have hφ_deriv : ∀ r ∈ Ioo (min 0 R) (max 0 R), HasDerivWithinAt φ (φ' r) (Ioi r) r := by
    intro r _
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 2 / w ^ 2) (-4 * r / w ^ 2) r := by
      convert ((hasDerivAt_pow 2 r).const_mul (-2)).div_const (w ^ 2) using 1; ring
    refine HasDerivAt.hasDerivWithinAt ?_
    convert h1.exp.const_mul A_0 using 1
    dsimp [φ', φ]; ring
  have hφ_mem : ∀ r : ℝ, φ r ∈ Ioc 0 A_0 := fun r ↦
    ⟨mul_pos hA (Real.exp_pos _), mul_le_of_le_one_right hA.le <| Real.exp_le_one_iff.mpr <|
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg r)) (sq_nonneg w)⟩
  have hh_cont : ContinuousOn (fun Z ↦ g Z * pointingLossPdf A_0 w σ_s s_i Z) (φ '' uIcc 0 R) :=
    (hg.continuousOn.mul (continuousOn_pointingLossPdf hA)).mono
      (by rintro _ ⟨r, _, rfl⟩; exact hφ_mem r)
  have hcomp := intervalIntegral.integral_comp_mul_deriv'' hφ_cont hφ_deriv hφ'_cont hh_cont
  rw [show φ 0 = A_0 by simp [φ], intervalIntegral.integral_symm (φ R) A_0] at hcomp
  have hRHS :
      ∫ r in (0 : ℝ)..R, (g (φ r) * pointingLossPdf A_0 w σ_s s_i (φ r)) * φ' r =
        -(∫ r in (0 : ℝ)..R, g (φ r) * ricianRadialPdf σ_s s_i r) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR] at hr
    have hjac := pointingLossPdf_jacobian_eq_ricianRadialPdf hA hw hσ s_i hr.1
    dsimp [φ', φ] at hjac ⊢
    linear_combination -g (A_0 * Real.exp (-2 * r ^ 2 / w ^ 2)) * hjac
  dsimp only [Function.comp_apply] at hcomp
  rw [hRHS] at hcomp
  dsimp only [φ] at hcomp
  linarith

private theorem measure_union_eq_of_null_right {μ : Measure ℝ} {s t : Set ℝ} (ht : μ t = 0) :
    μ (s ∪ t) = μ s :=
  le_antisymm ((measure_union_le s t).trans (by rw [ht, add_zero])) (measure_mono subset_union_left)

private theorem map_noncentralChiMeasure_eq_withDensity_pointingLossPdf
    {A_0 w σ_s s_i : ℝ} (hA : 0 < A_0) (hw : 0 < w) (hσ : 0 < σ_s) (hs : 0 ≤ s_i) :
    (TauCeti.Probability.noncentralChiMeasure 2 (s_i.toNNReal / σ_s.toNNReal) σ_s).map
        (fun r ↦ A_0 * Real.exp (-2 * r ^ 2 / w ^ 2)) =
      volume.withDensity (fun Z ↦ ENNReal.ofReal (pointingLossPdf A_0 w σ_s s_i Z)) := by
  set φ : ℝ → ℝ := fun r ↦ A_0 * Real.exp (-2 * r ^ 2 / w ^ 2)
  set δ : ℝ≥0 := s_i.toNNReal / σ_s.toNNReal
  set μ_r : Measure ℝ := TauCeti.Probability.noncentralChiMeasure 2 δ σ_s
  set μ : Measure ℝ := μ_r.map φ
  set ν : Measure ℝ := volume.withDensity (fun Z ↦ ENNReal.ofReal (pointingLossPdf A_0 w σ_s s_i Z))
  have hφ_meas : Measurable φ := by fun_prop
  have hμ_r_prob : IsProbabilityMeasure μ_r :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (by norm_num) hσ
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr hμ_r_prob
  have hμ_compl : μ (Ioc 0 A_0)ᶜ = 0 := by
    rw [Measure.map_apply hφ_meas measurableSet_Ioc.compl]
    have hae : ∀ᵐ r ∂μ_r, r ∉ φ ⁻¹' (Ioc 0 A_0)ᶜ := by
      filter_upwards [TauCeti.Probability.ae_pos_noncentralChiMeasure (by norm_num) δ σ_s]
        with r _
      simp only [mem_preimage, mem_compl_iff, not_not, mem_Ioc]
      exact ⟨mul_pos hA (Real.exp_pos _), mul_le_of_le_one_right hA.le <| Real.exp_le_one_iff.mpr <|
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg r)) (sq_nonneg w)⟩
    exact ae_iff.mp (by simpa using hae)
  have hν_compl : ν (Ioc 0 A_0)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioc.compl]
    refine (setLIntegral_congr_fun measurableSet_Ioc.compl fun Z hZ ↦ ?_).trans lintegral_zero
    rw [pointingLossPdf_of_not_mem hZ, ENNReal.ofReal_zero]
  have h_Ioi_mem : ∀ {t : ℝ}, t ∈ Ioc 0 A_0 → μ (Ioi t) = ν (Ioi t) := by
    intro t ht
    set R : ℝ := Real.sqrt (-(w ^ 2 / 2) * Real.log (t / A_0))
    have hlog_le : Real.log (t / A_0) ≤ 0 := Real.log_nonpos (div_pos ht.1 hA).le
      ((div_le_one hA).mpr ht.2)
    have hrad : 0 ≤ -(w ^ 2 / 2) * Real.log (t / A_0) :=
      mul_nonneg_of_nonpos_of_nonpos (by positivity |> fun h ↦ neg_nonpos.mpr h) hlog_le
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hφR : φ R = t := by
      have hR2 : R ^ 2 = -(w ^ 2 / 2) * Real.log (t / A_0) := Real.sq_sqrt hrad
      dsimp [φ]
      rw [hR2, show -2 * (-(w ^ 2 / 2) * Real.log (t / A_0)) / w ^ 2 = Real.log (t / A_0) by
        field_simp [hw.ne'], Real.exp_log (div_pos ht.1 hA), mul_div_cancel₀ _ hA.ne']
    have hpre : φ ⁻¹' Ioi t ∩ Ioi 0 = Ioo 0 R := by
      ext r
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
      refine ⟨fun ⟨hlt, hr0⟩ ↦ ⟨hr0, ?_⟩, fun ⟨hr0, hrR⟩ ↦ ⟨?_, hr0⟩⟩
      · by_contra hge
        have hle : R ≤ r := not_lt.mp hge
        have hsq : R ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hle
        have hdiv : -2 * r ^ 2 / w ^ 2 ≤ -2 * R ^ 2 / w ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg w)
        have hφ_le : φ r ≤ φ R := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) hA.le
        linarith
      · have hsq : r ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hrR
        have hdiv : -2 * R ^ 2 / w ^ 2 < -2 * r ^ 2 / w ^ 2 :=
          div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hw)
        rw [← hφR]
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hdiv) hA
    have hμ_eq : μ (Ioi t) = ENNReal.ofReal (∫ r in (0 : ℝ)..R, ricianRadialPdf σ_s s_i r) := by
      dsimp only [μ, μ_r]
      rw [Measure.map_apply hφ_meas measurableSet_Ioi,
        TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) hσ,
        withDensity_apply _ (hφ_meas measurableSet_Ioi)]
      have hsplit :
          ∫⁻ r in φ ⁻¹' Ioi t, TauCeti.Probability.noncentralChiPDF 2 δ σ_s r =
            ∫⁻ r in Ioo 0 R, ENNReal.ofReal (ricianRadialPdf σ_s s_i r) := by
        rw [← lintegral_indicator (hφ_meas measurableSet_Ioi), ← hpre,
          ← lintegral_indicator ((hφ_meas measurableSet_Ioi).inter measurableSet_Ioi)]
        refine lintegral_congr fun r ↦ ?_
        by_cases hr : 0 < r
        · by_cases hm : r ∈ φ ⁻¹' Ioi t
          · have hmem : r ∈ φ ⁻¹' Ioi t ∩ Ioi 0 := ⟨hm, hr⟩
            rw [indicator_of_mem hm, indicator_of_mem hmem,
              TauCeti.Probability.noncentralChiPDF_eq_ofReal,
              ← ricianRadialPdf_eq_noncentralChiPDFReal hσ hs hr]
          · have hnot : r ∉ φ ⁻¹' Ioi t ∩ Ioi 0 := fun h ↦ hm h.1
            rw [indicator_of_notMem hm, indicator_of_notMem hnot]
        · have hnot : r ∉ φ ⁻¹' Ioi t ∩ Ioi 0 := fun h ↦ hr h.2
          rw [indicator_of_notMem hnot]
          by_cases hm : r ∈ φ ⁻¹' Ioi t
          · rw [indicator_of_mem hm,
              TauCeti.Probability.noncentralChiPDF_of_nonpos (not_lt.mp hr)]
          · rw [indicator_of_notMem hm]
      rw [hsplit, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        intervalIntegral.integral_of_le hR0]
      have hcont_r : Continuous (ricianRadialPdf σ_s s_i) := by
        have hb : Continuous (Real.besselI (0 : ℝ)) := by
          simpa using Real.continuous_besselI_natCast 0
        have hdef : ricianRadialPdf σ_s s_i = fun r ↦ (r / σ_s ^ 2) *
            Real.exp (-(r ^ 2 + s_i ^ 2) / (2 * σ_s ^ 2)) *
            Real.besselI 0 (r * s_i / σ_s ^ 2) := funext (ricianRadialPdf_def σ_s s_i)
        rw [hdef]
        exact (((continuous_id.div_const _).mul (by fun_prop)).mul
          (hb.comp (continuous_id.mul_const _ |>.div_const _)))
      have hnn_r : ∀ᵐ r ∂volume.restrict (Ioc 0 R), 0 ≤ ricianRadialPdf σ_s s_i r := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [ricianRadialPdf_eq_noncentralChiPDFReal hσ hs hr.1]
        exact TauCeti.Probability.noncentralChiPDFReal_nonneg 2 δ σ_s r
      exact (ofReal_integral_eq_lintegral_ofReal
        (hcont_r.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hnn_r).symm
    have hν_eq : ν (Ioi t) =
        ENNReal.ofReal (∫ Z in t..A_0, pointingLossPdf A_0 w σ_s s_i Z) := by
      have hset : ν (Ioi t) = ν (Ioc t A_0) := by
        have hunion : Ioi t = Ioc t A_0 ∪ Ioi A_0 := by
          ext Z; simp only [mem_Ioi, mem_union, mem_Ioc]
          exact ⟨fun h ↦ (le_or_gt Z A_0).imp (fun hle ↦ ⟨h, hle⟩) id,
            fun h ↦ h.elim And.left (lt_of_le_of_lt ht.2)⟩
        have hsubA : Ioi A_0 ⊆ (Ioc 0 A_0)ᶜ := fun Z hZ ↦ by
          simp [mem_Ioc, not_le.mpr (mem_Ioi.mp hZ)]
        rw [hunion, measure_union_eq_of_null_right (measure_mono_null hsubA hν_compl)]
      rw [hset, withDensity_apply _ measurableSet_Ioc, intervalIntegral.integral_of_le ht.2]
      have hsub : Icc t A_0 ⊆ Ioc 0 A_0 := fun Z hZ ↦ ⟨lt_of_lt_of_le ht.1 hZ.1, hZ.2⟩
      have hint : IntegrableOn (pointingLossPdf A_0 w σ_s s_i) (Ioc t A_0) :=
        ((continuousOn_pointingLossPdf hA).mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hnn : ∀ᵐ Z ∂volume.restrict (Ioc t A_0), 0 ≤ pointingLossPdf A_0 w σ_s s_i Z :=
        Filter.Eventually.of_forall (pointingLossPdf_nonneg hA hw.ne' hσ.ne')
      exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    have hchange := integral_pointingLossPdf_mul hA hw hσ.ne' s_i hR0
      (g := fun _ ↦ 1) continuous_const
    dsimp only [φ] at hφR
    simp only [one_mul, hφR] at hchange
    rw [hμ_eq, hν_eq, hchange]
  have hIoc_eq : μ (Ioc 0 A_0) = ν (Ioc 0 A_0) := by
    let a : ℕ → ℝ := fun n ↦ A_0 / (n + 2 : ℝ)
    have ha_mem : ∀ n, a n ∈ Ioc 0 A_0 := fun n ↦ by
      refine ⟨div_pos hA (by positivity), ?_⟩
      exact div_le_self hA.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hunion : Ioc 0 A_0 = ⋃ n : ℕ, Ioc (a n) A_0 := by
      ext Z; simp only [mem_Ioc, mem_iUnion]
      refine ⟨fun ⟨hZ0, hZA⟩ ↦ ?_, fun ⟨n, h1, h2⟩ ↦ ⟨lt_trans (ha_mem n).1 h1, h2⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (A_0 / Z)
      refine ⟨n, ?_, hZA⟩
      have hden : 0 < (n + 2 : ℝ) := by positivity
      rw [div_lt_iff₀ hden]
      have h1 : A_0 < Z * n := by rwa [div_lt_iff₀ hZ0, mul_comm] at hn
      nlinarith
    have hmono : Monotone (fun n ↦ Ioc (a n) A_0) := fun m n hmn Z hZ ↦
      ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hA.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 2)) hZ.1, hZ.2⟩
    have hstep : ∀ n, μ (Ioc (a n) A_0) = ν (Ioc (a n) A_0) := fun n ↦ by
      have hun : Ioi (a n) = Ioc (a n) A_0 ∪ Ioi A_0 := by
        ext Z; simp only [mem_Ioi, mem_union, mem_Ioc]
        exact ⟨fun h ↦ (le_or_gt Z A_0).imp (fun hle ↦ ⟨h, hle⟩) id,
          fun h ↦ h.elim And.left (lt_of_le_of_lt (ha_mem n).2)⟩
      have hsub : Ioi A_0 ⊆ (Ioc 0 A_0)ᶜ := fun Z hZ ↦ by
        simp [mem_Ioc, not_le.mpr (mem_Ioi.mp hZ)]
      have h1 : μ (Ioi (a n)) = μ (Ioc (a n) A_0) := by
        rw [hun, measure_union_eq_of_null_right (measure_mono_null hsub hμ_compl)]
      have h2 : ν (Ioi (a n)) = ν (Ioc (a n) A_0) := by
        rw [hun, measure_union_eq_of_null_right (measure_mono_null hsub hν_compl)]
      rw [← h1, ← h2, h_Ioi_mem (ha_mem n)]
    rw [hunion, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_congr hstep
  have hμ_univ : μ univ = 1 := measure_univ
  have hμ_Ioc : μ (Ioc 0 A_0) = 1 := by
    rw [← union_compl_self (Ioc 0 A_0), measure_union_eq_of_null_right hμ_compl] at hμ_univ
    exact hμ_univ
  have hν_univ : ν univ = 1 := by
    rw [← union_compl_self (Ioc 0 A_0), measure_union_eq_of_null_right hν_compl,
      ← hIoc_eq, hμ_Ioc]
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.one_lt_top⟩
  have hIoi_all : ∀ t : ℝ, μ (Ioi t) = ν (Ioi t) := fun t ↦ by
    by_cases ht0 : t ≤ 0
    · have hsub : Ioc 0 A_0 ⊆ Ioi t := fun Z hZ ↦ lt_of_le_of_lt ht0 hZ.1
      have hdiff : Ioi t \ Ioc 0 A_0 ⊆ (Ioc 0 A_0)ᶜ := sdiff_subset_compl _ _
      rw [← union_sdiff_cancel hsub,
        measure_union_eq_of_null_right (measure_mono_null hdiff hμ_compl),
        measure_union_eq_of_null_right (measure_mono_null hdiff hν_compl), hIoc_eq]
    · by_cases htA : t ≤ A_0
      · exact h_Ioi_mem ⟨not_le.mp ht0, htA⟩
      · have hsub : Ioi t ⊆ (Ioc 0 A_0)ᶜ := fun Z hZ ↦ by
          simp [mem_Ioc, not_le.mpr (lt_trans (not_le.mp htA) (mem_Ioi.mp hZ))]
        rw [measure_mono_null hsub hμ_compl, measure_mono_null hsub hν_compl]
  refine Measure.ext_of_Iic μ ν fun t ↦ ?_
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _),
    measure_compl measurableSet_Ioi (measure_ne_top ν _), hμ_univ, hν_univ, hIoi_all t]

/-- For every $A_0 > 0$, $w > 0$, $\sigma_s > 0$, and $s_i \ge 0$, the pointing-loss density
$f_{Z_i}(Z)$ integrates to $1$ over $(0, A_0]$. -/
theorem integral_pointingLossPdf_eq_one {A_0 w σ_s s_i : ℝ} (hA : 0 < A_0) (hw : 0 < w)
    (hσ : 0 < σ_s) (hs : 0 ≤ s_i) :
    ∫ Z in Ioc (0 : ℝ) A_0, pointingLossPdf A_0 w σ_s s_i Z = 1 := by
  have hlaw := map_noncentralChiMeasure_eq_withDensity_pointingLossPdf hA hw hσ hs
  have hprob : IsProbabilityMeasure
      ((TauCeti.Probability.noncentralChiMeasure 2 (s_i.toNNReal / σ_s.toNNReal) σ_s).map
        (fun r ↦ A_0 * Real.exp (-2 * r ^ 2 / w ^ 2))) := by
    have hμ_r : IsProbabilityMeasure
        (TauCeti.Probability.noncentralChiMeasure 2 (s_i.toNNReal / σ_s.toNNReal) σ_s) :=
      TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (by norm_num) hσ
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Continuous
      (fun r : ℝ ↦ A_0 * Real.exp (-2 * r ^ 2 / w ^ 2))).measurable.aemeasurable).mpr hμ_r
  have huniv :
      (volume.withDensity (fun Z ↦ ENNReal.ofReal (pointingLossPdf A_0 w σ_s s_i Z))) univ = 1 := by
    rw [← hlaw]; exact measure_univ
  have hcompl :
      (volume.withDensity (fun Z ↦ ENNReal.ofReal (pointingLossPdf A_0 w σ_s s_i Z)))
        (Ioc 0 A_0)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioc.compl]
    refine (setLIntegral_congr_fun measurableSet_Ioc.compl fun Z hZ ↦ ?_).trans lintegral_zero
    rw [pointingLossPdf_of_not_mem hZ, ENNReal.ofReal_zero]
  have hlint : ∫⁻ Z in Ioc (0 : ℝ) A_0, ENNReal.ofReal (pointingLossPdf A_0 w σ_s s_i Z) = 1 := by
    rw [← withDensity_apply _ measurableSet_Ioc]
    rwa [← union_compl_self (Ioc 0 A_0), measure_union_eq_of_null_right hcompl] at huniv
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 A_0)] pointingLossPdf A_0 w σ_s s_i :=
    Filter.Eventually.of_forall (pointingLossPdf_nonneg hA hw.ne' hσ.ne')
  have haesm : AEStronglyMeasurable (pointingLossPdf A_0 w σ_s s_i)
      (volume.restrict (Ioc 0 A_0)) :=
    (continuousOn_pointingLossPdf hA).aestronglyMeasurable measurableSet_Ioc
  rw [integral_eq_lintegral_of_nonneg_ae hae_nn haesm, hlint, ENNReal.toReal_one]

/-- Exact pushforward law of the Gaussian beam pointing loss $Z_i(\mathbf{r}_i; w)$ under the
bivariate Gaussian beam displacement measure $\mathbf{r}_i \sim \mathcal{N}(\mathbf{s}_i,
\sigma_s^2 I_2)$: the distribution of $Z_i$ has Lebesgue density `pointingLossPdf A_0 w σ_s
‖s_vec‖`. -/
theorem map_gaussianBeamPointingLoss_beamDisplacementMeasure {A_0 w σ_s : ℝ} (hA : 0 < A_0)
    (hw : 0 < w) (hσ : 0 < σ_s) (s_vec : EuclideanSpace ℝ (Fin 2)) :
    (beamDisplacementMeasure σ_s s_vec).map (gaussianBeamPointingLoss A_0 w) =
      volume.withDensity (fun Z ↦ ENNReal.ofReal (pointingLossPdf A_0 w σ_s ‖s_vec‖ Z)) := by
  let φ : ℝ → ℝ := fun r ↦ A_0 * Real.exp (-2 * r ^ 2 / w ^ 2)
  have hcomp : gaussianBeamPointingLoss A_0 w = φ ∘ (fun r : EuclideanSpace ℝ (Fin 2) ↦ ‖r‖) := by
    ext r; simp [φ, gaussianBeamPointingLoss_def]
  have hφ_meas : Measurable φ := by fun_prop
  rw [hcomp, ← Measure.map_map hφ_meas continuous_norm.measurable,
    map_norm_beamDisplacementMeasure hσ s_vec]
  have hnn : ‖s_vec‖₊ = ‖s_vec‖.toNNReal := by ext; simp
  rw [hnn]
  exact map_noncentralChiMeasure_eq_withDensity_pointingLossPdf hA hw hσ (norm_nonneg s_vec)

/-- At zero boresight displacement ($s_i = 0$), the pointing-loss density $f_{Z_i}(Z)$ integrates to
$1$ over $(0, A_0]$. -/
theorem integral_pointingLossPdf_zero_boresight {A_0 w σ_s : ℝ} (hA : 0 < A_0) (hw : 0 < w)
    (hσ : 0 < σ_s) :
    ∫ Z in (0 : ℝ)..A_0, pointingLossPdf A_0 w σ_s 0 Z = 1 := by
  rw [intervalIntegral.integral_of_le hA.le]
  exact integral_pointingLossPdf_eq_one hA hw hσ le_rfl

end Papers.arxiv_2303_09151

end
