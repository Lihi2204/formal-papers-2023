module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengying Lou, Baha Eddine Youcef Belmekki, and Mohamed-Slim Alouini, "Coverage Analysis of
Hybrid RF/THz Networks With Best Relay Selection", arXiv:2303.10021 (v1),
https://arxiv.org/abs/2303.10021. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Exponential

/-!
# Core Definitions for Hybrid RF/THz Best-Relay Selection Networks

This module defines the physical parameter structures, channel SNR and rate formulas, small-scale
fading laws (exponential for RF, $\alpha$-$\mu$ for THz), thinned Poisson point process intensities,
nearest-relay distance distributions, crossover association distances $R_{\mathrm{R2T}}$ and
$R_{\mathrm{T2R}}$, and the hybrid relay selection (HRS) coverage event on $\mathbb{R}^2$.

## Main declarations

- `Papers.«arxiv-2303.10021».RFParams`, `Papers.«arxiv-2303.10021».THzParams`,
  `Papers.«arxiv-2303.10021».HybridRelayNetwork`: physical channel and network parameter
  records with `.Positive` predicates.
- `Papers.«arxiv-2303.10021».rfFadingMeasure`,
  `Papers.«arxiv-2303.10021».thzFadingMeasure`: RF unit-mean exponential and THz $\alpha$-$\mu$
  small-scale fading laws.
- `Papers.«arxiv-2303.10021».RFParams.snr`, `Papers.«arxiv-2303.10021».THzParams.snr`,
  `Papers.«arxiv-2303.10021».rateOfSnr`, `Papers.«arxiv-2303.10021».rateThreshold`:
  instantaneous link SNR, dual-hop achievable rate, and rate-to-SNR threshold $\tau_Q$.
- `Papers.«arxiv-2303.10021».rfThinnedDensity`,
  `Papers.«arxiv-2303.10021».thzThinnedDensity`,
  `Papers.«arxiv-2303.10021».rfDistCCDF`, `Papers.«arxiv-2303.10021».rfDistPDF`,
  `Papers.«arxiv-2303.10021».thzDistCCDF`, `Papers.«arxiv-2303.10021».thzDistPDF`:
  thinned inhomogeneous PPP densities and nearest-relay distance CCDFs and PDFs.
- `Papers.«arxiv-2303.10021».rR2T`, `Papers.«arxiv-2303.10021».rT2R`,
  `Papers.«arxiv-2303.10021».rfAssocProb`, `Papers.«arxiv-2303.10021».thzAssocProb`,
  `Papers.«arxiv-2303.10021».rfAssocProbDisc`,
  `Papers.«arxiv-2303.10021».thzAssocProbDisc`: association crossover distances and selection
  probabilities for both whole-plane and finite-disc network models.
- `Papers.«arxiv-2303.10021».rfReliableMarked`,
  `Papers.«arxiv-2303.10021».thzReliableMarked`,
  `Papers.«arxiv-2303.10021».nearestRelayDist`,
  `Papers.«arxiv-2303.10021».hrsCoverageEvent`,
  `Papers.«arxiv-2303.10021».hrsCoverageWholePlane`,
  `Papers.«arxiv-2303.10021».hrsCoverageTruncated`,
  `Papers.«arxiv-2303.10021».hrsCoverageDisc`: marked point-process HRS coverage event and
  closed-form coverage integral expressions.

## Source correspondence

- `main.tex` (`arXiv:2303.10021v1`), Sections II and III:
  network geometry (`\label{section2}`), RF/THz SNR (Eqs. (1)--(2)), thinned relay set
  (Eq. (3)), rate relation (Eq. (4)), Lemmas 1--4, and Theorem 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_10021

/-! ### Constants, planar coordinates, and parameter records -/

/-- Speed of light in meters per second ($c = 3 \times 10^8\,\mathrm{m/s}$). -/
def speedOfLight : ℝ := 3e8

/-- Unfolding lemma for `speedOfLight`. -/
theorem speedOfLight_def : speedOfLight = 3e8 := by rfl

/-- Positivity of `speedOfLight`. -/
theorem speedOfLight_pos : 0 < speedOfLight := by
  rw [speedOfLight_def]
  norm_num

/-- Location of the destination node $D$ at the origin $(0, 0) \in \mathbb{R}^2$. -/
def destinationLoc : EuclideanSpace ℝ (Fin 2) := 0

/-- Unfolding lemma for `destinationLoc`. -/
theorem destinationLoc_def : destinationLoc = 0 := by rfl

/-- Location of the source node $S$ at $(R_{SD}, 0) \in \mathbb{R}^2$. -/
def sourceLoc (rSD : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![rSD, 0]

/-- Unfolding lemma for `sourceLoc`. -/
theorem sourceLoc_def (rSD : ℝ) : sourceLoc rSD = WithLp.toLp 2 ![rSD, 0] := by rfl

/-- Point in $\mathbb{R}^2$ corresponding to polar coordinates $(\rho, \theta)$. -/
def polarPoint (ρ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]

/-- Unfolding lemma for `polarPoint`. -/
theorem polarPoint_def (ρ θ : ℝ) :
    polarPoint ρ θ = WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ] := by rfl

/-- Squared Euclidean distance $\rho^2 + R_{SD}^2 - 2\rho R_{SD}\cos\theta$ in polar form. -/
def distSqPolar (rSD ρ θ : ℝ) : ℝ :=
  ρ ^ 2 + rSD ^ 2 - 2 * ρ * rSD * Real.cos θ

/-- Unfolding lemma for `distSqPolar`. -/
theorem distSqPolar_def (rSD ρ θ : ℝ) :
    distSqPolar rSD ρ θ = ρ ^ 2 + rSD ^ 2 - 2 * ρ * rSD * Real.cos θ := by rfl

/-- Parameters of the RF relay links. -/
@[ext]
structure RFParams where
  /-- RF transmit power $\varepsilon_{\mathrm{RF}}$ (W). -/
  eps : ℝ
  /-- Total RF antenna gain $G_{\mathrm{RF}}$ (linear scale). -/
  gain : ℝ
  /-- RF carrier frequency $\nu_{\mathrm{RF}}$ (Hz). -/
  freq : ℝ
  /-- RF path-loss exponent $\beta_{\mathrm{RF}}$. -/
  beta : ℝ
  /-- RF transmission bandwidth $B_{\mathrm{RF}}$ (Hz). -/
  bw : ℝ
  /-- RF thermal noise variance $\sigma_{\mathrm{RF}}^2$ (W). -/
  noise : ℝ
  /-- Homogeneous PPP density $\lambda_{\mathrm{RF}}$ of RF relays ($\mathrm{m}^{-2}$). -/
  density : ℝ

/-- Physical positivity conditions on RF link parameters. -/
def RFParams.Positive (p : RFParams) : Prop :=
  0 < p.eps ∧ 0 < p.gain ∧ 0 < p.freq ∧ 0 < p.beta ∧ 0 < p.bw ∧ 0 < p.noise ∧ 0 ≤ p.density

/-- Unfolding equivalence for `RFParams.Positive`. -/
theorem RFParams.positive_iff (p : RFParams) :
    p.Positive ↔ 0 < p.eps ∧ 0 < p.gain ∧ 0 < p.freq ∧ 0 < p.beta ∧
      0 < p.bw ∧ 0 < p.noise ∧ 0 ≤ p.density := by rfl

/-- Parameters of the THz relay links. -/
@[ext]
structure THzParams where
  /-- THz transmit power $\varepsilon_{\mathrm{THz}}$ (W). -/
  eps : ℝ
  /-- Total THz antenna gain $G_{\mathrm{THz}}$ (linear scale). -/
  gain : ℝ
  /-- THz carrier frequency $\nu_{\mathrm{THz}}$ (Hz). -/
  freq : ℝ
  /-- THz molecular absorption coefficient $\beta_{\mathrm{THz}}$ ($\mathrm{m}^{-1}$). -/
  beta : ℝ
  /-- $\alpha$-$\mu$ nonlinearity parameter $\alpha$. -/
  alpha : ℝ
  /-- $\alpha$-$\mu$ fading variance parameter $\mu$. -/
  mu : ℝ
  /-- THz transmission bandwidth $B_{\mathrm{THz}}$ (Hz). -/
  bw : ℝ
  /-- THz thermal noise variance $\sigma_{\mathrm{THz}}^2$ (W). -/
  noise : ℝ
  /-- Homogeneous PPP density $\lambda_{\mathrm{THz}}$ of THz relays ($\mathrm{m}^{-2}$). -/
  density : ℝ

/-- Physical positivity conditions on THz link parameters. -/
def THzParams.Positive (p : THzParams) : Prop :=
  0 < p.eps ∧ 0 < p.gain ∧ 0 < p.freq ∧ 0 < p.beta ∧ 0 < p.alpha ∧
    0 < p.mu ∧ 0 < p.bw ∧ 0 < p.noise ∧ 0 ≤ p.density

/-- Unfolding equivalence for `THzParams.Positive`. -/
theorem THzParams.positive_iff (p : THzParams) :
    p.Positive ↔ 0 < p.eps ∧ 0 < p.gain ∧ 0 < p.freq ∧ 0 < p.beta ∧ 0 < p.alpha ∧
      0 < p.mu ∧ 0 < p.bw ∧ 0 < p.noise ∧ 0 ≤ p.density := by rfl

/-- Full parameter specification of a hybrid RF/THz dual-hop relay network. -/
@[ext]
structure HybridRelayNetwork where
  /-- RF channel parameters. -/
  rf : RFParams
  /-- THz channel parameters. -/
  thz : THzParams
  /-- Source-to-destination distance $R_{SD}$ (m). -/
  rSD : ℝ
  /-- Circular deployment disc radius $R_C$ (m). -/
  rC : ℝ
  /-- Desired end-to-end rate threshold $y_{th}$ (bps). -/
  yTh : ℝ

/-- Physical positivity conditions on a hybrid RF/THz relay network. -/
def HybridRelayNetwork.Positive (net : HybridRelayNetwork) : Prop :=
  net.rf.Positive ∧ net.thz.Positive ∧ 0 ≤ net.rSD ∧ 0 < net.rC ∧ 0 < net.yTh

/-- Unfolding equivalence for `HybridRelayNetwork.Positive`. -/
theorem HybridRelayNetwork.positive_iff (net : HybridRelayNetwork) :
    net.Positive ↔ net.rf.Positive ∧ net.thz.Positive ∧ 0 ≤ net.rSD ∧
      0 < net.rC ∧ 0 < net.yTh := by rfl

/-! ### Channel path-loss constants, SNR, rates, and small-scale fading laws -/

/-- RF free-space path-loss constant $\gamma_{\mathrm{RF}} = (c / (4\pi \nu_{\mathrm{RF}}))^2$. -/
def RFParams.gamma (p : RFParams) : ℝ :=
  (speedOfLight / (4 * π * p.freq)) ^ 2

/-- Unfolding lemma for `RFParams.gamma`. -/
theorem RFParams.gamma_def (p : RFParams) :
    p.gamma = (speedOfLight / (4 * π * p.freq)) ^ 2 := by rfl

/-- THz free-space path-loss constant
$\gamma_{\mathrm{THz}} = (c / (4\pi \nu_{\mathrm{THz}}))^2$. -/
def THzParams.gamma (p : THzParams) : ℝ :=
  (speedOfLight / (4 * π * p.freq)) ^ 2

/-- Unfolding lemma for `THzParams.gamma`. -/
theorem THzParams.gamma_def (p : THzParams) :
    p.gamma = (speedOfLight / (4 * π * p.freq)) ^ 2 := by rfl

/-- Instantaneous RF link SNR at distance $r > 0$ with small-scale fading gain $x$:
$\mathrm{SNR}_{\mathrm{RF}}(r, x) = \varepsilon_{\mathrm{RF}} G_{\mathrm{RF}} \gamma_{\mathrm{RF}}
r^{-\beta_{\mathrm{RF}}} x / \sigma_{\mathrm{RF}}^2$. -/
def RFParams.snr (p : RFParams) (r x : ℝ) : ℝ :=
  p.eps * p.gain * p.gamma * r ^ (-p.beta) * x / p.noise

/-- Unfolding lemma for `RFParams.snr`. -/
theorem RFParams.snr_def (p : RFParams) (r x : ℝ) :
    p.snr r x = p.eps * p.gain * p.gamma * r ^ (-p.beta) * x / p.noise := by rfl

/-- Unit-fading (nominal) RF SNR at distance $r > 0$. -/
def RFParams.nominalSnr (p : RFParams) (r : ℝ) : ℝ :=
  p.snr r 1

/-- Unfolding lemma for `RFParams.nominalSnr`. -/
theorem RFParams.nominalSnr_def (p : RFParams) (r : ℝ) :
    p.nominalSnr r = p.snr r 1 := by rfl

/-- Instantaneous THz link SNR at distance $r > 0$ with small-scale fading gain $x$:
$\mathrm{SNR}_{\mathrm{THz}}(r, x) = \varepsilon_{\mathrm{THz}} G_{\mathrm{THz}}
\gamma_{\mathrm{THz}} \exp(-\beta_{\mathrm{THz}} r) x / (\sigma_{\mathrm{THz}}^2 r^2)$. -/
def THzParams.snr (p : THzParams) (r x : ℝ) : ℝ :=
  p.eps * p.gain * p.gamma * Real.exp (-p.beta * r) * x / (p.noise * r ^ 2)

/-- Unfolding lemma for `THzParams.snr`. -/
theorem THzParams.snr_def (p : THzParams) (r x : ℝ) :
    p.snr r x = p.eps * p.gain * p.gamma * Real.exp (-p.beta * r) * x / (p.noise * r ^ 2) := by
  rfl

/-- Unit-fading (nominal) THz SNR at distance $r > 0$. -/
def THzParams.nominalSnr (p : THzParams) (r : ℝ) : ℝ :=
  p.snr r 1

/-- Unfolding lemma for `THzParams.nominalSnr`. -/
theorem THzParams.nominalSnr_def (p : THzParams) (r : ℝ) :
    p.nominalSnr r = p.snr r 1 := by rfl

/-- Dual-hop achievable rate $y_{Q,X} = \frac{B_Q}{2}\log_2(1 + \mathrm{SNR}_{Q,X})$. -/
def rateOfSnr (B snr : ℝ) : ℝ :=
  (B / 2) * Real.logb 2 (1 + snr)

/-- Unfolding lemma for `rateOfSnr`. -/
theorem rateOfSnr_def (B snr : ℝ) :
    rateOfSnr B snr = (B / 2) * Real.logb 2 (1 + snr) := by rfl

/-- SNR decoding threshold $\tau_Q = 2^{2 y_{th} / B_Q} - 1$ corresponding to desired rate
$y_{th}$. -/
def rateThreshold (B yTh : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * yTh / B) - 1

/-- Unfolding lemma for `rateThreshold`. -/
theorem rateThreshold_def (B yTh : ℝ) :
    rateThreshold B yTh = (2 : ℝ) ^ (2 * yTh / B) - 1 := by rfl

/-- Unit-mean exponential probability measure modeling RF small-scale fading
$\mathcal{X}_{\mathrm{RF}}$. -/
def rfFadingMeasure : Measure ℝ :=
  ProbabilityTheory.expMeasure 1

/-- Unfolding lemma for `rfFadingMeasure`. -/
theorem rfFadingMeasure_def : rfFadingMeasure = ProbabilityTheory.expMeasure 1 := by rfl

/-- $\alpha$-$\mu$ small-scale fading measure $\mathcal{X}_{\mathrm{THz}}$, realized as the
pushforward of `gammaMeasure mu mu` under $y \mapsto y^{2/\alpha}$. -/
def thzFadingMeasure (alpha mu : ℝ) : Measure ℝ :=
  (ProbabilityTheory.gammaMeasure mu mu).map (fun y ↦ y ^ (2 / alpha))

/-- Unfolding lemma for `thzFadingMeasure`. -/
theorem thzFadingMeasure_def (alpha mu : ℝ) :
    thzFadingMeasure alpha mu =
      (ProbabilityTheory.gammaMeasure mu mu).map (fun y ↦ y ^ (2 / alpha)) := by
  rfl

/-! ### Thinned densities, distance distributions, and association thresholds -/

/-- Effective RF spatial density $\widehat{\lambda}_{\mathrm{RF}}(x)$ of reliable relays at
$x \in \mathbb{R}^2$. -/
def rfThinnedDensity (net : HybridRelayNetwork) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  net.rf.density *
    Real.exp (-rateThreshold net.rf.bw net.yTh * net.rf.noise *
      (dist x (sourceLoc net.rSD)) ^ net.rf.beta / (net.rf.eps * net.rf.gain * net.rf.gamma))

/-- Unfolding lemma for `rfThinnedDensity`. -/
theorem rfThinnedDensity_def (net : HybridRelayNetwork) (x : EuclideanSpace ℝ (Fin 2)) :
    rfThinnedDensity net x = net.rf.density *
      Real.exp (-rateThreshold net.rf.bw net.yTh * net.rf.noise *
        (dist x (sourceLoc net.rSD)) ^ net.rf.beta /
          (net.rf.eps * net.rf.gain * net.rf.gamma)) := by
  rfl

/-- Effective RF spatial density in polar coordinates $(\rho, \theta)$ centered at $D$. -/
def rfThinnedDensityPolar (net : HybridRelayNetwork) (ρ θ : ℝ) : ℝ :=
  net.rf.density *
    Real.exp (-rateThreshold net.rf.bw net.yTh * net.rf.noise *
      (distSqPolar net.rSD ρ θ) ^ (net.rf.beta / 2) / (net.rf.eps * net.rf.gain * net.rf.gamma))

/-- Unfolding lemma for `rfThinnedDensityPolar`. -/
theorem rfThinnedDensityPolar_def (net : HybridRelayNetwork) (ρ θ : ℝ) :
    rfThinnedDensityPolar net ρ θ = net.rf.density *
      Real.exp (-rateThreshold net.rf.bw net.yTh * net.rf.noise *
        (distSqPolar net.rSD ρ θ) ^ (net.rf.beta / 2) /
          (net.rf.eps * net.rf.gain * net.rf.gamma)) := by
  rfl

/-- Effective THz spatial density $\widehat{\lambda}_{\mathrm{THz}}(x)$ of reliable relays at
$x \in \mathbb{R}^2$. -/
def thzThinnedDensity (net : HybridRelayNetwork) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  net.thz.density *
    Real.regularizedUpperGamma net.thz.mu
      (net.thz.mu * (rateThreshold net.thz.bw net.yTh * (dist x (sourceLoc net.rSD)) ^ 2 *
        Real.exp (net.thz.beta * dist x (sourceLoc net.rSD)) * net.thz.noise /
          (net.thz.eps * net.thz.gain * net.thz.gamma)) ^ (net.thz.alpha / 2))

/-- Unfolding lemma for `thzThinnedDensity`. -/
theorem thzThinnedDensity_def (net : HybridRelayNetwork) (x : EuclideanSpace ℝ (Fin 2)) :
    thzThinnedDensity net x = net.thz.density *
      Real.regularizedUpperGamma net.thz.mu
        (net.thz.mu * (rateThreshold net.thz.bw net.yTh * (dist x (sourceLoc net.rSD)) ^ 2 *
          Real.exp (net.thz.beta * dist x (sourceLoc net.rSD)) * net.thz.noise /
            (net.thz.eps * net.thz.gain * net.thz.gamma)) ^ (net.thz.alpha / 2)) := by
  rfl

/-- Effective THz spatial density in polar coordinates $(\rho, \theta)$ centered at $D$. -/
def thzThinnedDensityPolar (net : HybridRelayNetwork) (ρ θ : ℝ) : ℝ :=
  net.thz.density *
    Real.regularizedUpperGamma net.thz.mu
      (net.thz.mu * (rateThreshold net.thz.bw net.yTh * distSqPolar net.rSD ρ θ *
        net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma *
          Real.exp (-net.thz.beta * Real.sqrt (distSqPolar net.rSD ρ θ)))) ^ (net.thz.alpha / 2))

/-- Unfolding lemma for `thzThinnedDensityPolar`. -/
theorem thzThinnedDensityPolar_def (net : HybridRelayNetwork) (ρ θ : ℝ) :
    thzThinnedDensityPolar net ρ θ = net.thz.density *
      Real.regularizedUpperGamma net.thz.mu
        (net.thz.mu * (rateThreshold net.thz.bw net.yTh * distSqPolar net.rSD ρ θ *
          net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma *
            Real.exp (-net.thz.beta * Real.sqrt (distSqPolar net.rSD ρ θ)))) ^
              (net.thz.alpha / 2)) := by
  rfl

/-- Expected number $\Lambda_{\mathrm{RF}}(r)$ of reliable RF relays inside
$\mathcal{C}(x_D, r)$. -/
def rfMeanCount (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net ρ θ * ρ

/-- Unfolding lemma for `rfMeanCount`. -/
theorem rfMeanCount_def (net : HybridRelayNetwork) (r : ℝ) :
    rfMeanCount net r =
      ∫ ρ in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net ρ θ * ρ := by
  rfl

/-- Expected number $\Lambda_{\mathrm{THz}}(r)$ of reliable THz relays inside
$\mathcal{C}(x_D, r)$. -/
def thzMeanCount (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensityPolar net ρ θ * ρ

/-- Unfolding lemma for `thzMeanCount`. -/
theorem thzMeanCount_def (net : HybridRelayNetwork) (r : ℝ) :
    thzMeanCount net r =
      ∫ ρ in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensityPolar net ρ θ * ρ := by
  rfl

/-- CCDF $\overline{F}_{R_D, \mathrm{RF}}(r)$ of the distance from $D$ to the nearest reliable
RF relay. -/
def rfDistCCDF (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  Real.exp (-rfMeanCount net r)

/-- Unfolding lemma for `rfDistCCDF`. -/
theorem rfDistCCDF_def (net : HybridRelayNetwork) (r : ℝ) :
    rfDistCCDF net r = Real.exp (-rfMeanCount net r) := by rfl

/-- PDF
$f_{R_D, \mathrm{RF}}(r) = -\frac{\mathrm{d}}{\mathrm{d}r} \overline{F}_{R_D, \mathrm{RF}}(r)$
of the distance from $D$ to the nearest reliable RF relay (using the evaluation radius `r` in the
outer angular integral). -/
def rfDistPDF (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  r * (∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net r θ) * rfDistCCDF net r

/-- Unfolding lemma for `rfDistPDF`. -/
theorem rfDistPDF_def (net : HybridRelayNetwork) (r : ℝ) :
    rfDistPDF net r =
      r * (∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net r θ) * rfDistCCDF net r := by
  rfl

/-- CCDF $\overline{F}_{R_D, \mathrm{THz}}(r)$ of the distance from $D$ to the nearest reliable
THz relay. -/
def thzDistCCDF (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  Real.exp (-thzMeanCount net r)

/-- Unfolding lemma for `thzDistCCDF`. -/
theorem thzDistCCDF_def (net : HybridRelayNetwork) (r : ℝ) :
    thzDistCCDF net r = Real.exp (-thzMeanCount net r) := by rfl

/-- PDF
$f_{R_D, \mathrm{THz}}(r) = -\frac{\mathrm{d}}{\mathrm{d}r}\overline{F}_{R_D, \mathrm{THz}}(r)$
of the distance from $D$ to the nearest reliable THz relay. -/
def thzDistPDF (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  r * (∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensityPolar net r θ) * thzDistCCDF net r

/-- Unfolding lemma for `thzDistPDF`. -/
theorem thzDistPDF_def (net : HybridRelayNetwork) (r : ℝ) :
    thzDistPDF net r =
      r * (∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensityPolar net r θ) * thzDistCCDF net r := by
  rfl

/-- Crossover THz distance $R_{\mathrm{R2T}}(r)$ equating the unit-fading nominal rates of an RF
relay at distance $r > 0$ and a THz relay at distance $R_{\mathrm{R2T}}(r)$. -/
def rR2T (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  (2 / net.thz.beta) * Real.lambertW ((net.thz.beta / 2) *
    (((1 + net.rf.eps * net.rf.gain * net.rf.gamma / (r ^ net.rf.beta * net.rf.noise)) ^
      (net.rf.bw / net.thz.bw) - 1) *
      (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma))) ^ (-(1 / 2 : ℝ)))

/-- Unfolding lemma for `rR2T`. -/
theorem rR2T_def (net : HybridRelayNetwork) (r : ℝ) :
    rR2T net r = (2 / net.thz.beta) * Real.lambertW ((net.thz.beta / 2) *
      (((1 + net.rf.eps * net.rf.gain * net.rf.gamma / (r ^ net.rf.beta * net.rf.noise)) ^
        (net.rf.bw / net.thz.bw) - 1) *
        (net.thz.noise / (net.thz.eps * net.thz.gain * net.thz.gamma))) ^ (-(1 / 2 : ℝ))) := by
  rfl

/-- Crossover RF distance $R_{\mathrm{T2R}}(r)$ equating the unit-fading nominal rates of a THz
relay at distance $r > 0$ and an RF relay at distance $R_{\mathrm{T2R}}(r)$. -/
def rT2R (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  (((1 + net.thz.eps * net.thz.gain * net.thz.gamma /
    (r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise)) ^ (net.thz.bw / net.rf.bw) - 1) *
      (net.rf.noise / (net.rf.eps * net.rf.gain * net.rf.gamma))) ^ (-(1 / net.rf.beta))

/-- Unfolding lemma for `rT2R`. -/
theorem rT2R_def (net : HybridRelayNetwork) (r : ℝ) :
    rT2R net r = (((1 + net.thz.eps * net.thz.gain * net.thz.gamma /
      (r ^ 2 * Real.exp (net.thz.beta * r) * net.thz.noise)) ^ (net.thz.bw / net.rf.bw) - 1) *
        (net.rf.noise / (net.rf.eps * net.rf.gain * net.rf.gamma))) ^ (-(1 / net.rf.beta)) := by
  rfl

/-- Whole-plane RF association probability $P_{\mathrm{RF}}^A(r)$ given nearest reliable RF relay
distance $r > 0$. -/
def rfAssocProb (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  1 - ∫ ρ in (0 : ℝ)..(rR2T net r), thzDistPDF net ρ

/-- Unfolding lemma for `rfAssocProb`. -/
theorem rfAssocProb_def (net : HybridRelayNetwork) (r : ℝ) :
    rfAssocProb net r = 1 - ∫ ρ in (0 : ℝ)..(rR2T net r), thzDistPDF net ρ := by rfl

/-- Finite-disc RF association probability $P_{\mathrm{RF},\mathrm{disc}}^A(r)$ on
$\mathcal{C}(x_D, R_C)$, clipping the upper limit at $R_C$. -/
def rfAssocProbDisc (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  1 - ∫ ρ in (0 : ℝ)..(min (rR2T net r) net.rC), thzDistPDF net ρ

/-- Unfolding lemma for `rfAssocProbDisc`. -/
theorem rfAssocProbDisc_def (net : HybridRelayNetwork) (r : ℝ) :
    rfAssocProbDisc net r =
      1 - ∫ ρ in (0 : ℝ)..(min (rR2T net r) net.rC), thzDistPDF net ρ := by
  rfl

/-- Whole-plane THz association probability $P_{\mathrm{THz}}^A(r)$ given nearest reliable THz relay
distance $r > 0$. -/
def thzAssocProb (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  1 - ∫ ρ in (0 : ℝ)..(rT2R net r), rfDistPDF net ρ

/-- Unfolding lemma for `thzAssocProb`. -/
theorem thzAssocProb_def (net : HybridRelayNetwork) (r : ℝ) :
    thzAssocProb net r = 1 - ∫ ρ in (0 : ℝ)..(rT2R net r), rfDistPDF net ρ := by rfl

/-- Finite-disc THz association probability $P_{\mathrm{THz},\mathrm{disc}}^A(r)$ on
$\mathcal{C}(x_D, R_C)$, clipping the upper limit at $R_C$. -/
def thzAssocProbDisc (net : HybridRelayNetwork) (r : ℝ) : ℝ :=
  1 - ∫ ρ in (0 : ℝ)..(min (rT2R net r) net.rC), rfDistPDF net ρ

/-- Unfolding lemma for `thzAssocProbDisc`. -/
theorem thzAssocProbDisc_def (net : HybridRelayNetwork) (r : ℝ) :
    thzAssocProbDisc net r =
      1 - ∫ ρ in (0 : ℝ)..(min (rT2R net r) net.rC), rfDistPDF net ρ := by
  rfl

/-- Relay-to-$D$ RF link success probability
$\mathbb{P}[\mathrm{SNR}_{\mathrm{RF},D} > \tau_{\mathrm{RF}} \mid R_{\mathrm{RF},D} = \rho]$. -/
def rfLinkSuccessProb (net : HybridRelayNetwork) (ρ : ℝ) : ℝ :=
  Real.exp (-rateThreshold net.rf.bw net.yTh * ρ ^ net.rf.beta * net.rf.noise /
    (net.rf.eps * net.rf.gain * net.rf.gamma))

/-- Unfolding lemma for `rfLinkSuccessProb`. -/
theorem rfLinkSuccessProb_def (net : HybridRelayNetwork) (ρ : ℝ) :
    rfLinkSuccessProb net ρ = Real.exp (-rateThreshold net.rf.bw net.yTh * ρ ^ net.rf.beta *
      net.rf.noise / (net.rf.eps * net.rf.gain * net.rf.gamma)) := by rfl

/-- Relay-to-$D$ THz link success probability
$\mathbb{P}[\mathrm{SNR}_{\mathrm{THz},D} > \tau_{\mathrm{THz}} \mid
R_{\mathrm{THz},D} = \rho]$. -/
def thzLinkSuccessProb (net : HybridRelayNetwork) (ρ : ℝ) : ℝ :=
  Real.regularizedUpperGamma net.thz.mu (net.thz.mu * (rateThreshold net.thz.bw net.yTh *
    ρ ^ 2 * net.thz.noise /
      (net.thz.eps * net.thz.gain * net.thz.gamma * Real.exp (-net.thz.beta * ρ))) ^
        (net.thz.alpha / 2))

/-- Unfolding lemma for `thzLinkSuccessProb`. -/
theorem thzLinkSuccessProb_def (net : HybridRelayNetwork) (ρ : ℝ) :
    thzLinkSuccessProb net ρ = Real.regularizedUpperGamma net.thz.mu
      (net.thz.mu * (rateThreshold net.thz.bw net.yTh * ρ ^ 2 * net.thz.noise /
        (net.thz.eps * net.thz.gain * net.thz.gamma * Real.exp (-net.thz.beta * ρ))) ^
          (net.thz.alpha / 2)) := by rfl

/-- Exact whole-plane HRS coverage probability $P^C_{\mathbb{R}^2}$. -/
def hrsCoverageWholePlane (net : HybridRelayNetwork) : ℝ :=
  (∫ ρ in Ioi (0 : ℝ), rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ) +
    (∫ ρ in Ioi (0 : ℝ), thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ)

/-- Unfolding lemma for `hrsCoverageWholePlane`. -/
theorem hrsCoverageWholePlane_def (net : HybridRelayNetwork) :
    hrsCoverageWholePlane net =
      (∫ ρ in Ioi (0 : ℝ), rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ) +
        (∫ ρ in Ioi (0 : ℝ), thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ) := by
  rfl

/-- Disc-truncated whole-plane HRS integral over $[0, R_C]$ matching Eq. (21) literally. -/
def hrsCoverageTruncated (net : HybridRelayNetwork) : ℝ :=
  (∫ ρ in (0 : ℝ)..net.rC, rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ) +
    (∫ ρ in (0 : ℝ)..net.rC, thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ)

/-- Unfolding lemma for `hrsCoverageTruncated`. -/
theorem hrsCoverageTruncated_def (net : HybridRelayNetwork) :
    hrsCoverageTruncated net =
      (∫ ρ in (0 : ℝ)..net.rC, rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ) +
        (∫ ρ in (0 : ℝ)..net.rC,
          thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ) := by
  rfl

/-- Exact HRS coverage probability for the finite-disc network model on $\mathcal{C}(x_D, R_C)$. -/
def hrsCoverageDisc (net : HybridRelayNetwork) : ℝ :=
  (∫ ρ in (0 : ℝ)..net.rC, rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProbDisc net ρ) +
    (∫ ρ in (0 : ℝ)..net.rC, thzDistPDF net ρ * thzAssocProbDisc net ρ * thzLinkSuccessProb net ρ)

/-- Unfolding lemma for `hrsCoverageDisc`. -/
theorem hrsCoverageDisc_def (net : HybridRelayNetwork) :
    hrsCoverageDisc net =
      (∫ ρ in (0 : ℝ)..net.rC, rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProbDisc net ρ) +
        (∫ ρ in (0 : ℝ)..net.rC,
          thzDistPDF net ρ * thzAssocProbDisc net ρ * thzLinkSuccessProb net ρ) := by
  rfl

/-! ### Marked Poisson point processes and stochastic-geometry HRS events -/

/-- Marked RF Poisson intensity measure on spatial region `S ⊆ ℝ²` with independent $S$-to-relay
and relay-to-$D$ exponential fading marks. -/
def rfMarkedIntensityOn (net : HybridRelayNetwork) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  ((ENNReal.ofReal net.rf.density • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict S).prod
    (rfFadingMeasure.prod rfFadingMeasure)

/-- Unfolding lemma for `rfMarkedIntensityOn`. -/
theorem rfMarkedIntensityOn_def (net : HybridRelayNetwork)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    rfMarkedIntensityOn net S =
      ((ENNReal.ofReal net.rf.density •
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict S).prod
        (rfFadingMeasure.prod rfFadingMeasure) := by rfl

/-- Marked THz Poisson intensity measure on spatial region `S ⊆ ℝ²` with independent $S$-to-relay
and relay-to-$D$ $\alpha$-$\mu$ fading marks. -/
def thzMarkedIntensityOn (net : HybridRelayNetwork) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  ((ENNReal.ofReal net.thz.density • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict S).prod
    ((thzFadingMeasure net.thz.alpha net.thz.mu).prod (thzFadingMeasure net.thz.alpha net.thz.mu))

/-- Unfolding lemma for `thzMarkedIntensityOn`. -/
theorem thzMarkedIntensityOn_def (net : HybridRelayNetwork)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    thzMarkedIntensityOn net S =
      ((ENNReal.ofReal net.thz.density •
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict S).prod
        ((thzFadingMeasure net.thz.alpha net.thz.mu).prod
          (thzFadingMeasure net.thz.alpha net.thz.mu)) := by rfl

/-- Spatial acceptance region for RF relays able to decode $S$'s signal above
$\tau_{\mathrm{RF}}$. -/
def rfAcceptSet (net : HybridRelayNetwork) : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  {p | p.1 ≠ sourceLoc net.rSD ∧
    rateThreshold net.rf.bw net.yTh < net.rf.snr (dist p.1 (sourceLoc net.rSD)) p.2.1}

/-- Unfolding lemma for `rfAcceptSet`. -/
theorem rfAcceptSet_def (net : HybridRelayNetwork) :
    rfAcceptSet net = {p | p.1 ≠ sourceLoc net.rSD ∧
      rateThreshold net.rf.bw net.yTh < net.rf.snr (dist p.1 (sourceLoc net.rSD)) p.2.1} := by
  rfl

/-- Spatial acceptance region for THz relays able to decode $S$'s signal above
$\tau_{\mathrm{THz}}$. -/
def thzAcceptSet (net : HybridRelayNetwork) : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  {p | p.1 ≠ sourceLoc net.rSD ∧
    rateThreshold net.thz.bw net.yTh < net.thz.snr (dist p.1 (sourceLoc net.rSD)) p.2.1}

/-- Unfolding lemma for `thzAcceptSet`. -/
theorem thzAcceptSet_def (net : HybridRelayNetwork) :
    thzAcceptSet net = {p | p.1 ≠ sourceLoc net.rSD ∧
      rateThreshold net.thz.bw net.yTh < net.thz.snr (dist p.1 (sourceLoc net.rSD)) p.2.1} := by
  rfl

/-- Thinned marked RF process retaining reliable relays $(x, \mathcal{X}_{\mathrm{RF}, D})$. -/
def rfReliableMarked (net : HybridRelayNetwork)
    (m : Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (m.restrict (rfAcceptSet net)).map (fun p ↦ (p.1, p.2.2))

/-- Unfolding lemma for `rfReliableMarked`. -/
theorem rfReliableMarked_def (net : HybridRelayNetwork)
    (m : Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    rfReliableMarked net m = (m.restrict (rfAcceptSet net)).map (fun p ↦ (p.1, p.2.2)) := by rfl

/-- Thinned marked THz process retaining reliable relays $(x, \mathcal{X}_{\mathrm{THz}, D})$. -/
def thzReliableMarked (net : HybridRelayNetwork)
    (m : Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (m.restrict (thzAcceptSet net)).map (fun p ↦ (p.1, p.2.2))

/-- Unfolding lemma for `thzReliableMarked`. -/
theorem thzReliableMarked_def (net : HybridRelayNetwork)
    (m : Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    thzReliableMarked net m = (m.restrict (thzAcceptSet net)).map (fun p ↦ (p.1, p.2.2)) := by rfl

/-- Spatial locations $\widetilde{\Phi}_Q$ of reliable relays projected onto $\mathbb{R}^2$. -/
def reliableLocations (n : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  n.map Prod.fst

/-- Unfolding lemma for `reliableLocations`. -/
theorem reliableLocations_def (n : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    reliableLocations n = n.map Prod.fst := by rfl

/-- Extended distance $R_{D, Q} \in [0, \infty]$ from $D$ to the nearest reliable relay in
$\Phi$. -/
def nearestRelayDist (Φ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ edist x 0) '' Φ.support)

/-- Unfolding lemma for `nearestRelayDist`. -/
theorem nearestRelayDist_def (Φ : Measure (EuclideanSpace ℝ (Fin 2))) :
    nearestRelayDist Φ = sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ edist x 0) '' Φ.support) := by
  rfl

/-- Event that the RF branch is selected by HRS (nearest reliable RF relay at $(x, z)$ gives
strictly higher nominal rate than the nearest reliable THz relay) and achieves
$\mathrm{SNR}_{\mathrm{RF}, D} > \tau_{\mathrm{RF}}$ (optionally requiring $x \in A$). -/
def hrsRFCoveredOn (net : HybridRelayNetwork) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (nRF nTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) : Prop :=
  ∃ p : EuclideanSpace ℝ (Fin 2) × ℝ,
    nRF.restrict (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) = Measure.dirac p ∧
      0 < ‖p.1‖ ∧ p.1 ∈ A ∧
      ENNReal.ofReal (rR2T net ‖p.1‖) < nearestRelayDist (reliableLocations nTHz) ∧
      rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2

/-- Unfolding lemma for `hrsRFCoveredOn`. -/
theorem hrsRFCoveredOn_def (net : HybridRelayNetwork) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (nRF nTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    hrsRFCoveredOn net A nRF nTHz ↔
      ∃ p : EuclideanSpace ℝ (Fin 2) × ℝ,
        nRF.restrict (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) = Measure.dirac p ∧
          0 < ‖p.1‖ ∧ p.1 ∈ A ∧
          ENNReal.ofReal (rR2T net ‖p.1‖) < nearestRelayDist (reliableLocations nTHz) ∧
          rateThreshold net.rf.bw net.yTh < net.rf.snr ‖p.1‖ p.2 := by
  rfl

/-- Event that the THz branch is selected by HRS (nearest reliable THz relay at $(x, z)$ gives
strictly higher nominal rate than the nearest reliable RF relay) and achieves
$\mathrm{SNR}_{\mathrm{THz}, D} > \tau_{\mathrm{THz}}$ (optionally requiring $x \in A$). -/
def hrsTHzCoveredOn (net : HybridRelayNetwork) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (nRF nTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) : Prop :=
  ∃ p : EuclideanSpace ℝ (Fin 2) × ℝ,
    nTHz.restrict (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) = Measure.dirac p ∧
      0 < ‖p.1‖ ∧ p.1 ∈ A ∧
      ENNReal.ofReal (rT2R net ‖p.1‖) < nearestRelayDist (reliableLocations nRF) ∧
      rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2

/-- Unfolding lemma for `hrsTHzCoveredOn`. -/
theorem hrsTHzCoveredOn_def (net : HybridRelayNetwork) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (nRF nTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    hrsTHzCoveredOn net A nRF nTHz ↔
      ∃ p : EuclideanSpace ℝ (Fin 2) × ℝ,
        nTHz.restrict (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) = Measure.dirac p ∧
          0 < ‖p.1‖ ∧ p.1 ∈ A ∧
          ENNReal.ofReal (rT2R net ‖p.1‖) < nearestRelayDist (reliableLocations nRF) ∧
          rateThreshold net.thz.bw net.yTh < net.thz.snr ‖p.1‖ p.2 := by
  rfl

/-- Overall HRS coverage event (restricted to relays in $A \subseteq \mathbb{R}^2$): either the
selected RF relay or the selected THz relay succeeds at $D$. -/
def hrsCoverageEventOn (net : HybridRelayNetwork) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (nRF nTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) : Prop :=
  hrsRFCoveredOn net A nRF nTHz ∨ hrsTHzCoveredOn net A nRF nTHz

/-- Unfolding lemma for `hrsCoverageEventOn`. -/
theorem hrsCoverageEventOn_def (net : HybridRelayNetwork) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (nRF nTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    hrsCoverageEventOn net A nRF nTHz ↔
      hrsRFCoveredOn net A nRF nTHz ∨ hrsTHzCoveredOn net A nRF nTHz := by
  rfl

/-- Whole-plane HRS coverage event ($A = \mathrm{univ}$). -/
def hrsCoverageEvent (net : HybridRelayNetwork)
    (nRF nTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) : Prop :=
  hrsCoverageEventOn net Set.univ nRF nTHz

/-- Unfolding lemma for `hrsCoverageEvent`. -/
theorem hrsCoverageEvent_def (net : HybridRelayNetwork)
    (nRF nTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    hrsCoverageEvent net nRF nTHz ↔ hrsCoverageEventOn net Set.univ nRF nTHz := by
  rfl

end Papers.arxiv_2303_10021
