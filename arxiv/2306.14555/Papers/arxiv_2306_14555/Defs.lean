module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application and analysis
   of MUSIC algorithm for anomaly detection in microwave imaging without a switching device",
   arXiv:2306.14555, https://arxiv.org/abs/2306.14555, DOI:
   https://doi.org/10.1016/j.ymssp.2025.113705. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Oscillatory
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian

/-!
# Core Definitions for Non-Switching Microwave Imaging MUSIC Algorithm

Canonical carrier types, electromagnetic background and anomaly parameters, 2D incident fields,
Born-approximated scattering matrices, noise-subspace projection operators, test vectors, MUSIC
imaging functions, and far-field plane-wave Bessel series structures for single- and multi-anomaly
bistatic microwave imaging without a switching device.

## Main declarations

* `Papers.arxiv_2306_14555.BackgroundMedium`,
  `Papers.arxiv_2306_14555.BackgroundMedium.IsPhysical`,
  `Papers.arxiv_2306_14555.BackgroundMedium.IsLossless`,
  `Papers.arxiv_2306_14555.BackgroundMedium.angularFreq`,
  `Papers.arxiv_2306_14555.BackgroundMedium.wavenumber`,
  `Papers.arxiv_2306_14555.BackgroundMedium.wavelength`:
  homogeneous background medium, operating angular frequency, complex wavenumber `k`, and
  wavelength `λ`.
* `Papers.arxiv_2306_14555.CircularAnomaly`,
  `Papers.arxiv_2306_14555.CircularAnomaly.IsPhysical`,
  `Papers.arxiv_2306_14555.CircularAnomaly.IsSmall`,
  `Papers.arxiv_2306_14555.CircularAnomaly.contrastConst`,
  `Papers.arxiv_2306_14555.CircularAnomaly.contrastAt`: circular penetrable anomaly
  `Σ = closedBall r_★ α`, complex contrast `𝒪(r)`, and small-anomaly regime.
* `Papers.arxiv_2306_14555.BistaticArray`,
  `Papers.arxiv_2306_14555.BistaticArray.AreDisjoint`,
  `Papers.arxiv_2306_14555.BistaticArray.OnCircle`: non-switching bistatic receiver/transmitter
  antenna arrays `A` and `B`.
* `Papers.arxiv_2306_14555.AnomalyCluster`: finite collection of multiple anomalies.
* `Papers.arxiv_2306_14555.incidentField`, `Papers.arxiv_2306_14555.scatteringParameter`,
  `Papers.arxiv_2306_14555.bornFactor`, `Papers.arxiv_2306_14555.bornScatteringMatrix`:
  2D outgoing Hankel Green's function `(i / 4) H_0^{(2)}(k ‖x - y‖)`, S-parameter integral, and
  Born rank-one scattering matrix `K`.
* `Papers.arxiv_2306_14555.rxFieldVec`, `Papers.arxiv_2306_14555.txFieldVec`,
  `Papers.arxiv_2306_14555.txFieldConjVec`, `Papers.arxiv_2306_14555.rxTestVec`,
  `Papers.arxiv_2306_14555.txTestVec`, `Papers.arxiv_2306_14555.noiseProjLeft`,
  `Papers.arxiv_2306_14555.noiseProjRight`, `Papers.arxiv_2306_14555.rxMusicIndicator`,
  `Papers.arxiv_2306_14555.txMusicIndicator`, `Papers.arxiv_2306_14555.musicIndicator`:
  unit test vectors, orthogonal noise-subspace projectors `F_noise` and `G_noise`, and MUSIC
  imaging functions.
* `Papers.arxiv_2306_14555.unitCircleVec`, `Papers.arxiv_2306_14555.farFieldRxVec`,
  `Papers.arxiv_2306_14555.farFieldTxConjVec`, `Papers.arxiv_2306_14555.farFieldMatrix`,
  `Papers.arxiv_2306_14555.besselErrorRx`, `Papers.arxiv_2306_14555.besselErrorTx`,
  `Papers.arxiv_2306_14555.imagingFuncRx`, `Papers.arxiv_2306_14555.imagingFuncTx`,
  `Papers.arxiv_2306_14555.imagingFunc`: plane-wave far-field operators and Bessel series
  expansions.

## Source correspondence

* `MUSIC_Switching.tex`:
  Equations `\eqref{Sparameter}`, `\eqref{ScatteringMatrix}`, `\eqref{Sparameter1}`,
  `\eqref{SmallAnomaly}`, `\eqref{ScatteringParameter}`, `\eqref{StructureMatrix}`, `\eqref{SVD}`,
  `\eqref{TestVector}`, `\eqref{StructureImagingFunction}`, `\eqref{AsymptoticField}`,
  `\eqref{ProjectionF}`, and `\eqref{ProjectionG}`.

## Formalization Notes

* `\eqref{TestVector}` prints the normalization of `f(r)` with `∑_m |E(b_m, r)|^2` instead of
  `∑_n |E(a_n, r)|^2`, and prints the normalization of `g(r)` with free index `m` inside
  `∑_{n=1}^N |conj E(b_m, r)|^2` instead of `∑_{m=1}^M |E(b_m, r)|^2`. The primary definitions
  `rxTestVec` and `txTestVec` use the unit-norm normalization, while `printedRxTestVec` and
  `printedTxTestVec` capture the printed forms verbatim for counterexample verification.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric
open scoped InnerProductSpace Real RealInnerProductSpace

namespace Papers.arxiv_2306_14555

/-! ### Physical constants and homogeneous background medium -/

/-- Vacuum permittivity `ε_0 = 8.854 × 10⁻¹²` (F/m). -/
def vacuumPermittivity : ℝ := 8.854e-12

/-- Vacuum magnetic permeability `μ_b = 4π × 10⁻⁷` (H/m). -/
def vacuumPermeability : ℝ := 4 * Real.pi * 1e-7

/-- Homogeneous matching-liquid background medium parameters at fixed operating frequency. -/
@[ext]
structure BackgroundMedium where
  /-- Operating frequency `f` (Hz). -/
  freq : ℝ
  /-- Background permittivity `ε_b` (F/m). -/
  epsBg : ℝ
  /-- Background conductivity `σ_b` (S/m). -/
  sigmaBg : ℝ
  /-- Background magnetic permeability `μ_b` (H/m). -/
  muBg : ℝ

/-- Physical positivity and nonnegativity conditions on a background medium. -/
def BackgroundMedium.IsPhysical (bg : BackgroundMedium) : Prop :=
  0 < bg.freq ∧ 0 < bg.epsBg ∧ 0 ≤ bg.sigmaBg ∧ 0 < bg.muBg

/-- A background medium is lossless when its conductivity `σ_b` vanishes. -/
def BackgroundMedium.IsLossless (bg : BackgroundMedium) : Prop :=
  bg.sigmaBg = 0

/-- Angular frequency `ω = 2π f`. -/
def BackgroundMedium.angularFreq (bg : BackgroundMedium) : ℝ :=
  2 * Real.pi * bg.freq

/-- Complex relative background factor `ε_b + i σ_b / ω`. -/
def BackgroundMedium.complexPermittivity (bg : BackgroundMedium) : ℂ :=
  (bg.epsBg : ℂ) + I * ((bg.sigmaBg / bg.angularFreq : ℝ) : ℂ)

/-- Complex background wavenumber `k = ω √(μ_b (ε_b + i σ_b / ω))`. -/
def BackgroundMedium.wavenumber (bg : BackgroundMedium) : ℂ :=
  (bg.angularFreq : ℂ) * ((bg.muBg : ℂ) * bg.complexPermittivity) ^ (2⁻¹ : ℂ)

/-- Lossless real wavenumber `ω √(μ_b ε_b)`. -/
def BackgroundMedium.realWavenumber (bg : BackgroundMedium) : ℝ :=
  bg.angularFreq * Real.sqrt (bg.muBg * bg.epsBg)

/-- Background wavelength `λ = 2π / Re(k)`. -/
def BackgroundMedium.wavelength (bg : BackgroundMedium) : ℝ :=
  2 * Real.pi / bg.wavenumber.re

theorem vacuumPermittivity_def : vacuumPermittivity = 8.854e-12 := rfl

theorem vacuumPermeability_def : vacuumPermeability = 4 * Real.pi * 1e-7 := rfl

@[simp]
theorem vacuumPermittivity_pos : 0 < vacuumPermittivity := by
  rw [vacuumPermittivity_def]; norm_num

@[simp]
theorem vacuumPermeability_pos : 0 < vacuumPermeability := by
  rw [vacuumPermeability_def]; positivity

theorem BackgroundMedium.isPhysical_iff (bg : BackgroundMedium) :
    bg.IsPhysical ↔ 0 < bg.freq ∧ 0 < bg.epsBg ∧ 0 ≤ bg.sigmaBg ∧ 0 < bg.muBg := Iff.rfl

theorem BackgroundMedium.isLossless_iff (bg : BackgroundMedium) :
    bg.IsLossless ↔ bg.sigmaBg = 0 := Iff.rfl

theorem BackgroundMedium.angularFreq_def (bg : BackgroundMedium) :
    bg.angularFreq = 2 * Real.pi * bg.freq := rfl

theorem BackgroundMedium.complexPermittivity_def (bg : BackgroundMedium) :
    bg.complexPermittivity = (bg.epsBg : ℂ) + I * ((bg.sigmaBg / bg.angularFreq : ℝ) : ℂ) := rfl

theorem BackgroundMedium.wavenumber_def (bg : BackgroundMedium) :
    bg.wavenumber = (bg.angularFreq : ℂ) * ((bg.muBg : ℂ) * bg.complexPermittivity) ^ (2⁻¹ : ℂ) :=
  rfl

theorem BackgroundMedium.realWavenumber_def (bg : BackgroundMedium) :
    bg.realWavenumber = bg.angularFreq * Real.sqrt (bg.muBg * bg.epsBg) := rfl

theorem BackgroundMedium.wavelength_def (bg : BackgroundMedium) :
    bg.wavelength = 2 * Real.pi / bg.wavenumber.re := rfl

/-- Angular frequency `ω = 2π f` is strictly positive for physical background media. -/
theorem BackgroundMedium.angularFreq_pos {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    0 < bg.angularFreq := by
  rw [angularFreq_def]
  exact mul_pos (mul_pos two_pos Real.pi_pos) hbg.1

/-- Lossless real wavenumber `ω √(μ_b ε_b)` is strictly positive for physical media. -/
theorem BackgroundMedium.realWavenumber_pos {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    0 < bg.realWavenumber := by
  rw [realWavenumber_def]
  exact mul_pos (bg.angularFreq_pos hbg) (Real.sqrt_pos.mpr (mul_pos hbg.2.2.2 hbg.2.1))

private theorem radicand_re_pos {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    0 < ((bg.muBg : ℂ) * bg.complexPermittivity).re := by
  rw [BackgroundMedium.complexPermittivity_def]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, mul_re, I_re, I_im,
    one_mul, add_zero]
  exact mul_pos hbg.2.2.2 hbg.2.1

private theorem radicand_im_nonneg {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    0 ≤ ((bg.muBg : ℂ) * bg.complexPermittivity).im := by
  rw [BackgroundMedium.complexPermittivity_def]
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_im, mul_im, I_re, I_im, one_mul,
    zero_add, add_zero]
  exact mul_nonneg hbg.2.2.2.le (div_nonneg hbg.2.2.1 (bg.angularFreq_pos hbg).le)

private theorem radicand_im_eq_zero_iff {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    ((bg.muBg : ℂ) * bg.complexPermittivity).im = 0 ↔ bg.IsLossless := by
  rw [BackgroundMedium.complexPermittivity_def, BackgroundMedium.isLossless_iff]
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_im, mul_im, I_re, I_im, one_mul,
    zero_add, add_zero, mul_eq_zero, div_eq_zero_iff]
  have hmu : bg.muBg ≠ 0 := hbg.2.2.2.ne'
  have hom : bg.angularFreq ≠ 0 := (bg.angularFreq_pos hbg).ne'
  tauto

/-- Squaring identity `k² = ω² μ_b (ε_b + i σ_b / ω)` for the complex wavenumber. -/
theorem BackgroundMedium.wavenumber_sq (bg : BackgroundMedium) :
    bg.wavenumber ^ 2 = (bg.angularFreq : ℂ) ^ 2 * ((bg.muBg : ℂ) * bg.complexPermittivity) := by
  rw [wavenumber_def, mul_pow, show (2⁻¹ : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num,
    Complex.cpow_nat_inv_pow _ two_ne_zero]

/-- The real part of the complex wavenumber `k` is strictly positive for physical media. -/
theorem BackgroundMedium.wavenumber_re_pos {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    0 < bg.wavenumber.re := by
  set z : ℂ := (bg.muBg : ℂ) * bg.complexPermittivity
  have hzre : 0 < z.re := radicand_re_pos hbg
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at hzre
  have harg : |z.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzre)
  have hcos : 0 < Real.cos (z.arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos],
      by linarith [(abs_lt.mp harg).2, Real.pi_pos]⟩
  have hcpow : z ^ (2⁻¹ : ℂ) = Complex.exp (2⁻¹ * Complex.log z) := by
    rw [cpow_def_of_ne_zero hzne, mul_comm]
  have hre : (z ^ (2⁻¹ : ℂ)).re = Real.exp (Real.log ‖z‖ / 2) * Real.cos (z.arg / 2) := by
    rw [hcpow, Complex.exp_re]
    have hl : (2⁻¹ * Complex.log z).re = Real.log ‖z‖ / 2 := by
      simp [Complex.log_re, div_eq_inv_mul]
    have hi : (2⁻¹ * Complex.log z).im = z.arg / 2 := by
      simp [Complex.log_im, div_eq_inv_mul]
    rw [hl, hi]
  rw [wavenumber_def]
  change 0 < ((bg.angularFreq : ℂ) * z ^ (2⁻¹ : ℂ)).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
  exact mul_pos (bg.angularFreq_pos hbg) (mul_pos (Real.exp_pos _) hcos)

/-- The complex wavenumber `k` is nonzero for physical background media. -/
theorem BackgroundMedium.wavenumber_ne_zero {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    bg.wavenumber ≠ 0 := fun h ↦ by
  have hre := bg.wavenumber_re_pos hbg
  simp [h] at hre

/-- The imaginary part of the complex wavenumber `k` is nonnegative for physical media. -/
theorem BackgroundMedium.wavenumber_im_nonneg {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    0 ≤ bg.wavenumber.im := by
  set z : ℂ := (bg.muBg : ℂ) * bg.complexPermittivity
  have hzre : 0 < z.re := radicand_re_pos hbg
  have hzim : 0 ≤ z.im := radicand_im_nonneg hbg
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at hzre
  have harg0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hzim
  have harg_lt : z.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hzre)
  have hsin : 0 ≤ Real.sin (z.arg / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg harg0 zero_le_two) (by linarith [Real.pi_pos])
  have him : (z ^ (2⁻¹ : ℂ)).im = Real.exp (Real.log ‖z‖ / 2) * Real.sin (z.arg / 2) := by
    rw [cpow_def_of_ne_zero hzne, mul_comm, Complex.exp_im]
    simp [Complex.log_re, Complex.log_im, div_eq_inv_mul]
  rw [wavenumber_def]
  change 0 ≤ ((bg.angularFreq : ℂ) * z ^ (2⁻¹ : ℂ)).im
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
  exact mul_nonneg (bg.angularFreq_pos hbg).le (mul_nonneg (Real.exp_pos _).le hsin)

theorem BackgroundMedium.wavenumber_im_pos_iff {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    0 < bg.wavenumber.im ↔ 0 < bg.sigmaBg := by
  set z : ℂ := (bg.muBg : ℂ) * bg.complexPermittivity
  have hzre : 0 < z.re := radicand_re_pos hbg
  have hzim : 0 ≤ z.im := radicand_im_nonneg hbg
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at hzre
  have harg0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hzim
  have harg_lt : z.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hzre)
  have him : (z ^ (2⁻¹ : ℂ)).im = Real.exp (Real.log ‖z‖ / 2) * Real.sin (z.arg / 2) := by
    rw [cpow_def_of_ne_zero hzne, mul_comm, Complex.exp_im]
    simp [Complex.log_re, Complex.log_im, div_eq_inv_mul]
  have hpos_iff : 0 < bg.wavenumber.im ↔ 0 < z.im := by
    rw [wavenumber_def]
    change 0 < ((bg.angularFreq : ℂ) * z ^ (2⁻¹ : ℂ)).im ↔ 0 < z.im
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him,
      mul_pos_iff_of_pos_left (bg.angularFreq_pos hbg), mul_pos_iff_of_pos_left (Real.exp_pos _)]
    constructor
    · intro hsin
      have hne0 : z.arg / 2 ≠ 0 := fun h0 ↦ by simp [h0] at hsin
      have harg_pos : 0 < z.arg := lt_of_le_of_ne harg0 fun h0 ↦ hne0 (by linarith)
      by_contra hle
      have hze : z.im = 0 := le_antisymm (not_lt.mp hle) hzim
      have haz : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hzre.le, hze⟩
      linarith
    · intro hzpos
      have harg_pos : 0 < z.arg :=
        lt_of_le_of_ne harg0 fun h0 ↦ hzpos.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
      exact Real.sin_pos_of_pos_of_lt_pi (half_pos harg_pos) (by linarith [Real.pi_pos])
  rw [hpos_iff]
  change 0 < z.im ↔ 0 < bg.sigmaBg
  have him_lt_zero : (0 < z.im) ↔ z.im ≠ 0 := ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne hzim h.symm⟩
  rw [him_lt_zero, ne_eq, radicand_im_eq_zero_iff hbg, BackgroundMedium.isLossless_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne hbg.2.2.1 (Ne.symm h), ne_of_gt⟩

/-- For lossless physical media (`σ_b = 0`), `bg.wavenumber` equals `(bg.realWavenumber : ℂ)`. -/
theorem BackgroundMedium.wavenumber_eq_realWavenumber {bg : BackgroundMedium} (hbg : bg.IsPhysical)
    (hloss : bg.IsLossless) : bg.wavenumber = (bg.realWavenumber : ℂ) := by
  have hsig : bg.sigmaBg = 0 := (bg.isLossless_iff).mp hloss
  have hrad : (bg.muBg : ℂ) * bg.complexPermittivity = ((bg.muBg * bg.epsBg : ℝ) : ℂ) := by
    rw [complexPermittivity_def, hsig]
    simp [Complex.ofReal_mul]
  rw [wavenumber_def, realWavenumber_def, hrad, Complex.ofReal_mul]
  rw [← Complex.ofReal_mul, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (mul_pos hbg.2.2.2 hbg.2.1).le, Real.sqrt_eq_rpow]
  norm_num

@[simp]
theorem BackgroundMedium.wavelength_pos {bg : BackgroundMedium} (hbg : bg.IsPhysical) :
    0 < bg.wavelength := by
  rw [wavelength_def]
  exact div_pos (mul_pos two_pos Real.pi_pos) (bg.wavenumber_re_pos hbg)

/-! ### Circular anomalies, permittivity/conductivity profiles, and multi-anomaly clusters -/

/-- Penetrable circular anomaly `Σ = closedBall r_★ α` with constant permittivity and
conductivity. -/
@[ext]
structure CircularAnomaly where
  /-- Anomaly center `r_★ ∈ ℝ²`. -/
  center : EuclideanSpace ℝ (Fin 2)
  /-- Anomaly radius `α > 0`. -/
  radius : ℝ
  /-- Anomaly permittivity `ε_★`. -/
  eps : ℝ
  /-- Anomaly conductivity `σ_★`. -/
  sigma : ℝ

/-- Geometric and constitutive validity of a circular anomaly. -/
def CircularAnomaly.IsPhysical (anom : CircularAnomaly) : Prop :=
  0 < anom.radius ∧ 0 < anom.eps ∧ 0 ≤ anom.sigma

/-- Closed disk `Σ = {r ∈ ℝ² : dist r r_★ ≤ α}` occupied by the anomaly. -/
def CircularAnomaly.region (anom : CircularAnomaly) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall anom.center anom.radius

/-- Piecewise-constant permittivity field `ε(r)`. -/
def CircularAnomaly.permField (anom : CircularAnomaly) (bg : BackgroundMedium)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if dist r anom.center ≤ anom.radius then anom.eps else bg.epsBg

/-- Piecewise-constant conductivity field `σ(r)`. -/
def CircularAnomaly.condField (anom : CircularAnomaly) (bg : BackgroundMedium)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if dist r anom.center ≤ anom.radius then anom.sigma else bg.sigmaBg

/-- Constant interior contrast `(ε_★ - ε_b)/ε_b + i (σ_★ - σ_b)/(ω ε_b)`. -/
def CircularAnomaly.contrastConst (anom : CircularAnomaly) (bg : BackgroundMedium) : ℂ :=
  ((anom.eps - bg.epsBg) / bg.epsBg : ℝ) +
    I * (((anom.sigma - bg.sigmaBg) / (bg.angularFreq * bg.epsBg) : ℝ) : ℂ)

/-- Spatially dependent contrast `𝒪(r) = (ε(r) - ε_b)/ε_b + i (σ(r) - σ_b)/(ω ε_b)`. -/
def CircularAnomaly.contrastAt (anom : CircularAnomaly) (bg : BackgroundMedium)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((anom.permField bg r - bg.epsBg) / bg.epsBg : ℝ) +
    I * (((anom.condField bg r - bg.sigmaBg) / (bg.angularFreq * bg.epsBg) : ℝ) : ℂ)

/-- Small-anomaly condition `4 α (√(ε_★ / ε_b) - 1) < λ`. -/
def CircularAnomaly.IsSmall (anom : CircularAnomaly) (bg : BackgroundMedium) : Prop :=
  4 * anom.radius * (Real.sqrt (anom.eps / bg.epsBg) - 1) < bg.wavelength

/-- Finite collection of `L` circular anomalies. -/
@[ext]
structure AnomalyCluster (L : ℕ) where
  /-- Indexed family of circular anomalies `Σ_l`. -/
  anomalies : Fin L → CircularAnomaly

theorem CircularAnomaly.isPhysical_iff (anom : CircularAnomaly) :
    anom.IsPhysical ↔ 0 < anom.radius ∧ 0 < anom.eps ∧ 0 ≤ anom.sigma := Iff.rfl

theorem CircularAnomaly.region_def (anom : CircularAnomaly) :
    anom.region = Metric.closedBall anom.center anom.radius := rfl

@[simp, grind =]
theorem CircularAnomaly.mem_region_iff (anom : CircularAnomaly)
    (r : EuclideanSpace ℝ (Fin 2)) :
    r ∈ anom.region ↔ dist r anom.center ≤ anom.radius := Iff.rfl

theorem CircularAnomaly.permField_def (anom : CircularAnomaly) (bg : BackgroundMedium)
    (r : EuclideanSpace ℝ (Fin 2)) :
    anom.permField bg r = if dist r anom.center ≤ anom.radius then anom.eps else bg.epsBg := rfl

theorem CircularAnomaly.condField_def (anom : CircularAnomaly) (bg : BackgroundMedium)
    (r : EuclideanSpace ℝ (Fin 2)) :
    anom.condField bg r = if dist r anom.center ≤ anom.radius then anom.sigma else bg.sigmaBg := rfl

@[simp, grind =]
theorem CircularAnomaly.permField_of_mem {anom : CircularAnomaly} (bg : BackgroundMedium)
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ anom.region) :
    anom.permField bg r = anom.eps := by
  rw [permField_def]
  exact ite_eq_left ((anom.mem_region_iff r).mp hr)

@[simp, grind =]
theorem CircularAnomaly.permField_of_notMem {anom : CircularAnomaly} (bg : BackgroundMedium)
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∉ anom.region) :
    anom.permField bg r = bg.epsBg := by
  rw [permField_def]
  exact ite_eq_right (mt (anom.mem_region_iff r).mpr hr)

@[simp, grind =]
theorem CircularAnomaly.condField_of_mem {anom : CircularAnomaly} (bg : BackgroundMedium)
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ anom.region) :
    anom.condField bg r = anom.sigma := by
  rw [condField_def]
  exact ite_eq_left ((anom.mem_region_iff r).mp hr)

@[simp, grind =]
theorem CircularAnomaly.condField_of_notMem {anom : CircularAnomaly} (bg : BackgroundMedium)
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∉ anom.region) :
    anom.condField bg r = bg.sigmaBg := by
  rw [condField_def]
  exact ite_eq_right (mt (anom.mem_region_iff r).mpr hr)

theorem CircularAnomaly.contrastConst_def (anom : CircularAnomaly) (bg : BackgroundMedium) :
    anom.contrastConst bg =
      ((anom.eps - bg.epsBg) / bg.epsBg : ℝ) +
        I * (((anom.sigma - bg.sigmaBg) / (bg.angularFreq * bg.epsBg) : ℝ) : ℂ) := rfl

theorem CircularAnomaly.contrastAt_def (anom : CircularAnomaly) (bg : BackgroundMedium)
    (r : EuclideanSpace ℝ (Fin 2)) :
    anom.contrastAt bg r =
      ((anom.permField bg r - bg.epsBg) / bg.epsBg : ℝ) +
        I * (((anom.condField bg r - bg.sigmaBg) / (bg.angularFreq * bg.epsBg) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem CircularAnomaly.contrastAt_of_mem {anom : CircularAnomaly} {bg : BackgroundMedium}
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ anom.region) :
    anom.contrastAt bg r = anom.contrastConst bg := by
  rw [contrastAt_def, contrastConst_def, permField_of_mem bg hr, condField_of_mem bg hr]

@[simp, grind =]
theorem CircularAnomaly.contrastAt_of_notMem {anom : CircularAnomaly} {bg : BackgroundMedium}
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∉ anom.region) :
    anom.contrastAt bg r = 0 := by
  rw [contrastAt_def, permField_of_notMem bg hr, condField_of_notMem bg hr]
  simp

theorem CircularAnomaly.isSmall_iff (anom : CircularAnomaly) (bg : BackgroundMedium) :
    anom.IsSmall bg ↔ 4 * anom.radius * (Real.sqrt (anom.eps / bg.epsBg) - 1) < bg.wavelength :=
  Iff.rfl

/-! ### Bistatic antenna arrays and 2D Helmholtz Green's functions -/

/-- Non-switching bistatic antenna array with `N` receivers and `M` transmitters in `ℝ²`. -/
@[ext]
structure BistaticArray (N M : ℕ) where
  /-- Receiver locations `a_n ∈ ℝ²`, `n = 0, ..., N - 1`. -/
  rxPos : Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Transmitter locations `b_m ∈ ℝ²`, `m = 0, ..., M - 1`. -/
  txPos : Fin M → EuclideanSpace ℝ (Fin 2)

/-- Disjointness between receiver and transmitter sets (`A ∩ B = ∅`, no switching device). -/
def BistaticArray.AreDisjoint {N M : ℕ} (arr : BistaticArray N M) : Prop :=
  Disjoint (Set.range arr.rxPos) (Set.range arr.txPos)

/-- Unit vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Circular array hypothesis placing receivers and transmitters on a circle of radius `R`. -/
def BistaticArray.OnCircle {N M : ℕ} (arr : BistaticArray N M) (R : ℝ)
    (rxAngles : Fin N → ℝ) (txAngles : Fin M → ℝ) : Prop :=
  0 < R ∧
    (∀ n : Fin N, arr.rxPos n = R • unitCircleVec (rxAngles n)) ∧
    (∀ m : Fin M, arr.txPos m = R • unitCircleVec (txAngles m))

theorem BistaticArray.areDisjoint_iff {N M : ℕ} (arr : BistaticArray N M) :
    arr.AreDisjoint ↔ Disjoint (Set.range arr.rxPos) (Set.range arr.txPos) := Iff.rfl

theorem BistaticArray.onCircle_iff {N M : ℕ} (arr : BistaticArray N M) (R : ℝ)
    (rxAngles : Fin N → ℝ) (txAngles : Fin M → ℝ) :
    arr.OnCircle R rxAngles txAngles ↔
      0 < R ∧
        (∀ n : Fin N, arr.rxPos n = R • unitCircleVec (rxAngles n)) ∧
        (∀ m : Fin M, arr.txPos m = R • unitCircleVec (txAngles m)) := Iff.rfl

theorem unitCircleVec_def (θ : ℝ) :
    unitCircleVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl

@[simp, grind =]
theorem unitCircleVec_apply_zero (θ : ℝ) : unitCircleVec θ 0 = Real.cos θ := rfl

@[simp, grind =]
theorem unitCircleVec_apply_one (θ : ℝ) : unitCircleVec θ 1 = Real.sin θ := rfl

@[simp]
theorem norm_unitCircleVec (θ : ℝ) : ‖unitCircleVec θ‖ = 1 := by
  rw [unitCircleVec_def, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

@[simp]
theorem inner_unitCircleVec (θ φ : ℝ) :
    ⟪unitCircleVec θ, unitCircleVec φ⟫_ℝ = Real.cos (θ - φ) := by
  rw [unitCircleVec_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, Real.cos_sub]
  ring

/-- Inner product `⟪unitCircleVec θ, v⟫` in polar coordinates `v = ρ • unitCircleVec φ`. -/
theorem inner_unitCircleVec_polar (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ρ φ : ℝ)
    (hv : v = ρ • unitCircleVec φ) :
    ⟪unitCircleVec θ, v⟫_ℝ = ρ * Real.cos (θ - φ) := by
  rw [hv, inner_smul_right, inner_unitCircleVec]

/-- 2D incident electric field `E_inc(x, y) = (i / 4) H_0^{(2)}(k ‖x - y‖)`. -/
def incidentField (k : ℂ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (I / 4) * Complex.hankelH2 0 (k * ((‖x - y‖ : ℝ) : ℂ))

theorem incidentField_def (k : ℂ) (x y : EuclideanSpace ℝ (Fin 2)) :
    incidentField k x y = (I / 4) * Complex.hankelH2 0 (k * ((‖x - y‖ : ℝ) : ℂ)) := rfl

/-- Spatial symmetry (reciprocity) `E_inc(x, y) = E_inc(y, x)` of the 2D Green kernel. -/
theorem incidentField_comm (k : ℂ) (x y : EuclideanSpace ℝ (Fin 2)) :
    incidentField k x y = incidentField k y x := by
  rw [incidentField_def, incidentField_def, norm_sub_rev]

/-- Non-vanishing of `incidentField` for positive real wavenumber `k > 0` and `x ≠ y`. -/
theorem incidentField_ne_zero {k : ℝ} (hk : 0 < k) {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) : incidentField (k : ℂ) x y ≠ 0 := by
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hkd : 0 < k * ‖x - y‖ := mul_pos hk hd
  have hbridge :
      Complex.hankelH2 0 ((k * ‖x - y‖ : ℝ) : ℂ) = Complex.hankelH2Int 0 (k * ‖x - y‖) := by
    simpa only [Int.cast_zero] using Complex.hankelH2_intCast_ofReal 0 hkd
  rw [incidentField_def, show (k : ℂ) * ((‖x - y‖ : ℝ) : ℂ) = ((k * ‖x - y‖ : ℝ) : ℂ) by
    push_cast; ring, hbridge]
  exact mul_ne_zero (div_ne_zero I_ne_zero (by norm_num : (4 : ℂ) ≠ 0))
    (Complex.hankelH2Int_ne_zero 0 hkd)

/-! ### Scattering parameters, Born matrix, MUSIC projectors, and imaging functions -/

/-- Exact scattered-field S-parameter integral for total electric field `E_tot`. -/
def scatteringParameter (bg : BackgroundMedium) (anom : CircularAnomaly)
    (E_tot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (rxPos txPos : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (I * bg.wavenumber ^ 2 / (4 * bg.angularFreq * bg.muBg)) *
    ∫ r in anom.region,
      anom.contrastAt bg r * incidentField bg.wavenumber r txPos * E_tot rxPos r

/-- Born-approximated scalar prefactor `(i k² α² π / (4 ω μ_b)) 𝒪(r_★)`. -/
def bornFactor (bg : BackgroundMedium) (anom : CircularAnomaly) : ℂ :=
  (I * bg.wavenumber ^ 2 * ((anom.radius ^ 2 * Real.pi : ℝ) : ℂ) /
    (4 * bg.angularFreq * bg.muBg)) * anom.contrastConst bg

/-- Pointwise Born scattering entry `(n, m)` between receiver `rxPos` and transmitter `txPos`. -/
def bornScatteringEntry (bg : BackgroundMedium) (anom : CircularAnomaly)
    (rxPos txPos : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  bornFactor bg anom * incidentField bg.wavenumber rxPos anom.center *
    incidentField bg.wavenumber txPos anom.center

/-- `N × M` Born-approximated scattering matrix `K`. -/
def bornScatteringMatrix {N M : ℕ} (bg : BackgroundMedium) (anom : CircularAnomaly)
    (arr : BistaticArray N M) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n m ↦ bornScatteringEntry bg anom (arr.rxPos n) (arr.txPos m)

theorem scatteringParameter_def (bg : BackgroundMedium) (anom : CircularAnomaly)
    (E_tot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ)
    (rxPos txPos : EuclideanSpace ℝ (Fin 2)) :
    scatteringParameter bg anom E_tot rxPos txPos =
      (I * bg.wavenumber ^ 2 / (4 * bg.angularFreq * bg.muBg)) *
        ∫ r in anom.region,
          anom.contrastAt bg r * incidentField bg.wavenumber r txPos * E_tot rxPos r := rfl

theorem bornFactor_def (bg : BackgroundMedium) (anom : CircularAnomaly) :
    bornFactor bg anom =
      (I * bg.wavenumber ^ 2 * ((anom.radius ^ 2 * Real.pi : ℝ) : ℂ) /
        (4 * bg.angularFreq * bg.muBg)) * anom.contrastConst bg := rfl

theorem bornScatteringEntry_def (bg : BackgroundMedium) (anom : CircularAnomaly)
    (rxPos txPos : EuclideanSpace ℝ (Fin 2)) :
    bornScatteringEntry bg anom rxPos txPos =
      bornFactor bg anom * incidentField bg.wavenumber rxPos anom.center *
        incidentField bg.wavenumber txPos anom.center := rfl

@[simp, grind =]
theorem bornScatteringMatrix_apply {N M : ℕ} (bg : BackgroundMedium) (anom : CircularAnomaly)
    (arr : BistaticArray N M) (n : Fin N) (m : Fin M) :
    bornScatteringMatrix bg anom arr n m =
      bornScatteringEntry bg anom (arr.rxPos n) (arr.txPos m) := rfl

/-- Receiver steering vector `[E(a_1, r), ..., E(a_N, r)]^T` in `ℂ^N`. -/
def rxFieldVec {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n ↦ incidentField k (arr.rxPos n) r

/-- Transmitter steering vector `[E(b_1, r), ..., E(b_M, r)]^T` in `ℂ^M`. -/
def txFieldVec {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m ↦ incidentField k (arr.txPos m) r

/-- Conjugated transmitter steering vector `[conj E(b_1, r), ..., conj E(b_M, r)]^T` in `ℂ^M`. -/
def txFieldConjVec {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m ↦ star (incidentField k (arr.txPos m) r)

/-- Unit receiver test vector `f(r) = ‖E_RX(r)‖⁻¹ E_RX(r)`. -/
def rxTestVec {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin N) :=
  ((‖rxFieldVec k arr r‖⁻¹ : ℝ) : ℂ) • rxFieldVec k arr r

/-- Unit transmitter test vector `g(r) = ‖E_TX(r)‖⁻¹ conj(E_TX(r))`. -/
def txTestVec {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin M) :=
  ((‖txFieldVec k arr r‖⁻¹ : ℝ) : ℂ) • txFieldConjVec k arr r

/-- Verbatim printed receiver test vector normalizing by transmitter norm `‖E_TX(r)‖⁻¹` instead
of receiver norm `‖E_RX(r)‖⁻¹`. -/
def printedRxTestVec {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin N) :=
  ((‖txFieldVec k arr r‖⁻¹ : ℝ) : ℂ) • rxFieldVec k arr r

/-- Verbatim printed transmitter test vector normalizing with constant sum over `n = 1..N` at fixed
transmitter index `m₀`. -/
def printedTxTestVec {N M : ℕ} (k : ℂ) (arr : BistaticArray N M) (m₀ : Fin M)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin M) :=
  (((Real.sqrt (N : ℝ) * ‖incidentField k (arr.txPos m₀) r‖)⁻¹ : ℝ) : ℂ) •
    txFieldConjVec k arr r

@[simp, grind =]
theorem rxFieldVec_apply {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    rxFieldVec k arr r n = incidentField k (arr.rxPos n) r := rfl

@[simp, grind =]
theorem txFieldVec_apply {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    txFieldVec k arr r m = incidentField k (arr.txPos m) r := rfl

@[simp, grind =]
theorem txFieldConjVec_apply {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    txFieldConjVec k arr r m = star (incidentField k (arr.txPos m) r) := rfl

@[simp]
theorem norm_txFieldConjVec {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) :
    ‖txFieldConjVec k arr r‖ = ‖txFieldVec k arr r‖ := by
  simp only [EuclideanSpace.norm_eq, txFieldConjVec_apply, txFieldVec_apply, norm_star]

theorem rxTestVec_def {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) :
    rxTestVec k arr r = ((‖rxFieldVec k arr r‖⁻¹ : ℝ) : ℂ) • rxFieldVec k arr r := rfl

theorem txTestVec_def {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) :
    txTestVec k arr r = ((‖txFieldVec k arr r‖⁻¹ : ℝ) : ℂ) • txFieldConjVec k arr r := rfl

theorem printedRxTestVec_def {N M : ℕ} (k : ℂ) (arr : BistaticArray N M)
    (r : EuclideanSpace ℝ (Fin 2)) :
    printedRxTestVec k arr r = ((‖txFieldVec k arr r‖⁻¹ : ℝ) : ℂ) • rxFieldVec k arr r := rfl

theorem printedTxTestVec_def {N M : ℕ} (k : ℂ) (arr : BistaticArray N M) (m₀ : Fin M)
    (r : EuclideanSpace ℝ (Fin 2)) :
    printedTxTestVec k arr m₀ r =
      (((Real.sqrt (N : ℝ) * ‖incidentField k (arr.txPos m₀) r‖)⁻¹ : ℝ) : ℂ) •
        txFieldConjVec k arr r := rfl

/-- Unit-norm property `‖rxTestVec k arr r‖ = 1` when `rxFieldVec k arr r ≠ 0`. -/
theorem norm_rxTestVec {N M : ℕ} {k : ℂ} {arr : BistaticArray N M}
    {r : EuclideanSpace ℝ (Fin 2)} (h : rxFieldVec k arr r ≠ 0) :
    ‖rxTestVec k arr r‖ = 1 := by
  rw [rxTestVec_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Unit-norm property `‖txTestVec k arr r‖ = 1` when `txFieldVec k arr r ≠ 0`. -/
theorem norm_txTestVec {N M : ℕ} {k : ℂ} {arr : BistaticArray N M}
    {r : EuclideanSpace ℝ (Fin 2)} (h : txFieldVec k arr r ≠ 0) :
    ‖txTestVec k arr r‖ = 1 := by
  rw [txTestVec_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (norm_nonneg _), norm_txFieldConjVec,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Orthogonal projection `F_noise` onto `Range(K K†)ᗮ`. -/
def noiseProjLeft {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  let A : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) := Matrix.toEuclideanLin K
  (LinearMap.range (A ∘ₗ LinearMap.adjoint A))ᗮ.starProjection

/-- Orthogonal projection `G_noise` onto `Range(K† K)ᗮ`. -/
def noiseProjRight {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  let A : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) := Matrix.toEuclideanLin K
  (LinearMap.range (LinearMap.adjoint A ∘ₗ A))ᗮ.starProjection

theorem noiseProjLeft_def {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) :
    noiseProjLeft K =
      (LinearMap.range (Matrix.toEuclideanLin K ∘ₗ
        LinearMap.adjoint (Matrix.toEuclideanLin K)))ᗮ.starProjection := rfl

theorem noiseProjRight_def {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) :
    noiseProjRight K =
      (LinearMap.range (LinearMap.adjoint (Matrix.toEuclideanLin K) ∘ₗ
        Matrix.toEuclideanLin K))ᗮ.starProjection := rfl

/-- Receiver-side MUSIC imaging function `‖F_noise(f(r))‖⁻¹`. -/
def rxMusicIndicator {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) (k : ℂ)
    (arr : BistaticArray N M) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖noiseProjLeft K (rxTestVec k arr r)‖)⁻¹

/-- Transmitter-side MUSIC imaging function `‖G_noise(g(r))‖⁻¹`. -/
def txMusicIndicator {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) (k : ℂ)
    (arr : BistaticArray N M) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖noiseProjRight K (txTestVec k arr r)‖)⁻¹

/-- Combined non-switching MUSIC imaging function `F(r) = (F_RX + F_TX) / 2`. -/
def musicIndicator {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) (k : ℂ)
    (arr : BistaticArray N M) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2⁻¹ * (rxMusicIndicator K k arr r + txMusicIndicator K k arr r)

theorem rxMusicIndicator_def {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) (k : ℂ)
    (arr : BistaticArray N M) (r : EuclideanSpace ℝ (Fin 2)) :
    rxMusicIndicator K k arr r = (‖noiseProjLeft K (rxTestVec k arr r)‖)⁻¹ := rfl

theorem txMusicIndicator_def {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) (k : ℂ)
    (arr : BistaticArray N M) (r : EuclideanSpace ℝ (Fin 2)) :
    txMusicIndicator K k arr r = (‖noiseProjRight K (txTestVec k arr r)‖)⁻¹ := rfl

theorem musicIndicator_def {N M : ℕ} (K : Matrix (Fin N) (Fin M) ℂ) (k : ℂ)
    (arr : BistaticArray N M) (r : EuclideanSpace ℝ (Fin 2)) :
    musicIndicator K k arr r =
      2⁻¹ * (rxMusicIndicator K k arr r + txMusicIndicator K k arr r) := rfl

/-! ### Far-field plane-wave vectors and Bessel series expansions -/

/-- Far-field plane-wave receiver steering vector `[exp(i k θ_n · r)]_n`. -/
def farFieldRxVec {N : ℕ} (k : ℂ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n ↦ Complex.exp (I * k * ((⟪unitCircleVec (θ n), r⟫_ℝ : ℝ) : ℂ))

/-- Far-field plane-wave conjugated transmitter steering vector `[conj exp(i k ϑ_m · r)]_m`. -/
def farFieldTxConjVec {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m ↦ star (Complex.exp (I * k * ((⟪unitCircleVec (ϑ m), r⟫_ℝ : ℝ) : ℂ)))

/-- Normalized far-field plane-wave receiver test vector. -/
def farFieldRxTestVec {N : ℕ} (k : ℂ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin N) :=
  ((‖farFieldRxVec k θ r‖⁻¹ : ℝ) : ℂ) • farFieldRxVec k θ r

/-- Normalized far-field plane-wave transmitter test vector. -/
def farFieldTxTestVec {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin M) :=
  ((‖farFieldTxConjVec k ϑ r‖⁻¹ : ℝ) : ℂ) • farFieldTxConjVec k ϑ r

/-- Far-field Born plane-wave scattering matrix `c · [exp(i k (θ_n + ϑ_m) · r_★)]_{nm}`. -/
def farFieldMatrix {N M : ℕ} (c k : ℂ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n m ↦
    c * Complex.exp (I * k * ((⟪unitCircleVec (θ n), rStar⟫_ℝ : ℝ) : ℂ)) *
      Complex.exp (I * k * ((⟪unitCircleVec (ϑ m), rStar⟫_ℝ : ℝ) : ℂ))

@[simp, grind =]
theorem farFieldRxVec_apply {N : ℕ} (k : ℂ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    farFieldRxVec k θ r n =
      Complex.exp (I * k * ((⟪unitCircleVec (θ n), r⟫_ℝ : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem farFieldTxConjVec_apply {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    farFieldTxConjVec k ϑ r m =
      star (Complex.exp (I * k * ((⟪unitCircleVec (ϑ m), r⟫_ℝ : ℝ) : ℂ))) := rfl

theorem farFieldRxTestVec_def {N : ℕ} (k : ℂ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    farFieldRxTestVec k θ r = ((‖farFieldRxVec k θ r‖⁻¹ : ℝ) : ℂ) • farFieldRxVec k θ r := rfl

theorem farFieldTxTestVec_def {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    farFieldTxTestVec k ϑ r =
      ((‖farFieldTxConjVec k ϑ r‖⁻¹ : ℝ) : ℂ) • farFieldTxConjVec k ϑ r := rfl

@[simp, grind =]
theorem farFieldMatrix_apply {N M : ℕ} (c k : ℂ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) (n : Fin N) (m : Fin M) :
    farFieldMatrix c k θ ϑ rStar n m =
      c * Complex.exp (I * k * ((⟪unitCircleVec (θ n), rStar⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp (I * k * ((⟪unitCircleVec (ϑ m), rStar⟫_ℝ : ℝ) : ℂ)) := rfl

/-- Receiver-side Bessel disturbance series `∑_n ∑_{p ≠ 0} i^p J_p(k ρ) exp(i p (θ_n - φ))`. -/
def besselErrorRx {N : ℕ} (k : ℂ) (θ : Fin N → ℝ) (ρ φ : ℝ) : ℂ :=
  ∑ n : Fin N, ∑' p : ℤ,
    if p = 0 then 0 else
      I ^ p * Complex.besselJ (p : ℂ) (k * (ρ : ℂ)) *
        Complex.exp (I * (p : ℂ) * ((θ n - φ : ℝ) : ℂ))

/-- Transmitter-side Bessel disturbance series
`∑_m ∑_{q ≠ 0} i^q J_q(k ρ) exp(i q (ϑ_m - φ))`. -/
def besselErrorTx {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ) (ρ φ : ℝ) : ℂ :=
  ∑ m : Fin M, ∑' q : ℤ,
    if q = 0 then 0 else
      I ^ q * Complex.besselJ (q : ℂ) (k * (ρ : ℂ)) *
        Complex.exp (I * (q : ℂ) * ((ϑ m - φ : ℝ) : ℂ))

/-- Asymptotic receiver-side Bessel imaging expression `F_RX(r)`. -/
def imagingFuncRx {N : ℕ} (k : ℂ) (θ : Fin N → ℝ) (ρ φ : ℝ) : ℝ :=
  (Real.sqrt (1 - ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖ ^ 2))⁻¹

/-- Asymptotic transmitter-side Bessel imaging expression `F_TX(r)`. -/
def imagingFuncTx {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ) (ρ φ : ℝ) : ℝ :=
  (Real.sqrt (1 - ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorTx k ϑ ρ φ / (M : ℂ)‖ ^ 2))⁻¹

/-- Combined asymptotic Bessel imaging expression `(F_RX(r) + F_TX(r)) / 2`. -/
def imagingFunc {N M : ℕ} (k : ℂ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (ρ φ : ℝ) : ℝ :=
  2⁻¹ * (imagingFuncRx k θ ρ φ + imagingFuncTx k ϑ ρ φ)

theorem besselErrorRx_def {N : ℕ} (k : ℂ) (θ : Fin N → ℝ) (ρ φ : ℝ) :
    besselErrorRx k θ ρ φ =
      ∑ n : Fin N, ∑' p : ℤ,
        if p = 0 then 0 else
          I ^ p * Complex.besselJ (p : ℂ) (k * (ρ : ℂ)) *
            Complex.exp (I * (p : ℂ) * ((θ n - φ : ℝ) : ℂ)) := rfl

theorem besselErrorTx_def {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ) (ρ φ : ℝ) :
    besselErrorTx k ϑ ρ φ =
      ∑ m : Fin M, ∑' q : ℤ,
        if q = 0 then 0 else
          I ^ q * Complex.besselJ (q : ℂ) (k * (ρ : ℂ)) *
            Complex.exp (I * (q : ℂ) * ((ϑ m - φ : ℝ) : ℂ)) := rfl

theorem imagingFuncRx_def {N : ℕ} (k : ℂ) (θ : Fin N → ℝ) (ρ φ : ℝ) :
    imagingFuncRx k θ ρ φ =
      (Real.sqrt
        (1 - ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorRx k θ ρ φ / (N : ℂ)‖ ^ 2))⁻¹ :=
  rfl

theorem imagingFuncTx_def {M : ℕ} (k : ℂ) (ϑ : Fin M → ℝ) (ρ φ : ℝ) :
    imagingFuncTx k ϑ ρ φ =
      (Real.sqrt
        (1 - ‖Complex.besselJ 0 (k * (ρ : ℂ)) + besselErrorTx k ϑ ρ φ / (M : ℂ)‖ ^ 2))⁻¹ :=
  rfl

theorem imagingFunc_def {N M : ℕ} (k : ℂ) (θ : Fin N → ℝ) (ϑ : Fin M → ℝ) (ρ φ : ℝ) :
    imagingFunc k θ ϑ ρ φ = 2⁻¹ * (imagingFuncRx k θ ρ φ + imagingFuncTx k ϑ ρ φ) := rfl

end Papers.arxiv_2306_14555

end

end
