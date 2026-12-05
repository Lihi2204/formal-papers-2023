module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Emelianova, Vladimir Nekorkin,
   "Adaptation rules inducing synchronization of heterogeneous Kuramoto oscillator network with
   triadic couplings", arXiv:2311.06039 (v1), https://arxiv.org/abs/2311.06039v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06039.Model
public import PaperLib.Dynamics.Flow.Kuramoto.Continuum
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuum Mean-Field Order Parameters and Self-Consistent Plateau

This module formalizes the continuum mean-field analysis of Emelianova and Nekorkin
(`arXiv:2311.06039v1`) on canonical `MeasureTheory` and `PaperLib.Dynamics.Kuramoto.Continuum`
carriers under standard Lean axioms:

1. **Two-cluster Dirac phase distributions**: `twoClusterPhaseMeasure`,
   `initialBinaryPhaseMeasure`, probability normalization, and Fourier moments for $m = 1, 2$.
2. **Continuum harmonic order parameters**: `continuumHarmonicOrderIntegral`, reductions for
   two-cluster stationary phase distributions, and specialization to `Dynamics.uniformFreqDensity`.
3. **Closed-form mean-field integrals**: `triadicR1Formula` and `triadicR2Formula` derived by
   the Fundamental Theorem of Calculus along `shiftedStablePhase`.
4. **Compiled-source branch discrepancy**: comparison against the unshifted $k = 0$ branch
   `stableStationaryPhase` at $(\Lambda, \Delta, \beta, \eta, R_2) = (4, 1, 3\pi/2, 4/5, 1)$.
5. **Linear $\eta$-scaling and Hebbian fixed point**: affine dependence of $R_1$ on $\eta$,
   $\eta$-independence of $R_2$, and IVT existence of a self-consistent $R_2 \in (9/10, 1)$.

## Source correspondence

- Equations `(8)`–`(13)` in `aipsamp8.tex` (Section 4).
- Linear $\eta$-dependence of the $R_1$ plateau, $\eta$-independence of $R_2 \approx 1$, and
  Hebbian synchronous state near $\beta = 3\pi/2$ in `aipsamp8.tex` (Section 5, line 231).

## Formalization Notes

In Section 3, the source writes $\theta_i^{1*} = (\beta + \arccos \Gamma)/4$,
whereas the Section 4 closed-form integrals evaluate on `shiftedStablePhase`
($\theta_i^{1*} - \pi/2$). Both are compared here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_06039

open Complex Real MeasureTheory PaperLib

/-! ### Two-cluster Dirac phase distribution -/

section PhaseDistribution

/-- Two-cluster stationary phase probability distribution
$$f(\theta) = \eta\,\delta(\theta - \theta^*) + (1 - \eta)\,\delta(\theta - \theta^* - \pi)$$
with cluster weights $\eta$ and $1 - \eta$ separated by $\pi$. -/
noncomputable def twoClusterPhaseMeasure (η θStar : ℝ) : MeasureTheory.Measure ℝ :=
  ENNReal.ofReal η • MeasureTheory.Measure.dirac θStar +
    ENNReal.ofReal (1 - η) • MeasureTheory.Measure.dirac (θStar + Real.pi)

/-- Unfolding identity for `twoClusterPhaseMeasure`. -/
theorem twoClusterPhaseMeasure_def (η θStar : ℝ) :
    twoClusterPhaseMeasure η θStar =
      ENNReal.ofReal η • MeasureTheory.Measure.dirac θStar +
        ENNReal.ofReal (1 - η) • MeasureTheory.Measure.dirac (θStar + Real.pi) := by
  rfl

/-- Evaluation of `twoClusterPhaseMeasure` on a set. -/
theorem twoClusterPhaseMeasure_apply (η θStar : ℝ) (s : Set ℝ) :
    twoClusterPhaseMeasure η θStar s =
      ENNReal.ofReal η * MeasureTheory.Measure.dirac θStar s +
        ENNReal.ofReal (1 - η) * MeasureTheory.Measure.dirac (θStar + Real.pi) s := by
  rfl

/-- Initial binary rest/spiking phase distribution
$$f(\theta) = \eta\,\delta(\theta) + (1 - \eta)\,\delta(\theta - \pi)$$
obtained at $\theta^* = 0$ (identifying $-\pi \equiv \pi \pmod{2\pi}$). -/
noncomputable abbrev initialBinaryPhaseMeasure (η : ℝ) : MeasureTheory.Measure ℝ :=
  twoClusterPhaseMeasure η 0

/-- For $\eta \in [0, 1]$, `twoClusterPhaseMeasure η θStar` is a probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_twoClusterPhaseMeasure {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (θStar : ℝ) :
    MeasureTheory.IsProbabilityMeasure (twoClusterPhaseMeasure η θStar) := by
  rw [MeasureTheory.isProbabilityMeasure_iff, twoClusterPhaseMeasure_apply]
  simp only [MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add hη0 (sub_nonneg.mpr hη1), add_sub_cancel, ENNReal.ofReal_one]

/-- Exact $m$-th harmonic complex Fourier integral against `twoClusterPhaseMeasure`:
$$\int_{\mathbb{R}} e^{i m \theta}\,df(\theta)
  = \eta e^{i m \theta^*} + (1 - \eta) e^{i m (\theta^* + \pi)}$$
for all $\eta \in [0, 1]$ and $m \in \mathbb{N}$. -/
theorem integral_exp_twoClusterPhaseMeasure {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (θStar : ℝ) (m : ℕ) :
    (∫ θ, Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))
      ∂(twoClusterPhaseMeasure η θStar)) =
    (η : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * θStar : ℝ) : ℂ)) +
      ((1 - η : ℝ) : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * (θStar + Real.pi) : ℝ) : ℂ)) := by
  let f : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))
  have hint1 : Integrable f (Measure.dirac θStar) := integrable_dirac (by simp)
  have hint2 : Integrable f (Measure.dirac (θStar + Real.pi)) := integrable_dirac (by simp)
  rw [twoClusterPhaseMeasure_def,
    integral_add_measure (hint1.smul_measure ENNReal.ofReal_ne_top)
      (hint2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hη0, ENNReal.toReal_ofReal (sub_nonneg.mpr hη1),
    Complex.real_smul, Complex.real_smul]

private lemma integral_exp_twoClusterPhaseMeasure_one {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (θStar : ℝ) :
    (∫ θ, Complex.exp (Complex.I * ((((1 : ℕ) : ℝ) * θ : ℝ) : ℂ))
      ∂(twoClusterPhaseMeasure η θStar)) =
    ((2 * η - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θStar : ℂ)) := by
  rw [integral_exp_twoClusterPhaseMeasure hη0 hη1 θStar 1,
    show Complex.I * ((((1 : ℕ) : ℝ) * θStar : ℝ) : ℂ) = Complex.I * (θStar : ℂ) by
      push_cast; ring,
    show Complex.I * ((((1 : ℕ) : ℝ) * (θStar + Real.pi) : ℝ) : ℂ) =
      Complex.I * (θStar : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast; ring

private lemma integral_exp_twoClusterPhaseMeasure_two {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (θStar : ℝ) :
    (∫ θ, Complex.exp (Complex.I * ((((2 : ℕ) : ℝ) * θ : ℝ) : ℂ))
      ∂(twoClusterPhaseMeasure η θStar)) =
    Complex.exp (Complex.I * ((2 * θStar : ℝ) : ℂ)) := by
  rw [integral_exp_twoClusterPhaseMeasure hη0 hη1 θStar 2,
    show Complex.I * ((((2 : ℕ) : ℝ) * θStar : ℝ) : ℂ) =
      Complex.I * ((2 * θStar : ℝ) : ℂ) by push_cast; ring,
    show Complex.I * ((((2 : ℕ) : ℝ) * (θStar + Real.pi) : ℝ) : ℂ) =
      Complex.I * ((2 * θStar : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  push_cast; ring

/-- Real part of the first-harmonic ($m = 1$) Fourier integral against `twoClusterPhaseMeasure`:
$$\mathrm{Re}\int_{\mathbb{R}} e^{i\theta}\,df(\theta) = (2\eta - 1)\cos\theta^*.$$ -/
theorem re_integral_exp_twoClusterPhaseMeasure_one {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (θStar : ℝ) :
    (∫ θ, Complex.exp (Complex.I * ((((1 : ℕ) : ℝ) * θ : ℝ) : ℂ))
      ∂(twoClusterPhaseMeasure η θStar)).re =
      (2 * η - 1) * Real.cos θStar := by
  rw [integral_exp_twoClusterPhaseMeasure_one hη0 hη1 θStar, Complex.re_ofReal_mul,
    show Complex.I * (θStar : ℂ) = (θStar : ℂ) * Complex.I from mul_comm _ _,
    Complex.exp_ofReal_mul_I_re]

/-- Real part of the second-harmonic ($m = 2$) Fourier integral against `twoClusterPhaseMeasure`:
$$\mathrm{Re}\int_{\mathbb{R}} e^{2i\theta}\,df(\theta) = \cos(2\theta^*).$$ -/
theorem re_integral_exp_twoClusterPhaseMeasure_two {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (θStar : ℝ) :
    (∫ θ, Complex.exp (Complex.I * ((((2 : ℕ) : ℝ) * θ : ℝ) : ℂ))
      ∂(twoClusterPhaseMeasure η θStar)).re =
      Real.cos (2 * θStar) := by
  rw [integral_exp_twoClusterPhaseMeasure_two hη0 hη1 θStar,
    show Complex.I * ((2 * θStar : ℝ) : ℂ) = ((2 * θStar : ℝ) : ℂ) * Complex.I from mul_comm _ _,
    Complex.exp_ofReal_mul_I_re]

end PhaseDistribution

/-! ### Continuum mean-field harmonic order parameters -/

section ContinuumOrderParameters

/-- Continuum $m$-th harmonic Kuramoto order parameter over a locked-frequency region with natural
frequency density $g(\omega)$ and $\omega$-dependent phase measure $\nu(\omega)$:
$$R_m = \mathrm{Re}\int_{\mathrm{locked}} g(\omega)
  \left(\int_{\mathbb{R}} e^{i m \theta}\,d\nu(\omega)(\theta)\right) d\omega.$$ -/
noncomputable def continuumHarmonicOrderIntegral (locked : Set ℝ) (g : ℝ → ℝ)
    (ν : ℝ → MeasureTheory.Measure ℝ) (m : ℕ) : ℝ :=
  (∫ ω in locked,
    (g ω : ℂ) * ∫ θ, Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) ∂(ν ω)).re

/-- Unfolding identity for `continuumHarmonicOrderIntegral`. -/
theorem continuumHarmonicOrderIntegral_def (locked : Set ℝ) (g : ℝ → ℝ)
    (ν : ℝ → MeasureTheory.Measure ℝ) (m : ℕ) :
    continuumHarmonicOrderIntegral locked g ν m =
      (∫ ω in locked,
        (g ω : ℂ) * ∫ θ, Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) ∂(ν ω)).re := by
  rfl

/-- Evaluation identity for `continuumHarmonicOrderIntegral`. -/
@[simp]
theorem continuumHarmonicOrderIntegral_apply (locked : Set ℝ) (g : ℝ → ℝ)
    (ν : ℝ → MeasureTheory.Measure ℝ) (m : ℕ) :
    continuumHarmonicOrderIntegral locked g ν m =
      (∫ ω in locked,
        (g ω : ℂ) * ∫ θ, Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) ∂(ν ω)).re := by
  rfl

private lemma re_setIntegral_ofReal_mul_cexp {locked : Set ℝ} {g φ : ℝ → ℝ}
    (hint : MeasureTheory.IntegrableOn
      (fun ω ↦ (g ω : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ))) locked) :
    (∫ ω in locked, (g ω : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ))).re =
      ∫ ω in locked, g ω * Real.cos (φ ω) := by
  have hre : (∫ ω in locked, (g ω : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ))).re =
      ∫ ω in locked, ((g ω : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ))).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Complex.re_ofReal_mul,
    show Complex.I * (φ ω : ℂ) = (φ ω : ℂ) * Complex.I from mul_comm _ _,
    Complex.exp_ofReal_mul_I_re]

/-- First-harmonic continuum order parameter for a two-cluster stationary distribution
$\nu(\omega) = \eta\,\delta_{\theta^*(\omega)} + (1-\eta)\,\delta_{\theta^*(\omega)+\pi}$:
$$R_1 = (2\eta - 1)\int_{\mathrm{locked}} g(\omega)\cos(\theta^*(\omega))\,d\omega.$$ -/
theorem continuumHarmonicOrderIntegral_one_twoCluster {locked : Set ℝ} {g θStar : ℝ → ℝ}
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hint : MeasureTheory.IntegrableOn
      (fun ω ↦ (g ω : ℂ) * Complex.exp (Complex.I * (θStar ω : ℂ))) locked) :
    continuumHarmonicOrderIntegral locked g (fun ω ↦ twoClusterPhaseMeasure η (θStar ω)) 1 =
      (2 * η - 1) * ∫ ω in locked, g ω * Real.cos (θStar ω) := by
  rw [continuumHarmonicOrderIntegral_def]
  simp_rw [integral_exp_twoClusterPhaseMeasure_one hη0 hη1]
  have hmul :
      (fun ω ↦ (g ω : ℂ) * (((2 * η - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θStar ω : ℂ)))) =
      (fun ω ↦ ((2 * η - 1 : ℝ) : ℂ) *
        ((g ω : ℂ) * Complex.exp (Complex.I * (θStar ω : ℂ)))) := by
    funext ω; ring
  rw [hmul, MeasureTheory.integral_const_mul, Complex.re_ofReal_mul,
    re_setIntegral_ofReal_mul_cexp hint]

/-- Second-harmonic continuum order parameter for a two-cluster stationary distribution
$\nu(\omega) = \eta\,\delta_{\theta^*(\omega)} + (1-\eta)\,\delta_{\theta^*(\omega)+\pi}$:
$$R_2 = \int_{\mathrm{locked}} g(\omega)\cos(2\theta^*(\omega))\,d\omega.$$ -/
theorem continuumHarmonicOrderIntegral_two_twoCluster {locked : Set ℝ} {g θStar : ℝ → ℝ}
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hint : MeasureTheory.IntegrableOn
      (fun ω ↦ (g ω : ℂ) * Complex.exp (Complex.I * ((2 * θStar ω : ℝ) : ℂ))) locked) :
    continuumHarmonicOrderIntegral locked g (fun ω ↦ twoClusterPhaseMeasure η (θStar ω)) 2 =
      ∫ ω in locked, g ω * Real.cos (2 * θStar ω) := by
  rw [continuumHarmonicOrderIntegral_def]
  simp_rw [integral_exp_twoClusterPhaseMeasure_two hη0 hη1]
  exact re_setIntegral_ofReal_mul_cexp hint

private lemma integrableOn_uniform_mul_cexp {Δ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    MeasureTheory.IntegrableOn
      (fun ω ↦ (Dynamics.uniformFreqDensity Δ ω : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ)))
      (Set.Icc (-Δ) Δ) := by
  have hcont : Continuous
      (fun ω ↦ (((2 * Δ)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ ω : ℂ))) := by fun_prop
  refine hcont.integrableOn_Icc.congr_fun (fun ω hω ↦ ?_) measurableSet_Icc
  simp [Dynamics.uniformFreqDensity_of_mem_Icc hω]

private lemma setIntegral_uniformFreqDensity_mul {Δ : ℝ} (hΔ : 0 < Δ) (f : ℝ → ℝ) :
    (∫ ω in Set.Icc (-Δ) Δ, Dynamics.uniformFreqDensity Δ ω * f ω) =
      (2 * Δ)⁻¹ * ∫ ω in (-Δ)..Δ, f ω := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ω hω ↦ ?_
  rw [Set.uIcc_of_le (by linarith : -Δ ≤ Δ)] at hω
  rw [Dynamics.uniformFreqDensity_of_mem_Icc hω]

/-- Specialization of the first-harmonic two-cluster order parameter to the uniform frequency
density `Dynamics.uniformFreqDensity Δ` on $[-\Delta, \Delta]$. -/
theorem continuumHarmonicOrderIntegral_one_twoCluster_uniform {Δ η : ℝ} (hΔ : 0 < Δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {θStar : ℝ → ℝ} (hθ : Continuous θStar) :
    continuumHarmonicOrderIntegral (Set.Icc (-Δ) Δ) (Dynamics.uniformFreqDensity Δ)
        (fun ω ↦ twoClusterPhaseMeasure η (θStar ω)) 1 =
      ((2 * η - 1) / (2 * Δ)) * ∫ ω in (-Δ)..Δ, Real.cos (θStar ω) := by
  rw [continuumHarmonicOrderIntegral_one_twoCluster hη0 hη1 (integrableOn_uniform_mul_cexp hθ),
    setIntegral_uniformFreqDensity_mul hΔ]
  ring

/-- Specialization of the second-harmonic two-cluster order parameter to the uniform frequency
density `Dynamics.uniformFreqDensity Δ` on $[-\Delta, \Delta]$. -/
theorem continuumHarmonicOrderIntegral_two_twoCluster_uniform {Δ η : ℝ} (hΔ : 0 < Δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {θStar : ℝ → ℝ} (hθ : Continuous θStar) :
    continuumHarmonicOrderIntegral (Set.Icc (-Δ) Δ) (Dynamics.uniformFreqDensity Δ)
        (fun ω ↦ twoClusterPhaseMeasure η (θStar ω)) 2 =
      (2 * Δ)⁻¹ * ∫ ω in (-Δ)..Δ, Real.cos (2 * θStar ω) := by
  rw [continuumHarmonicOrderIntegral_two_twoCluster hη0 hη1
      (integrableOn_uniform_mul_cexp (continuous_const.mul hθ)),
    setIntegral_uniformFreqDensity_mul hΔ]

end ContinuumOrderParameters

/-! ### Closed-form mean-field formulas via FTC -/

section ClosedFormIntegrals

/-- Closed-form continuum first-harmonic order parameter $R_1$ for the triadic adaptive Kuramoto
network with uniform frequency distribution on $[-\Delta, \Delta]$. -/
noncomputable def triadicR1Formula (η Λ Δ β R₂ : ℝ) : ℝ :=
  let uPos := Real.arccos ((-2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2))
  let uNeg := Real.arccos ((2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2))
  ((2 * η - 1) * Λ * R₂ ^ 2 / (2 * Δ)) *
    ((1 / 3) * Real.sin ((3 / 4) * uPos - β / 4) -
     (1 / 5) * Real.sin ((5 / 4) * uPos + β / 4) -
     (1 / 3) * Real.sin ((3 / 4) * uNeg - β / 4) +
     (1 / 5) * Real.sin ((5 / 4) * uNeg + β / 4))

/-- Unfolding identity for `triadicR1Formula`. -/
theorem triadicR1Formula_def (η Λ Δ β R₂ : ℝ) :
    triadicR1Formula η Λ Δ β R₂ =
      let uPos := Real.arccos ((-2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2))
      let uNeg := Real.arccos ((2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2))
      ((2 * η - 1) * Λ * R₂ ^ 2 / (2 * Δ)) *
        ((1 / 3) * Real.sin ((3 / 4) * uPos - β / 4) -
         (1 / 5) * Real.sin ((5 / 4) * uPos + β / 4) -
         (1 / 3) * Real.sin ((3 / 4) * uNeg - β / 4) +
         (1 / 5) * Real.sin ((5 / 4) * uNeg + β / 4)) := by rfl

/-- Closed-form continuum second-harmonic order parameter $R_2$ for the triadic adaptive Kuramoto
network with uniform frequency distribution on $[-\Delta, \Delta]$. -/
noncomputable def triadicR2Formula (Λ Δ β R₂ : ℝ) : ℝ :=
  let uPos := Real.arccos ((-2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2))
  let uNeg := Real.arccos ((2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2))
  (Λ * R₂ ^ 2 / (4 * Δ)) *
    (Real.cos (-(1 / 2) * uPos + β / 2) +
     (1 / 3) * Real.cos ((3 / 2) * uPos + β / 2) -
     Real.cos (-(1 / 2) * uNeg + β / 2) -
     (1 / 3) * Real.cos ((3 / 2) * uNeg + β / 2))

/-- Unfolding identity for `triadicR2Formula`. -/
theorem triadicR2Formula_def (Λ Δ β R₂ : ℝ) :
    triadicR2Formula Λ Δ β R₂ =
      let uPos := Real.arccos ((-2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2))
      let uNeg := Real.arccos ((2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2))
      (Λ * R₂ ^ 2 / (4 * Δ)) *
        (Real.cos (-(1 / 2) * uPos + β / 2) +
         (1 / 3) * Real.cos ((3 / 2) * uPos + β / 2) -
         Real.cos (-(1 / 2) * uNeg + β / 2) -
         (1 / 3) * Real.cos ((3 / 2) * uNeg + β / 2)) := by rfl

private lemma continuous_triadicExcitationParam (Λ R₂ β : ℝ) :
    Continuous (fun ω ↦ triadicExcitationParam Λ R₂ β ω) := by
  simp only [triadicExcitationParam_apply]; fun_prop

private lemma continuous_shiftedStablePhase (Λ R₂ β : ℝ) :
    Continuous (fun ω ↦ shiftedStablePhase Λ R₂ β ω) := by
  have h1 := (continuous_const (y := β)).add
    (Real.continuous_arccos.comp (continuous_triadicExcitationParam Λ R₂ β))
  simp only [shiftedStablePhase_apply, stableStationaryPhase_apply]
  exact (h1.div_const 4).sub continuous_const

private lemma triadicExcitationParam_mem_Ioo {Λ R₂ β Δ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β Δ)
    (hhi : triadicExcitationParam Λ R₂ β (-Δ) ≤ 1)
    (hω : ω ∈ Set.Ioo (-Δ) Δ) :
    -1 < triadicExcitationParam Λ R₂ β ω ∧ triadicExcitationParam Λ R₂ β ω < 1 := by
  have hden : 0 < Λ * R₂ ^ 2 := by positivity
  have h1 : -(2 / (Λ * R₂ ^ 2)) < 0 := neg_lt_zero.mpr (div_pos two_pos hden)
  rw [triadicExcitationParam_apply] at hlo hhi ⊢
  exact ⟨by nlinarith [hω.2], by nlinarith [hω.1]⟩

private lemma hasDerivAt_arccos_triadicExcitationParam {Λ R₂ β Δ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β Δ)
    (hhi : triadicExcitationParam Λ R₂ β (-Δ) ≤ 1)
    (hω : ω ∈ Set.Ioo (-Δ) Δ) :
    HasDerivAt (fun x ↦ Real.arccos (triadicExcitationParam Λ R₂ β x))
      (2 / (Λ * R₂ ^ 2 * Real.sqrt (1 - triadicExcitationParam Λ R₂ β ω ^ 2))) ω := by
  obtain ⟨hΓ_lo, hΓ_hi⟩ := triadicExcitationParam_mem_Ioo hΛ hR₂ hlo hhi hω
  have h1 :
      (fun x ↦ triadicExcitationParam Λ R₂ β x) =
        fun x ↦ -(2 / (Λ * R₂ ^ 2)) * (x - (Λ / 2) * Real.cos β) := by
    funext x; exact triadicExcitationParam_apply Λ R₂ β x
  have hΓ_deriv :
      HasDerivAt (fun x ↦ triadicExcitationParam Λ R₂ β x) (-(2 / (Λ * R₂ ^ 2))) ω := by
    rw [h1]
    simpa using ((hasDerivAt_id ω).sub_const ((Λ / 2) * Real.cos β)).const_mul
      (-(2 / (Λ * R₂ ^ 2)))
  refine ((Real.hasDerivAt_arccos (ne_of_gt hΓ_lo) (ne_of_lt hΓ_hi)).comp ω hΓ_deriv).congr_deriv ?_
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma hasDerivAt_antiderivR1 {Λ R₂ β Δ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β Δ)
    (hhi : triadicExcitationParam Λ R₂ β (-Δ) ≤ 1)
    (hω : ω ∈ Set.Ioo (-Δ) Δ) :
    HasDerivAt
      (fun x ↦ Λ * R₂ ^ 2 *
        ((1 / 3) * Real.sin ((3 / 4) * Real.arccos (triadicExcitationParam Λ R₂ β x) - β / 4) -
         (1 / 5) * Real.sin ((5 / 4) * Real.arccos (triadicExcitationParam Λ R₂ β x) + β / 4)))
      (Real.cos (shiftedStablePhase Λ R₂ β ω)) ω := by
  have hden : 0 < Λ * R₂ ^ 2 := by positivity
  obtain ⟨hΓ_lo, hΓ_hi⟩ := triadicExcitationParam_mem_Ioo hΛ hR₂ hlo hhi hω
  set s := Real.sqrt (1 - triadicExcitationParam Λ R₂ β ω ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  set u := Real.arccos (triadicExcitationParam Λ R₂ β ω)
  have hu := hasDerivAt_arccos_triadicExcitationParam hΛ hR₂ hlo hhi hω
  have hd1 := (((hu.const_mul (3 / 4)).sub_const (β / 4)).sin).const_mul (1 / 3)
  have hd2 := (((hu.const_mul (5 / 4)).add_const (β / 4)).sin).const_mul (1 / 5)
  refine ((hd1.sub hd2).const_mul (Λ * R₂ ^ 2)).congr_deriv ?_
  rw [show shiftedStablePhase Λ R₂ β ω = (u + β) / 4 - Real.pi / 2 by
        rw [shiftedStablePhase_apply, stableStationaryPhase_apply]; ring,
      Real.cos_sub_pi_div_two]
  have htrig : Real.cos ((3 / 4) * u - β / 4) - Real.cos ((5 / 4) * u + β / 4) =
      2 * Real.sin u * Real.sin ((u + β) / 4) := by
    rw [show (3 / 4) * u - β / 4 = u - (u + β) / 4 by ring,
        show (5 / 4) * u + β / 4 = u + (u + β) / 4 by ring,
        Real.cos_sub, Real.cos_add]; ring
  have hfac :
      Λ * R₂ ^ 2 * (1 / 3 * (Real.cos (3 / 4 * u - β / 4) * (3 / 4 * (2 / (Λ * R₂ ^ 2 * s)))) -
        1 / 5 * (Real.cos (5 / 4 * u + β / 4) * (5 / 4 * (2 / (Λ * R₂ ^ 2 * s))))) =
      (Λ * R₂ ^ 2 / 4) * (Real.cos ((3 / 4) * u - β / 4) - Real.cos ((5 / 4) * u + β / 4)) *
        (2 / (Λ * R₂ ^ 2 * s)) := by ring
  rw [hfac, htrig, show Real.sin u = s from Real.sin_arccos _]
  field_simp [hden.ne', hs_ne]; ring

private lemma hasDerivAt_antiderivR2 {Λ R₂ β Δ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β Δ)
    (hhi : triadicExcitationParam Λ R₂ β (-Δ) ≤ 1)
    (hω : ω ∈ Set.Ioo (-Δ) Δ) :
    HasDerivAt
      (fun x ↦ (Λ * R₂ ^ 2 / 2) *
        (Real.cos (-(1 / 2) * Real.arccos (triadicExcitationParam Λ R₂ β x) + β / 2) +
         (1 / 3) * Real.cos ((3 / 2) * Real.arccos (triadicExcitationParam Λ R₂ β x) + β / 2)))
      (Real.cos (2 * shiftedStablePhase Λ R₂ β ω)) ω := by
  have hden : 0 < Λ * R₂ ^ 2 := by positivity
  obtain ⟨hΓ_lo, hΓ_hi⟩ := triadicExcitationParam_mem_Ioo hΛ hR₂ hlo hhi hω
  set s := Real.sqrt (1 - triadicExcitationParam Λ R₂ β ω ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  set u := Real.arccos (triadicExcitationParam Λ R₂ β ω)
  have hu := hasDerivAt_arccos_triadicExcitationParam hΛ hR₂ hlo hhi hω
  have hd1 := ((hu.const_mul (-(1 / 2))).add_const (β / 2)).cos
  have hd2 := (((hu.const_mul (3 / 2)).add_const (β / 2)).cos).const_mul (1 / 3)
  refine ((hd1.add hd2).const_mul (Λ * R₂ ^ 2 / 2)).congr_deriv ?_
  rw [show 2 * shiftedStablePhase Λ R₂ β ω = (u + β) / 2 - Real.pi by
        rw [shiftedStablePhase_apply, stableStationaryPhase_apply]; ring,
      Real.cos_sub_pi]
  have htrig : Real.sin (-(1 / 2) * u + β / 2) - Real.sin ((3 / 2) * u + β / 2) =
      -2 * Real.sin u * Real.cos ((u + β) / 2) := by
    rw [show -(1 / 2) * u + β / 2 = (u + β) / 2 - u by ring,
        show (3 / 2) * u + β / 2 = (u + β) / 2 + u by ring,
        Real.sin_sub, Real.sin_add]; ring
  have hfac :
      Λ * R₂ ^ 2 / 2 * (-Real.sin (-(1 / 2) * u + β / 2) * (-(1 / 2) * (2 / (Λ * R₂ ^ 2 * s))) +
        1 / 3 * (-Real.sin (3 / 2 * u + β / 2) * (3 / 2 * (2 / (Λ * R₂ ^ 2 * s))))) =
      (Λ * R₂ ^ 2 / 4) * (Real.sin (-(1 / 2) * u + β / 2) - Real.sin ((3 / 2) * u + β / 2)) *
        (2 / (Λ * R₂ ^ 2 * s)) := by ring
  rw [hfac, htrig, show Real.sin u = s from Real.sin_arccos _]
  field_simp [hden.ne', hs_ne]; ring

/-- Evaluation of the continuum first-harmonic order parameter $R_1$ along `shiftedStablePhase` on
$[-\Delta, \Delta]$ via the Fundamental Theorem of Calculus, yielding `triadicR1Formula`. -/
theorem continuumR1_shiftedStablePhase_eq_triadicR1Formula {η Λ Δ β R₂ : ℝ}
    (hΔ : 0 < Δ) (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β Δ)
    (hhi : triadicExcitationParam Λ R₂ β (-Δ) ≤ 1) :
    continuumHarmonicOrderIntegral (Set.Icc (-Δ) Δ) (Dynamics.uniformFreqDensity Δ)
        (fun ω ↦ twoClusterPhaseMeasure η (shiftedStablePhase Λ R₂ β ω)) 1 =
      triadicR1Formula η Λ Δ β R₂ := by
  have hθ_cont := continuous_shiftedStablePhase Λ R₂ β
  rw [continuumHarmonicOrderIntegral_one_twoCluster_uniform hΔ hη0 hη1 hθ_cont]
  have hu := Real.continuous_arccos.comp (continuous_triadicExcitationParam Λ R₂ β)
  let F : ℝ → ℝ := fun x ↦ Λ * R₂ ^ 2 *
    ((1 / 3) * Real.sin ((3 / 4) * Real.arccos (triadicExcitationParam Λ R₂ β x) - β / 4) -
     (1 / 5) * Real.sin ((5 / 4) * Real.arccos (triadicExcitationParam Λ R₂ β x) + β / 4))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith : -Δ ≤ Δ) (by fun_prop : Continuous F).continuousOn
    (fun ω hω ↦ hasDerivAt_antiderivR1 hΛ hR₂ hlo hhi hω)
    ((Real.continuous_cos.comp hθ_cont).intervalIntegrable (-Δ) Δ)
  rw [hftc, triadicR1Formula_def]; dsimp only [F]
  rw [show triadicExcitationParam Λ R₂ β Δ = (-2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2) by
        simp; ring,
    show triadicExcitationParam Λ R₂ β (-Δ) = (2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2) by
        simp; ring]; ring

/-- Evaluation of the continuum second-harmonic order parameter $R_2$ along `shiftedStablePhase` on
$[-\Delta, \Delta]$ via the Fundamental Theorem of Calculus, yielding `triadicR2Formula`. -/
theorem continuumR2_shiftedStablePhase_eq_triadicR2Formula {η Λ Δ β R₂ : ℝ}
    (hΔ : 0 < Δ) (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hlo : -1 ≤ triadicExcitationParam Λ R₂ β Δ)
    (hhi : triadicExcitationParam Λ R₂ β (-Δ) ≤ 1) :
    continuumHarmonicOrderIntegral (Set.Icc (-Δ) Δ) (Dynamics.uniformFreqDensity Δ)
        (fun ω ↦ twoClusterPhaseMeasure η (shiftedStablePhase Λ R₂ β ω)) 2 =
      triadicR2Formula Λ Δ β R₂ := by
  have hθ_cont := continuous_shiftedStablePhase Λ R₂ β
  rw [continuumHarmonicOrderIntegral_two_twoCluster_uniform hΔ hη0 hη1 hθ_cont]
  have hu := Real.continuous_arccos.comp (continuous_triadicExcitationParam Λ R₂ β)
  let F : ℝ → ℝ := fun x ↦ (Λ * R₂ ^ 2 / 2) *
    (Real.cos (-(1 / 2) * Real.arccos (triadicExcitationParam Λ R₂ β x) + β / 2) +
     (1 / 3) * Real.cos ((3 / 2) * Real.arccos (triadicExcitationParam Λ R₂ β x) + β / 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith : -Δ ≤ Δ) (by fun_prop : Continuous F).continuousOn
    (fun ω hω ↦ hasDerivAt_antiderivR2 hΛ hR₂ hlo hhi hω)
    ((Real.continuous_cos.comp (continuous_const.mul hθ_cont)).intervalIntegrable (-Δ) Δ)
  rw [hftc, triadicR2Formula_def]; dsimp only [F]
  rw [show triadicExcitationParam Λ R₂ β Δ = (-2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2) by
        simp; ring,
    show triadicExcitationParam Λ R₂ β (-Δ) = (2 * Δ + Λ * Real.cos β) / (Λ * R₂ ^ 2) by
        simp; ring]; ring

end ClosedFormIntegrals

/-! ### Compiled-source stationary branch discrepancy -/

section BranchDiscrepancy

private lemma triadicExcitationParam_hebbian (R₂ ω : ℝ) :
    triadicExcitationParam 4 R₂ (3 * Real.pi / 2) ω = -ω / (2 * R₂ ^ 2) := by
  rw [triadicExcitationParam_apply,
    show Real.cos (3 * Real.pi / 2) = 0 by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]]; ring

private lemma hebbian_unit_excitation_bounds :
    -1 ≤ triadicExcitationParam 4 1 (3 * Real.pi / 2) 1 ∧
      triadicExcitationParam 4 1 (3 * Real.pi / 2) (-1) ≤ 1 := by
  simp only [triadicExcitationParam_hebbian]; constructor <;> norm_num

private lemma continuous_stableStationaryPhase (Λ R₂ β : ℝ) :
    Continuous (fun ω ↦ stableStationaryPhase Λ R₂ β ω) := by
  have h1 := (continuous_const (y := β)).add
    (Real.continuous_arccos.comp (continuous_triadicExcitationParam Λ R₂ β))
  simp only [stableStationaryPhase_apply]; exact h1.div_const 4

/-- Evaluating the continuum first-harmonic order parameter on the unshifted $k = 0$ stationary
branch `stableStationaryPhase` at the Hebbian benchmark
$(\Lambda, \Delta, \beta, \eta, R_2) = (4, 1, 3\pi/2, 4/5, 1)$ yields $0$ by odd symmetry. -/
theorem continuumR1_stableStationaryPhase_benchmark_eq_zero :
    continuumHarmonicOrderIntegral (Set.Icc (-1) 1) (Dynamics.uniformFreqDensity 1)
      (fun ω ↦ twoClusterPhaseMeasure (4 / 5)
        (stableStationaryPhase 4 1 (3 * Real.pi / 2) ω)) 1 = 0 := by
  rw [continuumHarmonicOrderIntegral_one_twoCluster_uniform zero_lt_one (by norm_num) (by norm_num)
    (continuous_stableStationaryPhase 4 1 (3 * Real.pi / 2))]
  have hsymm : ∀ ω, stableStationaryPhase 4 1 (3 * Real.pi / 2) (-ω) =
      Real.pi - stableStationaryPhase 4 1 (3 * Real.pi / 2) ω := by
    intro ω
    simp only [stableStationaryPhase_apply, triadicExcitationParam_hebbian]
    rw [show -(-ω) / (2 * (1 : ℝ) ^ 2) = -(-ω / (2 * (1 : ℝ) ^ 2)) by ring, Real.arccos_neg]; ring
  have hodd :
      (∫ ω in (-1 : ℝ)..1, Real.cos (stableStationaryPhase 4 1 (3 * Real.pi / 2) ω)) = 0 := by
    have h1 :
        (∫ ω in (-1 : ℝ)..1, Real.cos (stableStationaryPhase 4 1 (3 * Real.pi / 2) ω)) =
          -∫ ω in (-1 : ℝ)..1, Real.cos (stableStationaryPhase 4 1 (3 * Real.pi / 2) (-ω)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      rw [hsymm, Real.cos_pi_sub, neg_neg]
    rw [intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (f := fun ω ↦ Real.cos (stableStationaryPhase 4 1 (3 * Real.pi / 2) ω))] at h1
    rw [neg_neg] at h1; linarith
  rw [hodd, mul_zero]

/-- At the Hebbian benchmark $(\Lambda, \Delta, \beta, \eta, R_2) = (4, 1, 3\pi/2, 4/5, 1)$,
`triadicR1Formula` is strictly positive, distinguishing `shiftedStablePhase` from
`stableStationaryPhase`. -/
theorem triadicR1Formula_benchmark_pos :
    0 < triadicR1Formula (4 / 5) 4 1 (3 * Real.pi / 2) 1 := by
  obtain ⟨hlo, hhi⟩ := hebbian_unit_excitation_bounds
  rw [← continuumR1_shiftedStablePhase_eq_triadicR1Formula zero_lt_one (by norm_num) zero_lt_one
      (by norm_num) (by norm_num) hlo hhi,
    continuumHarmonicOrderIntegral_one_twoCluster_uniform zero_lt_one (by norm_num) (by norm_num)
      (continuous_shiftedStablePhase 4 1 (3 * Real.pi / 2))]
  refine mul_pos (by norm_num) (intervalIntegral.intervalIntegral_pos_of_pos_on
    ((Real.continuous_cos.comp
      (continuous_shiftedStablePhase 4 1 (3 * Real.pi / 2))).intervalIntegrable (-1) 1)
    (fun ω _ ↦ ?_) (by norm_num))
  rw [shiftedStablePhase_apply, Real.cos_sub_pi_div_two, stableStationaryPhase_apply]
  exact Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.arccos_nonneg (triadicExcitationParam 4 1 (3 * Real.pi / 2) ω), Real.pi_pos])
    (by linarith [Real.arccos_le_pi (triadicExcitationParam 4 1 (3 * Real.pi / 2) ω), Real.pi_pos])

/-- Evaluating the continuum second-harmonic order parameter on `stableStationaryPhase` at
$(\Lambda, \Delta, \beta, \eta, R_2) = (4, 1, 3\pi/2, 4/5, 1)$ yields
$-\mathrm{triadicR2Formula}(4, 1, 3\pi/2, 1)$. -/
theorem continuumR2_stableStationaryPhase_benchmark_eq_neg :
    continuumHarmonicOrderIntegral (Set.Icc (-1) 1) (Dynamics.uniformFreqDensity 1)
      (fun ω ↦ twoClusterPhaseMeasure (4 / 5)
        (stableStationaryPhase 4 1 (3 * Real.pi / 2) ω)) 2 =
      -triadicR2Formula 4 1 (3 * Real.pi / 2) 1 := by
  obtain ⟨hlo, hhi⟩ := hebbian_unit_excitation_bounds
  rw [← continuumR2_shiftedStablePhase_eq_triadicR2Formula (η := 4 / 5) zero_lt_one (by norm_num)
      zero_lt_one (by norm_num) (by norm_num) hlo hhi,
    continuumHarmonicOrderIntegral_two_twoCluster_uniform zero_lt_one (by norm_num) (by norm_num)
      (continuous_stableStationaryPhase 4 1 (3 * Real.pi / 2)),
    continuumHarmonicOrderIntegral_two_twoCluster_uniform zero_lt_one (by norm_num) (by norm_num)
      (continuous_shiftedStablePhase 4 1 (3 * Real.pi / 2)),
    ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1; refine intervalIntegral.integral_congr fun ω _ ↦ ?_
  rw [show 2 * shiftedStablePhase 4 1 (3 * Real.pi / 2) ω =
        2 * stableStationaryPhase 4 1 (3 * Real.pi / 2) ω - Real.pi by
      rw [shiftedStablePhase_apply]; ring, Real.cos_sub_pi, neg_neg]

/-- At the Hebbian benchmark $(\Lambda, \Delta, \beta, \eta, R_2) = (4, 1, 3\pi/2, 4/5, 1)$, the
unshifted $k = 0$ second-harmonic continuum order parameter is strictly negative. -/
theorem continuumR2_stableStationaryPhase_benchmark_neg :
    continuumHarmonicOrderIntegral (Set.Icc (-1) 1) (Dynamics.uniformFreqDensity 1)
      (fun ω ↦ twoClusterPhaseMeasure (4 / 5)
        (stableStationaryPhase 4 1 (3 * Real.pi / 2) ω)) 2 < 0 := by
  obtain ⟨hlo, hhi⟩ := hebbian_unit_excitation_bounds
  rw [continuumR2_stableStationaryPhase_benchmark_eq_neg,
    ← continuumR2_shiftedStablePhase_eq_triadicR2Formula (η := 4 / 5) zero_lt_one (by norm_num)
      zero_lt_one (by norm_num) (by norm_num) hlo hhi,
    continuumHarmonicOrderIntegral_two_twoCluster_uniform zero_lt_one (by norm_num) (by norm_num)
      (continuous_shiftedStablePhase 4 1 (3 * Real.pi / 2))]
  have hc : Continuous (fun ω ↦ 2 * shiftedStablePhase 4 1 (3 * Real.pi / 2) ω) :=
    continuous_const.mul (continuous_shiftedStablePhase 4 1 (3 * Real.pi / 2))
  refine neg_lt_zero.mpr (mul_pos (by norm_num)
    (intervalIntegral.intervalIntegral_pos_of_pos_on
      ((Real.continuous_cos.comp hc).intervalIntegrable (-1) 1) (fun ω _ ↦ ?_) (by norm_num)))
  rw [show 2 * shiftedStablePhase 4 1 (3 * Real.pi / 2) ω =
        (Real.arccos (triadicExcitationParam 4 1 (3 * Real.pi / 2) ω) - Real.pi / 2) / 2 by
      rw [shiftedStablePhase_apply, stableStationaryPhase_apply]; ring]
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.arccos_nonneg (triadicExcitationParam 4 1 (3 * Real.pi / 2) ω), Real.pi_pos],
     by linarith [Real.arccos_le_pi (triadicExcitationParam 4 1 (3 * Real.pi / 2) ω), Real.pi_pos]⟩

end BranchDiscrepancy

/-! ### Linear $\eta$-dependence and self-consistent Hebbian fixed point -/

section SelfConsistentPlateau

/-- The first-harmonic closed-form order parameter $R_1$ scales linearly in $2\eta - 1$:
$$\mathrm{triadicR1Formula}(\eta, \Lambda, \Delta, \beta, R_2)
  = (2\eta - 1)\,\mathrm{triadicR1Formula}(1, \Lambda, \Delta, \beta, R_2).$$ -/
theorem triadicR1Formula_eq_mul (η Λ Δ β R₂ : ℝ) :
    triadicR1Formula η Λ Δ β R₂ = (2 * η - 1) * triadicR1Formula 1 Λ Δ β R₂ := by
  rw [triadicR1Formula_def, triadicR1Formula_def]; ring

/-- At balanced initial cluster weights $\eta = 1/2$, `triadicR1Formula` vanishes identically. -/
theorem triadicR1Formula_half (Λ Δ β R₂ : ℝ) :
    triadicR1Formula (1 / 2) Λ Δ β R₂ = 0 := by
  rw [triadicR1Formula_eq_mul]; norm_num

/-- For $\eta \in [1/2, 1]$ and $0 \le \mathrm{triadicR1Formula}(1, \Lambda, \Delta, \beta, R_2)$,
`triadicR1Formula` is nonnegative (attaining its minimum $0$ at $\eta = 1/2$). -/
theorem triadicR1Formula_nonneg_of_mem_Icc {η Λ Δ β R₂ : ℝ}
    (h1 : 0 ≤ triadicR1Formula 1 Λ Δ β R₂) (hη : η ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 ≤ triadicR1Formula η Λ Δ β R₂ := by
  rw [triadicR1Formula_eq_mul]; exact mul_nonneg (by linarith [hη.1]) h1

/-- For $\eta \in [1/2, 1]$ and $0 \le \mathrm{triadicR1Formula}(1, \Lambda, \Delta, \beta, R_2)$,
`triadicR1Formula` attains its maximum at $\eta = 1$. -/
theorem triadicR1Formula_le_one_of_mem_Icc {η Λ Δ β R₂ : ℝ}
    (h1 : 0 ≤ triadicR1Formula 1 Λ Δ β R₂) (hη : η ∈ Set.Icc (1 / 2 : ℝ) 1) :
    triadicR1Formula η Λ Δ β R₂ ≤ triadicR1Formula 1 Λ Δ β R₂ := by
  rw [triadicR1Formula_eq_mul]; nlinarith [hη.2]

/-- The second-harmonic continuum order parameter $R_2$ is independent of $\eta \in [0, 1]$. -/
theorem continuumHarmonicOrderIntegral_two_twoCluster_indep_eta {locked : Set ℝ} {g θStar : ℝ → ℝ}
    {η₁ η₂ : ℝ} (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ ≤ 1) (hη₂0 : 0 ≤ η₂) (hη₂1 : η₂ ≤ 1)
    (hint : MeasureTheory.IntegrableOn
      (fun ω ↦ (g ω : ℂ) * Complex.exp (Complex.I * ((2 * θStar ω : ℝ) : ℂ))) locked) :
    continuumHarmonicOrderIntegral locked g (fun ω ↦ twoClusterPhaseMeasure η₁ (θStar ω)) 2 =
      continuumHarmonicOrderIntegral locked g (fun ω ↦ twoClusterPhaseMeasure η₂ (θStar ω)) 2 := by
  rw [continuumHarmonicOrderIntegral_two_twoCluster hη₁0 hη₁1 hint,
    continuumHarmonicOrderIntegral_two_twoCluster hη₂0 hη₂1 hint]

private lemma hebbian_excitation_abs_le {R₂ ω : ℝ} (hR₂ : 9 / 10 ≤ R₂)
    (hω : ω ∈ Set.Icc (-1 : ℝ) 1) :
    |triadicExcitationParam 4 R₂ (3 * Real.pi / 2) ω| ≤ 50 / 81 := by
  rw [triadicExcitationParam_hebbian, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * R₂ ^ 2)]
  have hω_abs : |ω| ≤ 1 := abs_le.mpr hω
  have hR₂_sq : (81 / 50 : ℝ) ≤ 2 * R₂ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma hebbian_triadicR2Formula_eq_integral {R₂ : ℝ} (hR₂ : 9 / 10 ≤ R₂) :
    triadicR2Formula 4 1 (3 * Real.pi / 2) R₂ =
      (2 : ℝ)⁻¹ * ∫ ω in (-1 : ℝ)..1,
        Real.cos (2 * shiftedStablePhase 4 R₂ (3 * Real.pi / 2) ω) := by
  have h1 := abs_le.mp (hebbian_excitation_abs_le hR₂ ⟨by norm_num, le_rfl⟩)
  have h2 := abs_le.mp (hebbian_excitation_abs_le hR₂ ⟨le_rfl, by norm_num⟩)
  have h := continuumR2_shiftedStablePhase_eq_triadicR2Formula (η := 1 / 2) (R₂ := R₂)
    zero_lt_one (by norm_num : (0 : ℝ) < 4) (by linarith) (by norm_num) (by norm_num)
    (by linarith [h1.1]) (by linarith [h2.2])
  rw [continuumHarmonicOrderIntegral_two_twoCluster_uniform zero_lt_one (by norm_num) (by norm_num)
    (continuous_shiftedStablePhase 4 R₂ (3 * Real.pi / 2))] at h
  linarith [show (2 * (1 : ℝ))⁻¹ = (2 : ℝ)⁻¹ by norm_num]

private lemma hebbian_double_cos_shifted (R₂ ω : ℝ) :
    2 * Real.cos (2 * shiftedStablePhase 4 R₂ (3 * Real.pi / 2) ω) ^ 2 - 1 =
      Real.sin (Real.arccos (triadicExcitationParam 4 R₂ (3 * Real.pi / 2) ω)) := by
  set u := Real.arccos (triadicExcitationParam 4 R₂ (3 * Real.pi / 2) ω)
  have harg : 2 * shiftedStablePhase 4 R₂ (3 * Real.pi / 2) ω = (u - Real.pi / 2) / 2 := by
    rw [shiftedStablePhase_apply, stableStationaryPhase_apply]; ring
  have hsq := Real.cos_sq_add_sin_sq ((u - Real.pi / 2) / 2)
  have hadd := Real.cos_add ((u - Real.pi / 2) / 2) ((u - Real.pi / 2) / 2)
  rw [show (u - Real.pi / 2) / 2 + (u - Real.pi / 2) / 2 = u - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two] at hadd
  rw [harg]; nlinarith

private lemma hebbian_triadicR2Formula_lower_gt :
    (9 / 10 : ℝ) < triadicR2Formula 4 1 (3 * Real.pi / 2) (9 / 10) := by
  rw [hebbian_triadicR2Formula_eq_integral le_rfl]
  let c : ℝ → ℝ := fun ω ↦ Real.cos (2 * shiftedStablePhase 4 (9 / 10) (3 * Real.pi / 2) ω)
  have hc_cont : Continuous c := Real.continuous_cos.comp
    (continuous_const.mul (continuous_shiftedStablePhase 4 (9 / 10) (3 * Real.pi / 2)))
  have hpt : ∀ ω ∈ Set.Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) < c ω := by
    intro ω hω
    let Γ := triadicExcitationParam 4 (9 / 10) (3 * Real.pi / 2) ω
    have hΓ_sq : Γ ^ 2 ≤ (50 / 81) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (hebbian_excitation_abs_le le_rfl (Set.Ioo_subset_Icc_self hω)) 2
    have hsin_gt : (7 / 9 : ℝ) < Real.sin (Real.arccos Γ) := by
      rw [Real.sin_arccos, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 9)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hc_nonneg : 0 ≤ c ω := by
      dsimp only [c]
      rw [show 2 * shiftedStablePhase 4 (9 / 10) (3 * Real.pi / 2) ω =
            (Real.arccos Γ - Real.pi / 2) / 2 by
          rw [shiftedStablePhase_apply, stableStationaryPhase_apply]; ring]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.arccos_nonneg Γ, Real.pi_pos],
        by linarith [Real.arccos_le_pi Γ, Real.pi_pos]⟩
    have hdouble := hebbian_double_cos_shifted (9 / 10) ω; nlinarith
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hc_cont.sub continuous_const).intervalIntegrable (-1) 1)
    (fun ω hω ↦ sub_pos.mpr (hpt ω hω)) (by norm_num)
  change 0 < ∫ ω in (-1 : ℝ)..1, (c ω - 9 / 10) at hpos
  rw [intervalIntegral.integral_sub (hc_cont.intervalIntegrable (-1) 1) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hpos; linarith

private lemma hebbian_triadicR2Formula_one_lt :
    triadicR2Formula 4 1 (3 * Real.pi / 2) 1 < 1 := by
  rw [hebbian_triadicR2Formula_eq_integral (by norm_num)]
  let c : ℝ → ℝ := fun ω ↦ Real.cos (2 * shiftedStablePhase 4 1 (3 * Real.pi / 2) ω)
  have hc_cont : Continuous c := Real.continuous_cos.comp
    (continuous_const.mul (continuous_shiftedStablePhase 4 1 (3 * Real.pi / 2)))
  have hlt1 : c 1 < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun heq ↦ ?_
    have hdouble := hebbian_double_cos_shifted 1 1
    have hΓ : triadicExcitationParam 4 1 (3 * Real.pi / 2) 1 = -1 / 2 := by
      rw [triadicExcitationParam_hebbian]; norm_num
    have hsinu : Real.sin (Real.arccos (triadicExcitationParam 4 1 (3 * Real.pi / 2) 1)) = 1 := by
      dsimp only [c] at heq; nlinarith
    have hsq2 := congrArg (fun x : ℝ ↦ x ^ 2) hsinu
    rw [Real.sin_arccos, Real.sq_sqrt (by rw [hΓ]; norm_num), hΓ] at hsq2; norm_num at hsq2
  have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1 : ℝ) < 1) hc_cont.continuousOn continuousOn_const
    (fun ω _ ↦ Real.cos_le_one _) ⟨1, ⟨by norm_num, le_rfl⟩, hlt1⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_lt; linarith

/-- Existence of a self-consistent synchronous plateau order parameter $R_2 \in (9/10, 1)$ at the
standing Hebbian plasticity benchmark $(\Lambda, \Delta, \beta) = (4, 1, 3\pi/2)$:
$$\mathrm{triadicR2Formula}(4, 1, 3\pi/2, R_2) = R_2,$$
with $|\Gamma(\omega)| < 1$ across $[-1, 1]$. -/
theorem exists_hebbian_selfConsistent_R2 :
    ∃ R₂ : ℝ,
      9 / 10 < R₂ ∧
      R₂ < 1 ∧
      triadicR2Formula 4 1 (3 * Real.pi / 2) R₂ = R₂ ∧
      ∀ ω ∈ Set.Icc (-1 : ℝ) 1, |triadicExcitationParam 4 R₂ (3 * Real.pi / 2) ω| < 1 := by
  let f : ℝ → ℝ := fun R₂ ↦ triadicR2Formula 4 1 (3 * Real.pi / 2) R₂ - R₂
  have hf_cont : ContinuousOn f (Set.Icc (9 / 10 : ℝ) 1) := by
    have hden : ∀ R₂ ∈ Set.Icc (9 / 10 : ℝ) 1, (4 * R₂ ^ 2 : ℝ) ≠ 0 := fun R₂ hR₂ ↦ by
      have := hR₂.1; positivity
    have hu1 := Real.continuous_arccos.comp_continuousOn
      ((continuousOn_const (c := -2 * 1 + 4 * Real.cos (3 * Real.pi / 2))).div (by fun_prop) hden)
    have hu2 := Real.continuous_arccos.comp_continuousOn
      ((continuousOn_const (c := 2 * 1 + 4 * Real.cos (3 * Real.pi / 2))).div (by fun_prop) hden)
    dsimp only [f, triadicR2Formula]; fun_prop
  obtain ⟨R₂, hR₂_mem, hR₂_zero⟩ := intermediate_value_Icc' (by norm_num : (9 / 10 : ℝ) ≤ 1)
    hf_cont ⟨(sub_neg.mpr hebbian_triadicR2Formula_one_lt).le,
      (sub_pos.mpr hebbian_triadicR2Formula_lower_gt).le⟩
  refine ⟨R₂,
    lt_of_le_of_ne hR₂_mem.1 fun h ↦ by
      rw [← h] at hR₂_zero; dsimp only [f] at hR₂_zero
      linarith [hebbian_triadicR2Formula_lower_gt],
    lt_of_le_of_ne hR₂_mem.2 fun h ↦ by
      rw [h] at hR₂_zero; dsimp only [f] at hR₂_zero
      linarith [hebbian_triadicR2Formula_one_lt],
    sub_eq_zero.mp hR₂_zero,
    fun ω hω ↦ lt_of_le_of_lt (hebbian_excitation_abs_le hR₂_mem.1 hω) (by norm_num)⟩

end SelfConsistentPlateau

end Papers.arxiv_2311_06039
