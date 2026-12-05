module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.Diffusion.DoobTransform
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import Papers.arxiv_2301_09225.NoiseAndOrnsteinUhlenbeck
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.BrownianMotion.StrongMarkov
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Process.TimeMeasure

/-!
# Stationarity-Reversing Doob $h$-Transforms of Ornstein–Uhlenbeck Processes

Formalizes the stationarity-reversing Doob $h$-transform extension of Section 2
and Section 4.2 / Appendix D of Max-Olivier Hongler and Daniele Rinaldo,
*Skew-Normal Diffusions* (`arXiv:2301.09225 (v4)`, dated 2025-11-19), under standard Lean axioms.

## Main declarations

- **Stationary/repulsive OU densities and backward/forward PDEs**: `ouStationaryPDF`,
  `ouRepulsivePDF`, `ouRepulsivePDF_eq_exp_mul_ouStationaryPDF`, `ouStationaryPDF_kfe`,
  `ouRepulsivePDF_kfe`, `ouSkewBernoulliWeight`, `ouSkewBernoulliWeight_eq_integral`,
  `ouSkewBernoulliWeight_neg_add_pos`, `ouSkewDoobH`, `ouSkewDoobH_backwardPDE`.
- **Skew-normal OU drift, SDE, transition density, weak Dirac limit, and KFE**: `ouSkewDrift`,
  `ouSkewDrift_eq_neg_lam_add_deriv_log`, `ouSkewDrift_eq_add_div_integral`,
  `lipschitzWith_ouSkewDrift`, `ouSkewProcess`, `existsUnique_ouSkewProcess`,
  `stronglyAdapted_ouSkewProcess`, `ouSkewPDF`, `ouSkewPDF_eq_azzalini_ratio`,
  `ouSkewPDF_eq_extendedSkewNormalPDF`, `ouSkewPDF_zero_eq_skewNormalPDF`,
  `integral_ouSkewPDF_eq_one`, `tendsto_integral_ouSkewPDF_nhdsGT`, `ouSkewPDF_kfe`.
- **Pathwise OU process, Gaussian innovations, shift independence, and adaptedness**:
  `stationaryOUProcess`, `stationaryOUProcess_eq_ornsteinUhlenbeckPathwise`,
  `indep_shift_of_isFilteredPreBrownianReal`, `ouInnovation_hasLaw_of_isPreBrownianReal`,
  `ouInnovation_hasLaw_and_indep`, `ouInnovation_hasLaw`, `hasLaw_stationaryOUProcess`,
  `stronglyAdapted_stationaryOUProcess`.

## Source correspondence

- Extends the 1D Doob $h$-transform framework of Sections 2 and 2.1 and the Ornstein–Uhlenbeck
  invariance setup of Section 4.2 / Appendix D of
  `skn_new_version_final.tex`
  (`arXiv:2301.09225 (v4)`, 2025-11-19) to stationarity-reversing OU processes. Companion
  martingale, KL-optimality, censoring, superposition, and repulsive-OU harmonic transform results
  are formalized in `OUMartingaleTransform.lean` and `Theorem4Girsanov.lean`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2301_09225

/-! ### Stationary & repulsive OU densities and linear-drift KFE -/

/-- Stationary OU transition density $P^{(-\lambda)}(x, t \mid x_0, 0)$. -/
@[expose] def ouStationaryPDF (lam x₀ t x : ℝ) : ℝ :=
  gaussianPDFReal (x₀ * rexp (-lam * t)) (ouVarMinus lam t).toNNReal x

/-- Definitional formula for `ouStationaryPDF`. -/
theorem ouStationaryPDF_def (lam x₀ t x : ℝ) : ouStationaryPDF lam x₀ t x =
    gaussianPDFReal (x₀ * rexp (-lam * t)) (ouVarMinus lam t).toNNReal x := rfl

/-- Repulsive OU transition density $P^{(+\lambda)}(x, t \mid x_0, 0)$. -/
@[expose] def ouRepulsivePDF (lam x₀ t x : ℝ) : ℝ :=
  gaussianPDFReal (ouSkewMeanPlus lam x₀ t) (ouSkewVarPlus lam t).toNNReal x

/-- Definitional formula for `ouRepulsivePDF`. -/
theorem ouRepulsivePDF_def (lam x₀ t x : ℝ) : ouRepulsivePDF lam x₀ t x =
    gaussianPDFReal (ouSkewMeanPlus lam x₀ t) (ouSkewVarPlus lam t).toNNReal x := rfl

/-- Fundamental stationary-to-repulsive OU density tilting identity. -/
theorem ouRepulsivePDF_eq_exp_mul_ouStationaryPDF {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (x₀ x : ℝ) : ouRepulsivePDF lam x₀ t x =
      rexp (-lam * t) * rexp (lam * (x ^ 2 - x₀ ^ 2)) * ouStationaryPDF lam x₀ t x := by
  have hv_m := ouVarMinus_pos hlam ht; have hv_p := ouSkewVarPlus_pos hlam ht
  have hv_eq : ouSkewVarPlus lam t = rexp (2 * lam * t) * ouVarMinus lam t :=
    ouSkewVarPlus_eq_exp_mul_ouVarMinus lam t
  have hcoe_m : ((ouVarMinus lam t).toNNReal : ℝ) = ouVarMinus lam t :=
    Real.coe_toNNReal _ hv_m.le
  have hcoe_p : ((ouSkewVarPlus lam t).toNNReal : ℝ) = ouSkewVarPlus lam t :=
    Real.coe_toNNReal _ hv_p.le
  rw [ouRepulsivePDF_def, ouStationaryPDF_def, gaussianPDFReal_def, gaussianPDFReal_def, hcoe_m,
    hcoe_p, ouSkewMeanPlus_def]
  have hpref : (√(2 * π * ouSkewVarPlus lam t))⁻¹ =
      rexp (-lam * t) * (√(2 * π * ouVarMinus lam t))⁻¹ := by
    have h2 : rexp (2 * lam * t) = rexp (lam * t) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
    rw [hv_eq, h2, show 2 * π * (rexp (lam * t) ^ 2 * ouVarMinus lam t) =
      rexp (lam * t) ^ 2 * (2 * π * ouVarMinus lam t) by ring, sqrt_mul (sq_nonneg _),
      sqrt_sq (exp_pos _).le, mul_inv, ← exp_neg, show -(lam * t) = -lam * t by ring]
  have hexp : -(x - x₀ * rexp (lam * t)) ^ 2 / (2 * ouSkewVarPlus lam t) =
      lam * (x ^ 2 - x₀ ^ 2) + -(x - x₀ * rexp (-lam * t)) ^ 2 / (2 * ouVarMinus lam t) := by
    have hexp_eq : 2 * lam * ouSkewVarPlus lam t = rexp (2 * lam * t) - 1 := by
      rw [ouSkewVarPlus_def]; field_simp [hlam.ne']
    have h2lam :
        (rexp (2 * lam * t) - 1) / (rexp (2 * lam * t) * (2 * ouVarMinus lam t)) = lam := by
      rw [← hexp_eq, hv_eq]; field_simp [hlam.ne', hv_m.ne', (exp_pos (2 * lam * t)).ne']
    have hsq1 : rexp (lam * t) ^ 2 = rexp (2 * lam * t) := by rw [← exp_nat_mul]; congr 1; ring
    have hepm : rexp (lam * t) * rexp (-lam * t) = 1 := by
      rw [← exp_add, show lam * t + -lam * t = 0 by ring, exp_zero]
    have hsq : rexp (2 * lam * t) * (x - x₀ * rexp (-lam * t)) ^ 2 =
        (rexp (lam * t) * x - x₀) ^ 2 := by
      rw [← hsq1, ← mul_pow]; congr 1; linear_combination -x₀ * hepm
    have hnum : -(x - x₀ * rexp (lam * t)) ^ 2 =
        (rexp (2 * lam * t) - 1) * (x ^ 2 - x₀ ^ 2) -
          rexp (2 * lam * t) * (x - x₀ * rexp (-lam * t)) ^ 2 := by
      rw [hsq]; linear_combination (x ^ 2 - x₀ ^ 2) * hsq1
    calc -(x - x₀ * rexp (lam * t)) ^ 2 / (2 * ouSkewVarPlus lam t)
        = ((rexp (2 * lam * t) - 1) * (x ^ 2 - x₀ ^ 2) -
            rexp (2 * lam * t) * (x - x₀ * rexp (-lam * t)) ^ 2) /
          (rexp (2 * lam * t) * (2 * ouVarMinus lam t)) := by rw [hnum, hv_eq]; ring
      _ = (rexp (2 * lam * t) - 1) / (rexp (2 * lam * t) * (2 * ouVarMinus lam t)) *
            (x ^ 2 - x₀ ^ 2) +
          -(x - x₀ * rexp (-lam * t)) ^ 2 / (2 * ouVarMinus lam t) := by
            field_simp [hv_m.ne', (exp_pos (2 * lam * t)).ne']; ring
      _ = lam * (x ^ 2 - x₀ ^ 2) + -(x - x₀ * rexp (-lam * t)) ^ 2 / (2 * ouVarMinus lam t) := by
            rw [h2lam]
  dsimp only
  rw [hpref, hexp, exp_add]; ring

private lemma kfe_linearDrift_gaussianPDFReal {c x t : ℝ} (m v : ℝ → ℝ)
    (hm : HasDerivAt m (c * m t) t) (hv : HasDerivAt v (2 * c * v t + 1) t)
    (hv_nhds : ∀ᶠ s in 𝓝 t, 0 < v s) :
    kolmogorovForwardUnitOp (fun _ y ↦ c * y)
      (fun s y ↦ gaussianPDFReal (m s) (v s).toNNReal y) t x = 0 := by
  have hvt : 0 < v t := hv_nhds.self_of_nhds
  let p : ℝ → ℝ → ℝ := fun s y ↦ (√(2 * π * v s))⁻¹ * rexp (-(y - m s) ^ 2 / (2 * v s))
  have hp_x : ∀ y : ℝ, p t y = gaussianPDFReal (m t) (v t).toNNReal y := fun y ↦ by
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ hvt.le]
  have hA : HasDerivAt (fun s ↦ (√(2 * π * v s))⁻¹)
      (-(2 * c * v t + 1) / (2 * v t) * (√(2 * π * v t))⁻¹) t := by
    have hv2π : HasDerivAt (fun s ↦ 2 * π * v s) (2 * π * (2 * c * v t + 1)) t :=
      hv.const_mul (2 * π)
    have hs1 := ((Real.hasDerivAt_sqrt (by positivity)).comp t hv2π).inv
      (sqrt_pos.mpr (by positivity)).ne'
    refine hs1.congr_deriv ?_
    dsimp only [Function.comp_apply]
    field_simp [hvt.ne', pi_ne_zero, (sqrt_pos.mpr (by positivity : 0 < 2 * π * v t)).ne']
    rw [sq_sqrt (by positivity : 0 ≤ 2 * π * v t)]
  have hB : HasDerivAt (fun s ↦ rexp (-(x - m s) ^ 2 / (2 * v s)))
      (rexp (-(x - m t) ^ 2 / (2 * v t)) *
        ((c * m t * (x - m t) / v t) +
          (2 * c * v t + 1) * (x - m t) ^ 2 / (2 * v t ^ 2))) t := by
    have hnum : HasDerivAt (fun s ↦ -(x - m s) ^ 2) (2 * (x - m t) * (c * m t)) t := by
      have hsub : HasDerivAt (fun s ↦ x - m s) (-(c * m t)) t :=
        ((hasDerivAt_const t x).sub hm).congr_deriv (by simp)
      exact (hsub.pow 2).neg.congr_deriv (by ring)
    have hv2 : HasDerivAt (fun s ↦ 2 * v s) (2 * (2 * c * v t + 1)) t := hv.const_mul 2
    have hq : HasDerivAt (fun s ↦ -(x - m s) ^ 2 / (2 * v s))
        ((c * m t * (x - m t) / v t) +
          (2 * c * v t + 1) * (x - m t) ^ 2 / (2 * v t ^ 2)) t :=
      (hnum.div hv2 (by positivity)).congr_deriv (by field_simp [hvt.ne']; ring)
    exact hq.exp
  have hpt : HasDerivAt (fun s ↦ p s x)
      (p t x * (-(2 * c * v t + 1) / (2 * v t) + c * m t * (x - m t) / v t +
        (2 * c * v t + 1) * (x - m t) ^ 2 / (2 * v t ^ 2))) t :=
    (hA.mul hB).congr_deriv (by dsimp only [p]; ring)
  have hpt_f : HasDerivAt (fun s ↦ gaussianPDFReal (m s) (v s).toNNReal x)
      (p t x * (-(2 * c * v t + 1) / (2 * v t) + c * m t * (x - m t) / v t +
        (2 * c * v t + 1) * (x - m t) ^ 2 / (2 * v t ^ 2))) t :=
    hpt.congr_of_eventuallyEq (hv_nhds.mono fun s hs ↦ by
      dsimp only; rw [gaussianPDFReal_def, Real.coe_toNNReal _ hs.le])
  have hpx : ∀ y : ℝ, HasDerivAt (p t) (-(y - m t) / v t * p t y) y := fun y ↦ by
    have hE : HasDerivAt (fun r ↦ -(r - m t) ^ 2 / (2 * v t)) (-(y - m t) / v t) y :=
      ((((hasDerivAt_id' y).sub_const (m t)).pow 2).neg.div_const (2 * v t)).congr_deriv
        (by field_simp [hvt.ne']; ring)
    exact ((hasDerivAt_const y (√(2 * π * v t))⁻¹).mul hE.exp).congr_deriv
      (by dsimp only [p]; ring)
  have hpxx : HasDerivAt (deriv (fun y ↦ gaussianPDFReal (m t) (v t).toNNReal y))
      ((-(1 / v t) + (x - m t) ^ 2 / v t ^ 2) * p t x) x := by
    have hfun : deriv (fun y ↦ gaussianPDFReal (m t) (v t).toNNReal y) =
        fun y ↦ -(y - m t) / v t * p t y := funext fun y ↦ by
      rw [show (fun r ↦ gaussianPDFReal (m t) (v t).toNNReal r) = p t from funext fun r ↦
        (hp_x r).symm]
      exact (hpx y).deriv
    rw [hfun]
    have hd1 : HasDerivAt (fun y ↦ -(y - m t) / v t) (-(1 / v t)) x :=
      ((((hasDerivAt_id' x).sub_const (m t)).neg).div_const (v t)).congr_deriv (by ring)
    exact (hd1.mul (hpx x)).congr_deriv (by ring)
  have hflux : HasDerivAt (fun y ↦ c * y * gaussianPDFReal (m t) (v t).toNNReal y)
      ((c - c * x * (x - m t) / v t) * p t x) x := by
    have hfun : (fun y ↦ c * y * gaussianPDFReal (m t) (v t).toNNReal y) =
        fun y ↦ c * y * p t y := funext fun y ↦ by rw [← hp_x y]
    rw [hfun]
    have hlin : HasDerivAt (fun y ↦ c * y) c x :=
      ((hasDerivAt_id' x).const_mul c).congr_deriv (by ring)
    exact (hlin.mul (hpx x)).congr_deriv (by field_simp [hvt.ne']; ring)
  rw [kolmogorovForwardUnitOp_apply, hpt_f.deriv, hflux.deriv, hpxx.deriv]
  field_simp [hvt.ne']; ring

/-- Forward Fokker–Planck equation for `ouStationaryPDF`. -/
theorem ouStationaryPDF_kfe {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kolmogorovForwardUnitOp (fun _ y ↦ -lam * y) (ouStationaryPDF lam x₀) t x = 0 := by
  have hm : HasDerivAt (fun s ↦ x₀ * rexp (-lam * s)) (-lam * (x₀ * rexp (-lam * t))) t := by
    have he := ((hasDerivAt_id' t).const_mul (-lam)).exp
    exact (he.const_mul x₀).congr_deriv (by ring)
  have hv : HasDerivAt (ouVarMinus lam) (2 * (-lam) * ouVarMinus lam t + 1) t := by
    have he : HasDerivAt (fun s ↦ rexp (-2 * lam * s)) (-2 * lam * rexp (-2 * lam * t)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (-2 * lam)).exp
      exact h1.congr_deriv (by ring)
    refine (((hasDerivAt_const t 1).sub he).div_const (2 * lam)).congr_deriv ?_
    rw [ouVarMinus_def]; field_simp [hlam.ne']; ring
  have hnhds : ∀ᶠ s in 𝓝 t, 0 < ouVarMinus lam s :=
    Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ ouVarMinus_pos hlam hs
  change kolmogorovForwardUnitOp (fun _ y ↦ -lam * y)
    (fun s y ↦ gaussianPDFReal (x₀ * rexp (-lam * s)) (ouVarMinus lam s).toNNReal y) t x = 0
  exact kfe_linearDrift_gaussianPDFReal (fun s ↦ x₀ * rexp (-lam * s)) (ouVarMinus lam) hm hv
    hnhds

/-- Forward Fokker–Planck equation for `ouRepulsivePDF`. -/
theorem ouRepulsivePDF_kfe {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kolmogorovForwardUnitOp (fun _ y ↦ lam * y) (ouRepulsivePDF lam x₀) t x = 0 := by
  have hm : HasDerivAt (ouSkewMeanPlus lam x₀) (lam * ouSkewMeanPlus lam x₀ t) t := by
    have he := ((hasDerivAt_id' t).const_mul lam).exp
    exact (he.const_mul x₀).congr_deriv (by rw [ouSkewMeanPlus_def]; ring)
  have hv : HasDerivAt (ouSkewVarPlus lam) (2 * lam * ouSkewVarPlus lam t + 1) t := by
    have he : HasDerivAt (fun s ↦ rexp (2 * lam * s)) (2 * lam * rexp (2 * lam * t)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (2 * lam)).exp
      exact h1.congr_deriv (by ring)
    refine ((he.sub_const 1).div_const (2 * lam)).congr_deriv ?_
    rw [ouSkewVarPlus_def]; field_simp [hlam.ne']; ring
  have hnhds : ∀ᶠ s in 𝓝 t, 0 < ouSkewVarPlus lam s :=
    Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ ouSkewVarPlus_pos hlam hs
  change kolmogorovForwardUnitOp (fun _ y ↦ lam * y)
    (fun s y ↦ gaussianPDFReal (ouSkewMeanPlus lam x₀ s) (ouSkewVarPlus lam s).toNNReal y) t x = 0
  exact kfe_linearDrift_gaussianPDFReal (ouSkewMeanPlus lam x₀) (ouSkewVarPlus lam) hm hv hnhds

/-! ### Bernoulli weights, Doob $h$-function, and backward PDE -/

/-- Bernoulli mixing weight $p_\pm(\lambda, x) = \Phi(\mathrm{sgn}\sqrt{2\lambda}\,x)$ for the
stationarity-reversing OU superposition. -/
@[expose] def ouSkewBernoulliWeight (sgn lam x : ℝ) : ℝ :=
  stdGaussianCDF (sgn * √(2 * lam) * x)

/-- Definitional formula for `ouSkewBernoulliWeight`. -/
theorem ouSkewBernoulliWeight_def (sgn lam x : ℝ) :
    ouSkewBernoulliWeight sgn lam x = stdGaussianCDF (sgn * √(2 * lam) * x) := rfl

/-- Integral representation of `ouSkewBernoulliWeight` over `Iic (sgn * x)`. -/
theorem ouSkewBernoulliWeight_eq_integral {lam : ℝ} (hlam : 0 < lam) (sgn x : ℝ) :
    ouSkewBernoulliWeight sgn lam x = (√lam / √π) * ∫ s in Iic (sgn * x), rexp (-lam * s ^ 2) := by
  have h2lam : 0 < √(2 * lam) := sqrt_pos.mpr (by positivity)
  have hsub : ∫ s in Iic (sgn * x), rexp (-lam * s ^ 2) =
      (√(2 * lam))⁻¹ * ∫ u in Iic (sgn * √(2 * lam) * x), rexp (-u ^ 2 / 2) := by
    have him : Set.Iic (sgn * x) = (fun s : ℝ ↦ √(2 * lam) * s) ⁻¹'
        Set.Iic (sgn * √(2 * lam) * x) := by
      ext s; simp only [Set.mem_preimage, Set.mem_Iic]
      rw [show sgn * √(2 * lam) * x = √(2 * lam) * (sgn * x) by ring,
        mul_le_mul_iff_right₀ h2lam]
    have hpt : (fun s : ℝ ↦ rexp (-lam * s ^ 2)) =
        fun s ↦ (fun u : ℝ ↦ rexp (-u ^ 2 / 2)) (√(2 * lam) * s) := funext fun s ↦ by
      dsimp only
      rw [mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * lam)]
      congr 1; ring
    rw [hpt, ← MeasureTheory.integral_indicator measurableSet_Iic, him,
      show (Set.preimage _ _).indicator _ =
        fun s ↦ (Set.Iic (sgn * √(2 * lam) * x)).indicator
          (fun u ↦ rexp (-u ^ 2 / 2)) (√(2 * lam) * s) from rfl,
      Measure.integral_comp_mul_left (fun u ↦ (Set.Iic (sgn * √(2 * lam) * x)).indicator
        (fun w ↦ rexp (-w ^ 2 / 2)) u) √(2 * lam),
      smul_eq_mul, abs_of_pos (inv_pos.mpr h2lam),
      MeasureTheory.integral_indicator measurableSet_Iic]
  rw [ouSkewBernoulliWeight_def, stdGaussianCDF_eq_integral_Iic, hsub]
  have hcon : ∫ u in Iic (sgn * √(2 * lam) * x), stdGaussianPDF u =
      (√(2 * π))⁻¹ * ∫ u in Iic (sgn * √(2 * lam) * x), rexp (-u ^ 2 / 2) := by
    simp_rw [stdGaussianPDF_eq]; exact integral_const_mul _ _
  rw [hcon, sqrt_mul zero_le_two lam, sqrt_mul zero_le_two π]
  field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr hlam).ne', (sqrt_pos.mpr pi_pos).ne']

/-- Sum identity `ouSkewBernoulliWeight (-1) lam x + ouSkewBernoulliWeight 1 lam x = 1`. -/
theorem ouSkewBernoulliWeight_neg_add_pos (lam x : ℝ) :
    ouSkewBernoulliWeight (-1) lam x + ouSkewBernoulliWeight 1 lam x = 1 := by
  rw [ouSkewBernoulliWeight_def, ouSkewBernoulliWeight_def,
    show (-1 : ℝ) * √(2 * lam) * x = -(1 * √(2 * lam) * x) by ring, add_comm]
  exact stdGaussianCDF_add_neg _

/-- Strict `(0, 1)` bounds for `ouSkewBernoulliWeight`. -/
theorem ouSkewBernoulliWeight_mem_Ioo (sgn lam x : ℝ) :
    ouSkewBernoulliWeight sgn lam x ∈ Ioo 0 1 :=
  ⟨stdGaussianCDF_pos _, stdGaussianCDF_lt_one _⟩

/-- Midpoint value `ouSkewBernoulliWeight sgn lam 0 = 1 / 2`. -/
@[simp, grind =]
theorem ouSkewBernoulliWeight_zero (sgn lam : ℝ) :
    ouSkewBernoulliWeight sgn lam 0 = 1 / 2 := by
  rw [ouSkewBernoulliWeight_def, mul_zero, stdGaussianCDF_zero]

/-- Stationarity-reversing Doob $h$-transform function
$h_\pm^\lambda(t, x) = e^{-\lambda t} e^{\lambda x^2} \Phi(\mathrm{sgn}\sqrt{2\lambda}\,x)$. -/
@[expose] def ouSkewDoobH (sgn lam t x : ℝ) : ℝ :=
  rexp (-lam * t) * rexp (lam * x ^ 2) * stdGaussianCDF (sgn * √(2 * lam) * x)

/-- Definitional formula for `ouSkewDoobH`. -/
theorem ouSkewDoobH_def (sgn lam t x : ℝ) : ouSkewDoobH sgn lam t x =
    rexp (-lam * t) * rexp (lam * x ^ 2) * stdGaussianCDF (sgn * √(2 * lam) * x) := rfl

/-- Integral representation of `ouSkewDoobH` over `Iic (sgn * x)`. -/
theorem ouSkewDoobH_eq_integral {lam : ℝ} (hlam : 0 < lam) (sgn t x : ℝ) :
    ouSkewDoobH sgn lam t x =
      rexp (-lam * t) * rexp (lam * x ^ 2) * (√lam / √π) *
        ∫ s in Iic (sgn * x), rexp (-lam * s ^ 2) := by
  rw [ouSkewDoobH_def, ← ouSkewBernoulliWeight_def, ouSkewBernoulliWeight_eq_integral hlam]
  ring

/-- Strict positivity of `ouSkewDoobH`. -/
theorem ouSkewDoobH_pos (sgn lam t x : ℝ) : 0 < ouSkewDoobH sgn lam t x :=
  mul_pos (mul_pos (exp_pos _) (exp_pos _)) (stdGaussianCDF_pos _)

/-- Nonnegativity of `ouSkewDoobH`. -/
theorem ouSkewDoobH_nonneg (sgn lam t x : ℝ) : 0 ≤ ouSkewDoobH sgn lam t x :=
  (ouSkewDoobH_pos sgn lam t x).le

/-- Nonvanishing of `ouSkewDoobH`. -/
theorem ouSkewDoobH_ne_zero (sgn lam t x : ℝ) : ouSkewDoobH sgn lam t x ≠ 0 :=
  (ouSkewDoobH_pos sgn lam t x).ne'

/-- Borel measurability of `ouSkewDoobH sgn lam t` in space. -/
theorem measurable_ouSkewDoobH (sgn lam t : ℝ) : Measurable (ouSkewDoobH sgn lam t) :=
  (measurable_const.mul ((measurable_const.mul (measurable_id.pow_const 2)).exp)).mul
    (continuous_stdGaussianCDF.measurable.comp (by fun_prop))

private lemma hasDerivAt_ouSkewDoobH_spatial {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) (t x : ℝ) :
    HasDerivAt (ouSkewDoobH sgn lam t)
      (2 * lam * x * ouSkewDoobH sgn lam t x + sgn * √(lam / π) * rexp (-lam * t)) x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hg1 : HasDerivAt (fun y : ℝ ↦ rexp (lam * y ^ 2)) (2 * lam * x * rexp (lam * x ^ 2)) x :=
    (((hasDerivAt_id' x).pow 2).const_mul lam).exp.congr_deriv (by
      simp only [Pi.pow_apply]; ring)
  have hg2 : HasDerivAt (fun y : ℝ ↦ stdGaussianCDF (sgn * √(2 * lam) * y))
      (sgn * √(2 * lam) * stdGaussianPDF (sgn * √(2 * lam) * x)) x :=
    ((hasDerivAt_stdGaussianCDF _).comp x
      ((hasDerivAt_id' x).const_mul (sgn * √(2 * lam)))).congr_deriv (by ring)
  have he : rexp (lam * x ^ 2) * stdGaussianPDF (sgn * √(2 * lam) * x) = (√(2 * π))⁻¹ := by
    rw [stdGaussianPDF_eq, mul_pow, mul_pow, hsgn2, one_mul,
      sq_sqrt (by positivity : 0 ≤ 2 * lam)]
    have hmul : rexp (lam * x ^ 2) * rexp (-(2 * lam * x ^ 2) / 2) = 1 := by
      rw [← exp_add, show lam * x ^ 2 + -(2 * lam * x ^ 2) / 2 = 0 by ring, exp_zero]
    rw [mul_left_comm, hmul, mul_one]
  have hprod : HasDerivAt (fun y : ℝ ↦ rexp (-lam * t) *
        (rexp (lam * y ^ 2) * stdGaussianCDF (sgn * √(2 * lam) * y)))
      (2 * lam * x * ouSkewDoobH sgn lam t x + sgn * √(lam / π) * rexp (-lam * t)) x := by
    refine ((hg1.mul hg2).const_mul (rexp (-lam * t))).congr_deriv ?_
    have hrt : √(2 * lam) * (√(2 * π))⁻¹ = √(lam / π) := by
      rw [sqrt_mul zero_le_two lam, sqrt_mul zero_le_two π, sqrt_div hlam.le]
      field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr pi_pos).ne']
    calc rexp (-lam * t) * ((2 * lam * x * rexp (lam * x ^ 2)) *
          stdGaussianCDF (sgn * √(2 * lam) * x) +
          rexp (lam * x ^ 2) * (sgn * √(2 * lam) * stdGaussianPDF (sgn * √(2 * lam) * x)))
        = 2 * lam * x * (rexp (-lam * t) * rexp (lam * x ^ 2) *
            stdGaussianCDF (sgn * √(2 * lam) * x)) +
            sgn * (√(2 * lam) * (rexp (lam * x ^ 2) * stdGaussianPDF (sgn * √(2 * lam) * x))) *
            rexp (-lam * t) := by ring
      _ = 2 * lam * x * ouSkewDoobH sgn lam t x + sgn * √(lam / π) * rexp (-lam * t) := by
          rw [he, hrt, ouSkewDoobH_def]
  exact hprod.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    dsimp only; rw [ouSkewDoobH_def]; ring)

/-- Exact backward Kolmogorov PDE $(\partial_t - \lambda x \partial_x + \frac{1}{2}\partial_{xx})
h_\pm^\lambda = 0$. -/
theorem ouSkewDoobH_backwardPDE {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) (t x : ℝ) :
    backwardDiffusionOp (fun _ y ↦ -lam * y) (fun _ _ ↦ 1) (ouSkewDoobH sgn lam) t x = 0 := by
  have ht : HasDerivAt (fun s ↦ ouSkewDoobH sgn lam s x) (-lam * ouSkewDoobH sgn lam t x) t := by
    have he := (((hasDerivAt_id' t).const_mul (-lam)).exp).mul_const
      (rexp (lam * x ^ 2) * stdGaussianCDF (sgn * √(2 * lam) * x))
    refine (he.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only; rw [ouSkewDoobH_def]; ring)
    rw [ouSkewDoobH_def]; ring
  have hx := hasDerivAt_ouSkewDoobH_spatial hlam hsgn t x
  have hxx : HasDerivAt (deriv (ouSkewDoobH sgn lam t))
      (2 * lam * ouSkewDoobH sgn lam t x + 2 * lam * x * deriv (ouSkewDoobH sgn lam t) x) x := by
    have hfun : deriv (ouSkewDoobH sgn lam t) = fun y ↦
        2 * lam * y * ouSkewDoobH sgn lam t y + sgn * √(lam / π) * rexp (-lam * t) :=
      funext fun y ↦ (hasDerivAt_ouSkewDoobH_spatial hlam hsgn t y).deriv
    rw [hfun]
    have hd := (((hasDerivAt_id' x).const_mul (2 * lam)).mul hx).add_const
      (sgn * √(lam / π) * rexp (-lam * t))
    exact hd.congr_deriv (by ring)
  rw [backwardDiffusionOp_apply, ht.deriv, hxx.deriv, mul_one]; ring

/-! ### Skew-normal OU drift, SDE, transition density, ESN form, and KFE -/

/-- Drift $\mu_\pm^\lambda(x) = \lambda x + \mathrm{sgn}\sqrt{2\lambda}\,
r(\mathrm{sgn}\sqrt{2\lambda}\,x)$ of the stationarity-reversing skew-normal OU diffusion. -/
@[expose] def ouSkewDrift (sgn lam x : ℝ) : ℝ :=
  lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x)

/-- Definitional formula for `ouSkewDrift`. -/
theorem ouSkewDrift_def (sgn lam x : ℝ) : ouSkewDrift sgn lam x =
    lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x) := rfl

/-- Exact Doob drift identity $-\lambda x + \partial_x \log h_\pm^\lambda(t, x) =
\mu_\pm^\lambda(x)$. -/
theorem ouSkewDrift_eq_neg_lam_add_deriv_log {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) (t x : ℝ) :
    -lam * x + deriv (fun y ↦ Real.log (ouSkewDoobH sgn lam t y)) x =
      ouSkewDrift sgn lam x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hx := hasDerivAt_ouSkewDoobH_spatial hlam hsgn t x
  have hlog : deriv (fun y ↦ Real.log (ouSkewDoobH sgn lam t y)) x =
      (2 * lam * x * ouSkewDoobH sgn lam t x + sgn * √(lam / π) * rexp (-lam * t)) /
        ouSkewDoobH sgn lam t x := (hx.log (ouSkewDoobH_ne_zero sgn lam t x)).deriv
  have hratio : sgn * √(lam / π) * rexp (-lam * t) / ouSkewDoobH sgn lam t x =
      sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x) := by
    rw [ouSkewDoobH_def, inverseMillsRatio_def, stdGaussianPDF_eq, mul_pow, mul_pow, hsgn2,
      one_mul, sq_sqrt (by positivity : 0 ≤ 2 * lam)]
    have hexp : rexp (lam * x ^ 2) * rexp (-(2 * lam * x ^ 2) / 2) = 1 := by
      rw [← exp_add, show lam * x ^ 2 + -(2 * lam * x ^ 2) / 2 = 0 by ring, exp_zero]
    have hexp' : rexp (lam * x ^ 2) * rexp (-(lam * x ^ 2)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [sqrt_div hlam.le, sqrt_mul zero_le_two lam, sqrt_mul zero_le_two π]
    field_simp [(exp_pos (-lam * t)).ne', (exp_pos (lam * x ^ 2)).ne',
      (stdGaussianCDF_pos _).ne', (sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr pi_pos).ne',
      (sqrt_pos.mpr hlam).ne']
    rw [show sgn * rexp (lam * x ^ 2) * rexp (-(lam * x ^ 2)) =
      sgn * (rexp (lam * x ^ 2) * rexp (-(lam * x ^ 2))) by ring, hexp', mul_one]
  rw [hlog, add_div, mul_div_cancel_right₀ _ (ouSkewDoobH_ne_zero sgn lam t x), hratio,
    ouSkewDrift_def]
  ring

/-- Integral representation $\lambda x + \mathrm{sgn}\,e^{-\lambda x^2} /
\int_{-\infty}^{\mathrm{sgn}\,x} e^{-\lambda s^2}\,\mathrm{d}s$ for `ouSkewDrift`. -/
theorem ouSkewDrift_eq_add_div_integral {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) (x : ℝ) :
    lam * x + sgn * rexp (-lam * x ^ 2) / ∫ s in Iic (sgn * x), rexp (-lam * s ^ 2) =
      ouSkewDrift sgn lam x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hden := ouSkewBernoulliWeight_eq_integral hlam sgn x
  rw [ouSkewBernoulliWeight_def] at hden
  have hint_pos : 0 < ∫ s in Iic (sgn * x), rexp (-lam * s ^ 2) := by
    have h1 := stdGaussianCDF_pos (sgn * √(2 * lam) * x)
    rw [hden] at h1
    exact (mul_pos_iff_of_pos_left (div_pos (sqrt_pos.mpr hlam) (sqrt_pos.mpr pi_pos))).mp h1
  rw [ouSkewDrift_def, inverseMillsRatio_def, stdGaussianPDF_eq, mul_pow, mul_pow, hsgn2,
    one_mul, sq_sqrt (by positivity : 0 ≤ 2 * lam), hden,
    show -(2 * lam * x ^ 2) / 2 = -lam * x ^ 2 by ring, sqrt_mul zero_le_two lam,
    sqrt_mul zero_le_two π]
  field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr pi_pos).ne',
    (sqrt_pos.mpr hlam).ne', hint_pos.ne']

/-- Global `3 * lam`-Lipschitz bound for `ouSkewDrift sgn lam`. -/
theorem lipschitzWith_ouSkewDrift {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    LipschitzWith ⟨3 * lam, by positivity⟩ (ouSkewDrift sgn lam) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have h1 := abs_inverseMillsRatio_sub_le (sgn * √(2 * lam) * x) (sgn * √(2 * lam) * y)
    have h2 : |sgn * √(2 * lam)| * |sgn * √(2 * lam) * x - sgn * √(2 * lam) * y| =
        2 * lam * |x - y| := by
      rw [← mul_sub, abs_mul, abs_mul, abs_mul]
      calc |sgn| * |√(2 * lam)| * (|sgn| * |√(2 * lam)| * |x - y|)
          = |sgn| ^ 2 * |√(2 * lam)| ^ 2 * |x - y| := by ring
        _ = (sgn ^ 2) * (√(2 * lam)) ^ 2 * |x - y| := by rw [sq_abs, sq_abs]
        _ = 2 * lam * |x - y| := by rw [hsgn2, one_mul, sq_sqrt (by positivity : 0 ≤ 2 * lam)]
    rw [Real.dist_eq, Real.dist_eq, ouSkewDrift_def, ouSkewDrift_def,
      show lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x) -
          (lam * y + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * y)) =
        lam * (x - y) + sgn * √(2 * lam) * (inverseMillsRatio (sgn * √(2 * lam) * x) -
          inverseMillsRatio (sgn * √(2 * lam) * y)) by ring]
    calc |lam * (x - y) + sgn * √(2 * lam) * (inverseMillsRatio (sgn * √(2 * lam) * x) -
          inverseMillsRatio (sgn * √(2 * lam) * y))|
        ≤ |lam * (x - y)| + |sgn * √(2 * lam) * (inverseMillsRatio (sgn * √(2 * lam) * x) -
            inverseMillsRatio (sgn * √(2 * lam) * y))| := abs_add_le _ _
      _ = lam * |x - y| + |sgn * √(2 * lam)| * |inverseMillsRatio (sgn * √(2 * lam) * x) -
            inverseMillsRatio (sgn * √(2 * lam) * y)| := by
          rw [abs_mul, abs_of_pos hlam, abs_mul]
      _ ≤ lam * |x - y| + |sgn * √(2 * lam)| *
            |sgn * √(2 * lam) * x - sgn * √(2 * lam) * y| := by
          gcongr
      _ = (3 * lam) * |x - y| := by rw [h2]; ring

/-- Joint continuity of `(t, x) ↦ ouSkewDrift sgn lam x` on `[0, T₀] × ℝ`. -/
theorem continuousOn_ouSkewDrift (sgn lam T₀ : ℝ) :
    ContinuousOn (Function.uncurry (fun (_ : ℝ) x ↦ ouSkewDrift sgn lam x)) (Icc 0 T₀ ×ˢ univ) :=
  ((continuous_const.mul continuous_snd).add
    (continuous_const.mul (continuous_inverseMillsRatio.comp
      (continuous_const.mul continuous_snd)))).continuousOn

/-- Canonical pathwise solution to the stationarity-reversing OU skew-normal SDE on $[0, T_0]$. -/
@[expose] def ouSkewProcess (sgn lam T₀ x₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  timeInhomogSDESolution (fun _ x ↦ ouSkewDrift sgn lam x) T₀ x₀ w t

/-- Definitional formula for `ouSkewProcess`. -/
theorem ouSkewProcess_def (sgn lam T₀ x₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    ouSkewProcess sgn lam T₀ x₀ w t =
      timeInhomogSDESolution (fun _ x ↦ ouSkewDrift sgn lam x) T₀ x₀ w t := rfl

/-- Pathwise existence and uniqueness on `[0, T₀]` for `ouSkewProcess`. -/
theorem existsUnique_ouSkewProcess {sgn lam T₀ : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) (hT₀ : 0 ≤ T₀) (x₀ : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 T₀)) :
    SolvesTimeInhomogAdditiveSDE (fun _ x ↦ ouSkewDrift sgn lam x) T₀ x₀ w
        (ouSkewProcess sgn lam T₀ x₀ w) ∧
      ∀ X' : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (fun _ x ↦ ouSkewDrift sgn lam x) T₀ x₀ w X' →
        EqOn X' (ouSkewProcess sgn lam T₀ x₀ w) (Icc 0 T₀) :=
  ⟨solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution hT₀ (continuousOn_ouSkewDrift sgn lam T₀)
      (fun _ _ ↦ lipschitzWith_ouSkewDrift hlam hsgn) hw,
    fun _ hX' ↦ eqOn_of_solvesTimeInhomogAdditiveSDE hT₀ (continuousOn_ouSkewDrift sgn lam T₀)
      (fun _ _ ↦ lipschitzWith_ouSkewDrift hlam hsgn) hX'
      (solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution hT₀ (continuousOn_ouSkewDrift sgn lam T₀)
        (fun _ _ ↦ lipschitzWith_ouSkewDrift hlam hsgn) hw)⟩

/-- Filtration measurability of `ouSkewProcess` at time `t ∈ [0, T₀]`. -/
theorem stronglyAdapted_ouSkewProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {sgn lam x₀ : ℝ} {T₀ : ℝ≥0} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w)
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ w s.toNNReal ω) (Icc 0 (T₀ : ℝ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T₀ : ℝ)) :
    Measurable[ℱ t.toNNReal]
      (fun ω ↦ ouSkewProcess sgn lam (T₀ : ℝ) x₀ (fun s ↦ w s.toNNReal ω) t) :=
  stronglyAdapted_timeInhomogSDESolution (continuousOn_ouSkewDrift sgn lam (T₀ : ℝ))
    (fun _ _ ↦ lipschitzWith_ouSkewDrift hlam hsgn) hw_adap hw_cont ht

/-- Transition probability density $Q_\pm^\lambda(x, t \mid x_0, 0)$ of the skew-normal OU
diffusion. -/
@[expose] def ouSkewPDF (sgn lam x₀ t x : ℝ) : ℝ :=
  ouStationaryPDF lam x₀ t x * (ouSkewDoobH sgn lam t x / ouSkewDoobH sgn lam 0 x₀)

/-- Definitional formula for `ouSkewPDF`. -/
theorem ouSkewPDF_def (sgn lam x₀ t x : ℝ) : ouSkewPDF sgn lam x₀ t x =
    ouStationaryPDF lam x₀ t x * (ouSkewDoobH sgn lam t x / ouSkewDoobH sgn lam 0 x₀) := rfl

/-- Azzalini $\phi/\Phi$ ratio form of `ouSkewPDF`. -/
theorem ouSkewPDF_eq_azzalini_ratio {lam : ℝ} (hlam : 0 < lam)
    (sgn x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ouSkewPDF sgn lam x₀ t x =
      (1 / ouSkewStdPlus lam t) *
        stdGaussianPDF ((x - ouSkewMeanPlus lam x₀ t) / ouSkewStdPlus lam t) *
        (stdGaussianCDF (sgn * √(2 * lam) * x₀ * rexp (lam * t) +
          sgn * √(rexp (2 * lam * t) - 1) *
            ((x - ouSkewMeanPlus lam x₀ t) / ouSkewStdPlus lam t)) /
          stdGaussianCDF (sgn * √(2 * lam) * x₀)) := by
  have hv_p := ouSkewVarPlus_pos hlam ht; have hσ_p := ouSkewStdPlus_pos hlam ht
  have hexp_pos : 0 ≤ rexp (2 * lam * t) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
  have hrep := ouRepulsivePDF_eq_exp_mul_ouStationaryPDF hlam ht x₀ x
  have hcdf_arg : sgn * √(2 * lam) * x₀ * rexp (lam * t) +
      sgn * √(rexp (2 * lam * t) - 1) * ((x - ouSkewMeanPlus lam x₀ t) / ouSkewStdPlus lam t) =
      sgn * √(2 * lam) * x := by
    rw [ouSkewStdPlus_def, ouSkewVarPlus_def, ouSkewMeanPlus_def, sqrt_div hexp_pos]
    have hne : √(rexp (2 * lam * t) - 1) ≠ 0 :=
      (sqrt_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)))).ne'
    field_simp [hlam.ne', (sqrt_pos.mpr (by positivity : 0 < 2 * lam)).ne', hne]
    ring
  have hrep_std : ouRepulsivePDF lam x₀ t x =
      (1 / ouSkewStdPlus lam t) *
        stdGaussianPDF ((x - ouSkewMeanPlus lam x₀ t) / ouSkewStdPlus lam t) := by
    rw [ouRepulsivePDF_def, TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one,
      ← stdGaussianPDF_def, Real.coe_toNNReal _ hv_p.le, ← ouSkewStdPlus_def]
    ring
  rw [ouSkewPDF_def, ouSkewDoobH_def, ouSkewDoobH_def, mul_zero, exp_zero, one_mul,
    show ouStationaryPDF lam x₀ t x * (rexp (-lam * t) * rexp (lam * x ^ 2) *
        stdGaussianCDF (sgn * √(2 * lam) * x) /
        (rexp (lam * x₀ ^ 2) * stdGaussianCDF (sgn * √(2 * lam) * x₀))) =
      (rexp (-lam * t) * rexp (lam * (x ^ 2 - x₀ ^ 2)) * ouStationaryPDF lam x₀ t x) *
        (stdGaussianCDF (sgn * √(2 * lam) * x) / stdGaussianCDF (sgn * √(2 * lam) * x₀)) by
      rw [mul_sub, exp_sub]; field_simp [(exp_pos _).ne', (stdGaussianCDF_pos _).ne'],
    ← hrep, hrep_std, hcdf_arg]

/-- Extended skew-normal identification of `ouSkewPDF`. -/
theorem ouSkewPDF_eq_extendedSkewNormalPDF {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ouSkewPDF sgn lam x₀ t x =
      extendedSkewNormalPDF (ouSkewMeanPlus lam x₀ t) (ouSkewStdPlus lam t)
        (sgn * √(rexp (2 * lam * t) - 1)) (sgn * √(2 * lam) * x₀) x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hrad : √(1 + (sgn * √(rexp (2 * lam * t) - 1)) ^ 2) = rexp (lam * t) := by
    have hexp_pos : 0 ≤ rexp (2 * lam * t) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
    rw [mul_pow, hsgn2, one_mul, sq_sqrt hexp_pos, add_sub_cancel,
      show rexp (2 * lam * t) = (rexp (lam * t)) ^ 2 by rw [← exp_nat_mul]; congr 1; ring,
      sqrt_sq (exp_pos _).le]
  rw [ouSkewPDF_eq_azzalini_ratio hlam sgn x₀ ht x,
    extendedSkewNormalPDF_of_pos (ouSkewStdPlus_pos hlam ht), hrad]
  ring_nf

/-- Zero-initial-state specialization of `ouSkewPDF` to `skewNormalPDFReal`. -/
theorem ouSkewPDF_zero_eq_skewNormalPDF {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ouSkewPDF sgn lam 0 t x =
      TauCeti.Probability.skewNormalPDFReal 0 (ouSkewStdPlus lam t)
        (sgn * √(rexp (2 * lam * t) - 1)) x := by
  rw [ouSkewPDF_eq_extendedSkewNormalPDF hlam hsgn 0 ht x, ouSkewMeanPlus_def, zero_mul, mul_zero,
    extendedSkewNormalPDF_zero_tau]

/-- Unit integral normalization of `ouSkewPDF` for `lam > 0` and `t > 0`. -/
theorem integral_ouSkewPDF_eq_one {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, ouSkewPDF sgn lam x₀ t x = 1 := by
  simp_rw [ouSkewPDF_eq_extendedSkewNormalPDF hlam hsgn x₀ ht]
  exact integral_extendedSkewNormalPDF_eq_one (ouSkewStdPlus_pos hlam ht)

/-- Weak Dirac initial-condition limit $\lim_{t \to 0^+} Q_\pm^\lambda(\cdot, t \mid x_0, 0) =
\delta_{x_0}$ against every bounded continuous test function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_integral_ouSkewPDF_nhdsGT {sgn lam : ℝ} (hlam : 0 < lam)
    (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, ouSkewPDF sgn lam x₀ t x * f x) (𝓝[>] 0) (𝓝 (f x₀)) := by
  have hξ : Tendsto (ouSkewMeanPlus lam x₀) (𝓝[>] 0) (𝓝 x₀) := by
    change Tendsto (fun t : ℝ ↦ x₀ * rexp (lam * t)) (𝓝[>] 0) (𝓝 x₀)
    simpa [mul_zero, exp_zero, mul_one] using
      ((by fun_prop : Continuous fun t : ℝ ↦ x₀ * rexp (lam * t)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have hω : Tendsto (ouSkewStdPlus lam) (𝓝[>] 0) (𝓝 0) := by
    have hv : Tendsto (ouSkewVarPlus lam) (𝓝[>] 0) (𝓝 0) := by
      change Tendsto (fun t : ℝ ↦ (rexp (2 * lam * t) - 1) / (2 * lam)) (𝓝[>] 0) (𝓝 0)
      simpa [mul_zero, exp_zero, sub_self, zero_div] using
        ((by fun_prop : Continuous fun t : ℝ ↦ (rexp (2 * lam * t) - 1) / (2 * lam)).tendsto
          0).mono_left nhdsWithin_le_nhds
    change Tendsto (fun t : ℝ ↦ √(ouSkewVarPlus lam t)) (𝓝[>] 0) (𝓝 0)
    simpa [sqrt_zero] using hv.sqrt
  have hω_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ouSkewStdPlus lam t :=
    eventually_nhdsWithin_of_forall fun _ ht ↦ ouSkewStdPlus_pos hlam ht
  have hlim := tendsto_integral_extendedSkewNormalPDF_mul
    (α := fun t ↦ sgn * √(rexp (2 * lam * t) - 1))
    (τ := fun _ ↦ sgn * √(2 * lam) * x₀) hξ hω hω_pos
    ⟨sgn * √(2 * lam) * x₀, Eventually.of_forall fun _ ↦ le_rfl⟩ hf_cont hf_bdd
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ouSkewPDF_eq_extendedSkewNormalPDF hlam hsgn x₀ ht x])

/-- Forward Fokker–Planck equation for `ouSkewPDF` with drift `ouSkewDrift`. -/
theorem ouSkewPDF_kfe {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1)
    (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kolmogorovForwardUnitOp (fun _ y ↦ ouSkewDrift sgn lam y) (ouSkewPDF sgn lam x₀) t x = 0 := by
  have hv := ouVarMinus_pos hlam ht
  let c : ℝ := (ouSkewDoobH sgn lam 0 x₀)⁻¹
  let p : ℝ → ℝ → ℝ := ouStationaryPDF lam x₀
  let h : ℝ → ℝ → ℝ := ouSkewDoobH sgn lam
  have hnhds : ∀ᶠ s in 𝓝 t, s ∈ Ioi (0 : ℝ) := Ioi_mem_nhds ht
  have hp_form : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ, p s y = (√(2 * π * ouVarMinus lam s))⁻¹ *
      rexp (-(y - x₀ * rexp (-lam * s)) ^ 2 / (2 * ouVarMinus lam s)) := fun s hs y ↦ by
    dsimp only [p]; rw [ouStationaryPDF_def, gaussianPDFReal_def,
      Real.coe_toNNReal _ (ouVarMinus_pos hlam hs).le]
  have hp_t : HasDerivAt (fun s ↦ p s x) (deriv (fun s ↦ p s x) t) t := by
    have hA : HasDerivAt (fun s ↦ (1 - rexp (-2 * lam * s)) / (2 * lam))
        (rexp (-2 * lam * t)) t := by
      have he := (((hasDerivAt_id' t).const_mul (-2 * lam)).exp).neg.const_add 1
      refine (he.div_const (2 * lam)).congr_deriv ?_
      field_simp [hlam.ne']
    have h2πv : HasDerivAt (fun s ↦ 2 * π * ((1 - rexp (-2 * lam * s)) / (2 * lam)))
        (2 * π * rexp (-2 * lam * t)) t := hA.const_mul (2 * π)
    have h2πv_pos : 0 < 2 * π * ((1 - rexp (-2 * lam * t)) / (2 * lam)) := by
      rw [← ouVarMinus_def]; positivity
    have hs1 := ((Real.hasDerivAt_sqrt h2πv_pos.ne').comp t h2πv).inv
      (sqrt_pos.mpr h2πv_pos).ne'
    have hm := (((hasDerivAt_id' t).const_mul (-lam)).exp).const_mul x₀
    have hA2 : HasDerivAt (fun s ↦ 2 * ((1 - rexp (-2 * lam * s)) / (2 * lam)))
        (2 * rexp (-2 * lam * t)) t := hA.const_mul 2
    have hA2_pos : 0 < 2 * ((1 - rexp (-2 * lam * t)) / (2 * lam)) := by
      rw [← ouVarMinus_def]; positivity
    have hB := ((((hasDerivAt_const t x).sub hm).pow 2).neg.div hA2 hA2_pos.ne').exp
    have hp_t' : HasDerivAt (fun s ↦ p s x) _ t :=
      (hs1.mul hB).congr_of_eventuallyEq (hnhds.mono fun s hs ↦ by
        change p s x = (√(2 * π * ((1 - rexp (-2 * lam * s)) / (2 * lam))))⁻¹ *
          rexp (-(x - x₀ * rexp (-lam * s)) ^ 2 / (2 * ((1 - rexp (-2 * lam * s)) / (2 * lam))))
        rw [hp_form s hs x, ouVarMinus_def])
    exact hp_t'.differentiableAt.hasDerivAt
  have hp_x_all : ∀ y : ℝ, HasDerivAt (p t)
      (-(y - x₀ * rexp (-lam * t)) / ouVarMinus lam t * p t y) y := fun y ↦ by
    have hE : HasDerivAt (fun r ↦ -(r - x₀ * rexp (-lam * t)) ^ 2 / (2 * ouVarMinus lam t))
        (-(y - x₀ * rexp (-lam * t)) / ouVarMinus lam t) y :=
      ((((hasDerivAt_id' y).sub_const _).pow 2).neg.div_const (2 * ouVarMinus lam t)).congr_deriv
        (by field_simp [hv.ne']; ring)
    refine (((hasDerivAt_const y (√(2 * π * ouVarMinus lam t))⁻¹).mul hE.exp).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      change p t r = (√(2 * π * ouVarMinus lam t))⁻¹ *
        rexp (-(r - x₀ * rexp (-lam * t)) ^ 2 / (2 * ouVarMinus lam t))
      exact hp_form t ht r)
    rw [hp_form t ht y]; ring
  have hpxx : HasDerivAt (deriv (p t))
      ((-(1 / ouVarMinus lam t) + (x - x₀ * rexp (-lam * t)) ^ 2 / ouVarMinus lam t ^ 2) *
        p t x) x := by
    have hfun : deriv (p t) = fun y ↦ -(y - x₀ * rexp (-lam * t)) / ouVarMinus lam t * p t y :=
      funext fun y ↦ (hp_x_all y).deriv
    rw [hfun]
    have hd1 : HasDerivAt (fun y ↦ -(y - x₀ * rexp (-lam * t)) / ouVarMinus lam t)
        (-(1 / ouVarMinus lam t)) x :=
      ((((hasDerivAt_id' x).sub_const _).neg).div_const (ouVarMinus lam t)).congr_deriv (by ring)
    exact (hd1.mul (hp_x_all x)).congr_deriv (by ring)
  have hht : HasDerivAt (fun s ↦ h s x) (-lam * h t x) t := by
    have he := (((hasDerivAt_id' t).const_mul (-lam)).exp).mul_const
      (rexp (lam * x ^ 2) * stdGaussianCDF (sgn * √(2 * lam) * x))
    refine (he.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only [h]; rw [ouSkewDoobH_def]; ring)
    dsimp only [h]; rw [ouSkewDoobH_def]; ring
  have hhx_all : ∀ y : ℝ, HasDerivAt (h t)
      (2 * lam * y * h t y + sgn * √(lam / π) * rexp (-lam * t)) y :=
    fun y ↦ hasDerivAt_ouSkewDoobH_spatial hlam hsgn t y
  have hhxx : HasDerivAt (deriv (h t)) (2 * lam * h t x + 2 * lam * x * deriv (h t) x) x := by
    have hfun : deriv (h t) = fun y ↦
        2 * lam * y * h t y + sgn * √(lam / π) * rexp (-lam * t) :=
      funext fun y ↦ (hhx_all y).deriv
    rw [hfun]
    exact ((((hasDerivAt_id' x).const_mul (2 * lam)).mul (hhx_all x)).add_const _).congr_deriv
      (by ring)
  have hμ : HasDerivAt (fun y : ℝ ↦ -lam * y) (deriv (fun y : ℝ ↦ -lam * y) x) x :=
    ((hasDerivAt_id' x).const_mul (-lam)).differentiableAt.hasDerivAt
  have hq0 := kolmogorovForwardUnitOp_mul_eq_zero hp_t hht (hp_x_all x) (hhx_all x) hpxx hhxx
    (Eventually.of_forall fun y ↦ (hp_x_all y).differentiableAt)
    (Eventually.of_forall fun y ↦ (hhx_all y).differentiableAt)
    hμ (ouSkewDoobH_ne_zero sgn lam t x) (ouStationaryPDF_kfe hlam x₀ ht x)
    (ouSkewDoobH_backwardPDE hlam hsgn t x)
  have hq_drift : kolmogorovForwardUnitOp (fun _ y ↦ ouSkewDrift sgn lam y)
      (fun s y ↦ p s y * h s y) t x = 0 := by
    rw [kolmogorovForwardUnitOp_apply] at hq0 ⊢
    have heq : (fun y ↦ (-lam * y + deriv (fun z ↦ Real.log (h t z)) y) * (p t y * h t y)) =
        fun y ↦ ouSkewDrift sgn lam y * (p t y * h t y) := funext fun y ↦ by
      rw [ouSkewDrift_eq_neg_lam_add_deriv_log hlam hsgn t y]
    rwa [heq] at hq0
  have hd_drift : DifferentiableAt ℝ (fun y ↦ ouSkewDrift sgn lam y * (p t y * h t y)) x := by
    have hdx : DifferentiableAt ℝ (ouSkewDrift sgn lam) x := by
      have heq : ouSkewDrift sgn lam =
          fun y ↦ -lam * y + deriv (fun z ↦ Real.log (h t z)) y :=
        funext fun y ↦ (ouSkewDrift_eq_neg_lam_add_deriv_log hlam hsgn t y).symm
      rw [heq]
      refine ((differentiableAt_id.const_mul (-lam)).add ?_)
      have hlog_fn : deriv (fun z ↦ Real.log (h t z)) = fun z ↦
          (2 * lam * z * h t z + sgn * √(lam / π) * rexp (-lam * t)) / h t z :=
        funext fun z ↦ ((hhx_all z).log (ouSkewDoobH_ne_zero sgn lam t z)).deriv
      rw [hlog_fn]
      exact ((((differentiableAt_id.const_mul (2 * lam)).mul
        (hhx_all x).differentiableAt).add_const _)).div (hhx_all x).differentiableAt
        (ouSkewDoobH_ne_zero sgn lam t x)
    exact hdx.mul ((hp_x_all x).differentiableAt.mul (hhx_all x).differentiableAt)
  have hd_px : DifferentiableAt ℝ (deriv (fun z ↦ p t z * h t z)) x := by
    have hfun : deriv (fun z ↦ p t z * h t z) =
        fun z ↦ deriv (p t) z * h t z + p t z * deriv (h t) z :=
      funext fun z ↦ deriv_fun_mul (hp_x_all z).differentiableAt (hhx_all z).differentiableAt
    rw [hfun]
    exact (hpxx.differentiableAt.mul (hhx_all x).differentiableAt).add
      ((hp_x_all x).differentiableAt.mul hhxx.differentiableAt)
  have hd_xx : deriv (ouSkewPDF sgn lam x₀ t) = fun y ↦ c * deriv (fun z ↦ p t z * h t z) y :=
    funext fun y ↦ by
      have hsub : ouSkewPDF sgn lam x₀ t = fun z ↦ c * (p t z * h t z) :=
        funext fun z ↦ by dsimp only [c, p, h]; rw [ouSkewPDF_def, div_eq_inv_mul]; ring
      rw [hsub]
      exact (((hp_x_all y).differentiableAt.mul (hhx_all y).differentiableAt).hasDerivAt.const_mul
        c).deriv
  have ht_d : deriv (fun s ↦ ouSkewPDF sgn lam x₀ s x) t =
      c * deriv (fun s ↦ p s x * h s x) t := by
    have hsub : (fun s ↦ ouSkewPDF sgn lam x₀ s x) = fun s ↦ c * (p s x * h s x) :=
      funext fun s ↦ by dsimp only [c, p, h]; rw [ouSkewPDF_def, div_eq_inv_mul]; ring
    rw [hsub]
    exact ((hp_t.differentiableAt.mul hht.differentiableAt).hasDerivAt.const_mul c).deriv
  have hfx_d : deriv (fun y ↦ ouSkewDrift sgn lam y * ouSkewPDF sgn lam x₀ t y) x =
      c * deriv (fun y ↦ ouSkewDrift sgn lam y * (p t y * h t y)) x := by
    have hsub : (fun y ↦ ouSkewDrift sgn lam y * ouSkewPDF sgn lam x₀ t y) =
        fun y ↦ c * (ouSkewDrift sgn lam y * (p t y * h t y)) :=
      funext fun y ↦ by dsimp only [c, p, h]; rw [ouSkewPDF_def, div_eq_inv_mul]; ring
    rw [hsub]
    exact (hd_drift.hasDerivAt.const_mul c).deriv
  have hxx_d : deriv (deriv (ouSkewPDF sgn lam x₀ t)) x =
      c * deriv (deriv (fun z ↦ p t z * h t z)) x := by
    rw [hd_xx]
    exact (hd_px.hasDerivAt.const_mul c).deriv
  rw [kolmogorovForwardUnitOp_apply, ht_d, hfx_d, hxx_d]
  rw [kolmogorovForwardUnitOp_apply] at hq_drift
  linear_combination c * hq_drift

/-! ### Pathwise stationary/repulsive OU processes and Riemann-sum bridge -/

private lemma tendsto_leftRiemannSum_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((b - a) / (n + 1 : ℝ)) • g (a + k * ((b - a) / (n + 1 : ℝ))))
      atTop (𝓝 (∫ u in a..b, g u)) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have huc : UniformContinuousOn g (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hg
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a)))
      (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    let M : ℕ := n + 1
    let h : ℝ := (b - a) / (M : ℝ)
    let u : ℕ → ℝ := fun k ↦ a + k * h
    have hM_pos : (0 : ℝ) < M := by positivity
    have hh_pos : 0 < h := div_pos hba_pos hM_pos
    have hh_lt : h < δ := by
      have h1 : (b - a) / δ < M := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
      exact (div_lt_iff₀ hM_pos).mpr ((mul_comm (M : ℝ) δ) ▸ (div_lt_iff₀ hδ).mp h1)
    have hu_mono : Monotone u := fun i j hij ↦ by dsimp only [u]; gcongr
    have hu0 : u 0 = a := by simp [u]
    have huM : u M = b := by dsimp only [u, h]; field_simp [hM_pos.ne']; ring
    have hu_mem : ∀ k ≤ M, u k ∈ Icc a b := fun k hk ↦
      ⟨hu0 ▸ hu_mono (Nat.zero_le k), huM ▸ hu_mono hk⟩
    have hsplit : ∫ x in a..b, g x = ∑ k ∈ Finset.range M, ∫ x in u k..u (k + 1), g x := by
      rw [← hu0, ← huM]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
        (hg.mono (Icc_subset_Icc (hu_mem k hk.le).1
          (hu_mem (k + 1) hk).2)).intervalIntegrable_of_Icc
          (hu_mono (Nat.le_succ k))).symm
    have hrect : ∀ k : ℕ, h • g (u k) = ∫ _ in u k..u (k + 1), g (u k) := fun k ↦ by
      rw [intervalIntegral.integral_const, show u (k + 1) - u k = h by
        dsimp only [u]; push_cast; ring]
    rw [dist_eq_norm, hsplit]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1),
        ((b - a) / (n + 1 : ℝ)) • g (a + k * ((b - a) / (n + 1 : ℝ))) =
        ∑ k ∈ Finset.range M, h • g (u k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [M, h, u, Nat.cast_add, Nat.cast_one]
    rw [hsum_eq, Finset.sum_congr rfl fun k _ ↦ hrect k, ← Finset.sum_sub_distrib]
    have hcell : ∀ k ∈ Finset.range M,
        ‖(∫ _ in u k..u (k + 1), g (u k)) - ∫ x in u k..u (k + 1), g x‖ ≤
          (ε / (2 * (b - a))) * h := fun k hk ↦ by
      have hkM : k < M := Finset.mem_range.mp hk
      have hk_le : u k ≤ u (k + 1) := hu_mono (Nat.le_succ k)
      have hsub_int : (∫ _ in u k..u (k + 1), g (u k)) - ∫ x in u k..u (k + 1), g x =
          ∫ x in u k..u (k + 1), (g (u k) - g x) :=
        (intervalIntegral.integral_sub (continuousOn_const.intervalIntegrable)
          ((hg.mono (Icc_subset_Icc (hu_mem k hkM.le).1
            (hu_mem (k + 1) hkM).2)).intervalIntegrable_of_Icc hk_le)).symm
      rw [hsub_int, ← abs_of_nonneg hh_pos.le,
        show h = u (k + 1) - u k by dsimp only [u]; push_cast; ring]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hk_le] at hx
      have hx_mem : x ∈ Icc a b :=
        ⟨(hu_mem k hkM.le).1.trans hx.1.le, hx.2.trans (hu_mem (k + 1) hkM).2⟩
      have hdist : dist (u k) x < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.1)]
        refine (sub_le_sub_right hx.2 (u k)).trans_lt ?_
        calc u (k + 1) - u k = h := by dsimp only [u]; push_cast; ring
          _ < δ := hh_lt
      rw [← dist_eq_norm]
      exact (hδ_bound (u k) (hu_mem k hkM.le) x hx_mem hdist).le
    calc ‖∑ k ∈ Finset.range M, ((∫ _ in u k..u (k + 1), g (u k)) -
            ∫ x in u k..u (k + 1), g x)‖
        ≤ ∑ k ∈ Finset.range M, ‖(∫ _ in u k..u (k + 1), g (u k)) -
            ∫ x in u k..u (k + 1), g x‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range M, (ε / (2 * (b - a))) * h := Finset.sum_le_sum hcell
      _ = (ε / (2 * (b - a))) * (M * h) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ = ε / 2 := by dsimp only [h]; field_simp [hM_pos.ne', hba_pos.ne']
      _ < ε := half_lt_self hε

private lemma coeFn_finset_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}
    (s : Finset ι) (f : ι → Lp ℝ 2 P) :
    ⇑(∑ k ∈ s, f k) =ᵐ[P] fun ω ↦ ∑ k ∈ s, (f k) ω := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
    simp only [Finset.sum_empty]; exact hω
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with ω hadd hsum
    simp only [Finset.sum_insert ha, hadd, Pi.add_apply, hsum]

private lemma aeEq_intervalIntegral_toL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hB_cont : ∀ ω, Continuous (fun u : ℝ≥0 ↦ B u ω)) {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) :
    ⇑(∫ u in a..b, f u • hB.toL2 u.toNNReal) =ᵐ[P]
      fun ω ↦ ∫ u in a..b, f u * B u.toNNReal ω := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let u : ℕ → ℕ → ℝ := fun n k ↦ a + k * ((b - a) / (n + 1 : ℝ))
  let SLp : ℕ → Lp ℝ 2 P := fun n ↦ ∑ k ∈ Finset.range (n + 1),
    ((b - a) / (n + 1 : ℝ)) • (f (u n k) • hB.toL2 (u n k).toNNReal)
  let Sreal : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1),
    ((b - a) / (n + 1 : ℝ)) • (f (u n k) * B (u n k).toNNReal ω)
  have hLp_tend : Tendsto SLp atTop (𝓝 (∫ u in a..b, f u • hB.toL2 u.toNNReal)) :=
    tendsto_leftRiemannSum_intervalIntegral hab
      ((hf.smul hB.continuous_toL2_toNNReal).continuousOn)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hLp_tend).exists_seq_tendsto_ae
  have hS_ae : ∀ n : ℕ, ⇑(SLp n) =ᵐ[P] Sreal n := fun n ↦ by
    have hsum := coeFn_finset_sum (Finset.range (n + 1))
      (fun k ↦ ((b - a) / (n + 1 : ℝ)) • (f (u n k) • hB.toL2 (u n k).toNNReal))
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (⇑(((b - a) / (n + 1 : ℝ)) • (f (u n k) • hB.toL2 (u n k).toNNReal))) =ᵐ[P]
          fun ω ↦ ((b - a) / (n + 1 : ℝ)) • (f (u n k) * B (u n k).toNNReal ω) := fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul ((b - a) / (n + 1 : ℝ)) (f (u n k) • hB.toL2 (u n k).toNNReal),
        Lp.coeFn_smul (f (u n k)) (hB.toL2 (u n k).toNNReal),
        hB.coeFn_toL2 (u n k).toNNReal] with ω h1 h2 h3
      simp only [h1, h2, h3, Pi.smul_apply, smul_eq_mul]
    filter_upwards [hsum, (ae_ball_iff (Finset.countable_toSet _)).mpr hterm] with ω hω htω
    rw [hω]
    exact Finset.sum_congr rfl fun k hk ↦ htω k hk
  filter_upwards [hφ_ae, ae_all_iff.mpr hS_ae] with ω hω1 hω2
  have hreal_tend : Tendsto (fun m ↦ Sreal (φ m) ω) atTop
      (𝓝 (∫ u in a..b, f u * B u.toNNReal ω)) :=
    (tendsto_leftRiemannSum_intervalIntegral hab
      ((hf.mul ((hB_cont ω).comp continuous_real_toNNReal)).continuousOn)).comp
      hφ_mono.tendsto_atTop
  have hLp_sub : Tendsto (fun m ↦ Sreal (φ m) ω) atTop
      (𝓝 ((∫ u in a..b, f u • hB.toL2 u.toNNReal) ω)) :=
    hω1.congr fun m ↦ hω2 (φ m)
  exact tendsto_nhds_unique hLp_sub hreal_tend

/-- Pathwise stationary Ornstein–Uhlenbeck process `X_t(ω)`. -/
@[expose] def stationaryOUProcess {Ω : Type*} (lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  ouNoiseXProcess lam x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ)

/-- Definitional formula for `stationaryOUProcess`. -/
theorem stationaryOUProcess_def {Ω : Type*} (lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stationaryOUProcess lam x₀ W t ω =
      ouNoiseXProcess lam x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ) := rfl

/-- Bridge to canonical `ProbabilityTheory.ornsteinUhlenbeckPathwise`: whenever $W_0(\omega) = 0$,
`stationaryOUProcess lam x₀ W t ω` coincides identically with
`ProbabilityTheory.ornsteinUhlenbeckPathwise lam 0 1 x₀ W t ω`. -/
theorem stationaryOUProcess_eq_ornsteinUhlenbeckPathwise {Ω : Type*} (lam x₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW0 : W 0 ω = 0) (t : ℝ≥0) :
    stationaryOUProcess lam x₀ W t ω =
      ProbabilityTheory.ornsteinUhlenbeckPathwise lam 0 1 x₀ W t ω := by
  rw [stationaryOUProcess_def, ouNoiseXProcess_def,
    ProbabilityTheory.ornsteinUhlenbeckPathwise_apply, hW0, sub_zero, zero_add, one_mul,
    mul_one, mul_comm x₀, Real.toNNReal_coe]
  simp only [sub_zero]

/-- Process-level independence of shifted Brownian increments from $\mathcal{F}_s$, derived
directly from `IsFilteredPreBrownianReal` via the strong Markov property at the constant
stopping time $\tau \equiv s$. -/
theorem indep_shift_of_isFilteredPreBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω)) (s : ℝ≥0) :
    Indep (.comap (fun ω r ↦ W (s + r) ω - W s ω) inferInstance) (ℱ s) P := by
  have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (s : WithTop ℝ≥0)) := isStoppingTime_const ℱ s
  have hτ_fin : ∀ᵐ _ : Ω ∂P, (s : WithTop ℝ≥0) ≠ ⊤ :=
    Eventually.of_forall fun _ ↦ WithTop.coe_ne_top
  have hind := hW.indep_shiftedBrownian_stoppedMeasurableSpace hW_cont hτ hτ_fin
  have hshift_eq : (fun ω (r : ℝ≥0) ↦ shiftedBrownian W (fun _ ↦ (s : WithTop ℝ≥0)) r ω) =
      fun ω r ↦ W (s + r) ω - W s ω := by
    ext ω r; rw [shiftedBrownian_const, add_comm r s]
  rw [hshift_eq, IsStoppingTime.measurableSpace_const] at hind
  exact hind

private lemma ouNoiseXProcess_sub_exp_mul (c x₀ : ℝ) {w : ℝ → ℝ}
    (hw_cont : Continuous w) (s t : ℝ) :
    ouNoiseXProcess c x₀ w t - rexp (-c * (t - s)) * ouNoiseXProcess c x₀ w s =
      (w (s + (t - s)) - w s) -
        c * ∫ r in (0 : ℝ)..(t - s), rexp (-c * ((t - s) - r)) * (w (s + r) - w s) := by
  have hint_0s : IntervalIntegrable (fun u ↦ rexp (-c * (t - u)) * w u) volume 0 s :=
    (by fun_prop : Continuous fun u ↦ rexp (-c * (t - u)) * w u).intervalIntegrable 0 s
  have hint_st : IntervalIntegrable (fun u ↦ rexp (-c * (t - u)) * w u) volume s t :=
    (by fun_prop : Continuous fun u ↦ rexp (-c * (t - u)) * w u).intervalIntegrable s t
  have hexp_mul : rexp (-c * (t - s)) * (x₀ * rexp (-c * s)) = x₀ * rexp (-c * t) := by
    rw [mul_left_comm, ← exp_add]; congr 2; ring
  have hint_shift : rexp (-c * (t - s)) * ∫ u in (0 : ℝ)..s, rexp (-c * (s - u)) * w u =
      ∫ u in (0 : ℝ)..s, rexp (-c * (t - u)) * w u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← mul_assoc, ← exp_add]; congr 2; ring
  have hcomp : ∫ u in s..t, rexp (-c * (t - u)) * w u =
      ∫ r in (0 : ℝ)..(t - s), rexp (-c * ((t - s) - r)) * w (s + r) := by
    have h1 := intervalIntegral.integral_comp_add_left
      (fun u ↦ rexp (-c * (t - u)) * w u) s (a := 0) (b := t - s)
    simp only [add_zero, add_sub_cancel] at h1
    refine h1.symm.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
    congr 2; ring
  have hws_int : c * ∫ r in (0 : ℝ)..(t - s), rexp (-c * ((t - s) - r)) * w s =
      (1 - rexp (-c * (t - s))) * w s := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hd : ∀ r ∈ uIcc (0 : ℝ) (t - s),
          HasDerivAt (fun x ↦ rexp (-c * ((t - s) - x)) * w s)
            (c * rexp (-c * ((t - s) - r)) * w s) r := fun r _ ↦ by
        have hsub : HasDerivAt (fun x ↦ (t - s) - x) (-1) r :=
          ((hasDerivAt_const r (t - s)).sub (hasDerivAt_id' r)).congr_deriv (by simp)
        exact ((hsub.const_mul (-c)).exp.mul_const (w s)).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun r ↦ c * rexp (-c * ((t - s) - r)) * w s).intervalIntegrable
          0 (t - s))
      simp only [sub_self, mul_zero, exp_zero, one_mul, sub_zero] at hftc
      rw [← intervalIntegral.integral_const_mul]
      simpa only [mul_assoc] using hftc.trans (by ring)
  have hsub_int : ∫ r in (0 : ℝ)..(t - s), rexp (-c * ((t - s) - r)) * (w (s + r) - w s) =
      (∫ r in (0 : ℝ)..(t - s), rexp (-c * ((t - s) - r)) * w (s + r)) -
        ∫ r in (0 : ℝ)..(t - s), rexp (-c * ((t - s) - r)) * w s := by
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r ↦ rexp (-c * ((t - s) - r)) * w (s + r)).intervalIntegrable
        0 (t - s))
      ((by fun_prop : Continuous fun r ↦ rexp (-c * ((t - s) - r)) * w s).intervalIntegrable
        0 (t - s))]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [ouNoiseXProcess_def, ouNoiseXProcess_def, mul_sub, mul_add, hexp_mul, mul_left_comm _ c,
    hint_shift, ← intervalIntegral.integral_add_adjacent_intervals hint_0s hint_st, hcomp,
    hsub_int, mul_sub c, hws_int, show s + (t - s) = t by ring]
  ring

private lemma ouInnovation_eq_shifted {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω)) (c x₀ : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) :
    ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ) -
        rexp (-c * ((t : ℝ) - s)) * ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (s : ℝ) =
      (W (s + (t - s)) ω - W s ω) -
        ∫ r in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), (c * rexp (-c * (((t - s : ℝ≥0) : ℝ) - r))) *
          (W (s + r.toNNReal) ω - W s ω) := by
  let Δ : ℝ≥0 := t - s
  have hs_coe : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hΔ_coe : (Δ : ℝ) = (t : ℝ) - s := NNReal.coe_sub hst
  have hw := ouNoiseXProcess_sub_exp_mul c x₀ ((hW_cont ω).comp continuous_real_toNNReal) s t
  have hw_fun : ((fun r ↦ W r ω) ∘ Real.toNNReal) = fun r ↦ W r.toNNReal ω := rfl
  rw [hw_fun, show (s : ℝ) + ((t : ℝ) - s) = t by ring] at hw
  dsimp only at hw
  rw [Real.toNNReal_coe, Real.toNNReal_coe] at hw
  rw [hw, hΔ_coe, ← intervalIntegral.integral_const_mul]
  congr 1
  · rw [add_tsub_cancel_of_le hst]
  · refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (sub_nonneg.mpr hs_coe)] at hr
    have hsr : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hr.1),
        Real.coe_toNNReal _ hr.1]
    rw [hsr]; ring

/-- Exact Gaussian law of the OU innovation $X_t - e^{-c(t - s)} X_s$ for any nonzero drift
parameter $c \ne 0$, requiring only `IsPreBrownianReal` and sample-path continuity. -/
theorem ouInnovation_hasLaw_of_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ) -
        rexp (-c * ((t : ℝ) - s)) * ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (s : ℝ))
      (gaussianReal 0 ((1 - rexp (-2 * c * ((t : ℝ) - s))) / (2 * c)).toNNReal) P := by
  let Δ : ℝ≥0 := t - s
  let W_sh : ℝ≥0 → Ω → ℝ := fun r ω ↦ W (s + r) ω - W s ω
  have hW_sh_BM : IsPreBrownianReal W_sh P := hW.shift s
  have hW_sh_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W_sh r ω) :=
    fun ω ↦ ((hW_cont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  let φ : ℝ → ℝ := fun r ↦ rexp (-c * ((Δ : ℝ) - r))
  have hφ_cd : ContDiff ℝ 1 φ := by fun_prop
  have hφ_deriv : deriv φ = fun r ↦ c * φ r := funext fun r ↦ by
    have hd : HasDerivAt φ (c * φ r) r := by
      have hsub : HasDerivAt (fun x ↦ (Δ : ℝ) - x) (-1) r :=
        ((hasDerivAt_const r (Δ : ℝ)).sub (hasDerivAt_id' r)).congr_deriv (by simp)
      exact (hsub.const_mul (-c)).exp.congr_deriv (by dsimp only [φ]; ring)
    exact hd.deriv
  let kLp : Lp ℝ 2 (TauCeti.Probability.timeMeasure Δ) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure Δ (by fun_prop : Continuous fun r : ℝ≥0 ↦
      φ r)).toLp (fun r : ℝ≥0 ↦ φ r)
  have hkLp_ae : ⇑kLp =ᵐ[TauCeti.Probability.timeMeasure Δ] fun r : ℝ≥0 ↦ φ r := MemLp.coeFn_toLp _
  have hIBP := hW_sh_BM.wienerIntegralL2_contDiff_eq_sub_intervalIntegral Δ hφ_cd hkLp_ae
  have hnorm := hW_sh_BM.norm_wienerIntegralL2_ornsteinUhlenbeck_sq Δ hc hkLp_ae
  have hcoe_ae : ⇑(hW_sh_BM.wienerIntegralL2 Δ kLp) =ᵐ[P] fun ω ↦
      ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ) -
        rexp (-c * ((t : ℝ) - s)) * ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (s : ℝ) := by
    have hint_ae := aeEq_intervalIntegral_toL2 hW_sh_BM hW_sh_cont
      (by fun_prop : Continuous fun r ↦ c * φ r) (by positivity : (0 : ℝ) ≤ Δ)
    filter_upwards [Lp.coeFn_sub ((φ Δ • hW_sh_BM.toL2 Δ))
      (∫ r in (0 : ℝ)..(Δ : ℝ), deriv φ r • hW_sh_BM.toL2 r.toNNReal),
      Lp.coeFn_smul (φ Δ) (hW_sh_BM.toL2 Δ), hW_sh_BM.coeFn_toL2 Δ, hint_ae]
      with ω h1 h2 h3 h4
    rw [hIBP, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3,
      show φ Δ = 1 by dsimp only [φ]; simp, one_mul, hφ_deriv, h4,
      ouInnovation_eq_shifted hW_cont c x₀ hst ω]
  have hnn : 0 ≤ (1 - rexp (-2 * c * ((t : ℝ) - s))) / (2 * c) := by
    rw [← NNReal.coe_sub hst, ← hnorm]; exact sq_nonneg _
  have hvar_eq : ‖kLp‖₊ ^ 2 = ((1 - rexp (-2 * c * ((t : ℝ) - s))) / (2 * c)).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_pow, coe_nnNorm, ← hW_sh_BM.norm_wienerIntegralL2 Δ kLp, hnorm,
      NNReal.coe_sub hst, Real.coe_toNNReal _ hnn]
  rw [← hvar_eq]
  exact (hW_sh_BM.hasLaw_wienerIntegralL2 Δ kLp).congr hcoe_ae.symm

/-- Exact Gaussian law and independence from $\mathcal{F}_s$ of the OU innovation
$X_t - e^{-c(t - s)} X_s$ for any nonzero drift parameter $c \ne 0$. -/
theorem ouInnovation_hasLaw_and_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    let I_st : Ω → ℝ := fun ω ↦
      ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ) -
        rexp (-c * ((t : ℝ) - s)) * ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (s : ℝ)
    HasLaw I_st (gaussianReal 0 ((1 - rexp (-2 * c * ((t : ℝ) - s))) / (2 * c)).toNNReal) P ∧
      Indep (.comap I_st inferInstance) (ℱ s) P := by
  intro I_st
  refine ⟨ouInnovation_hasLaw_of_isPreBrownianReal hW.toIsPreBrownianReal hW_cont hc x₀ hst, ?_⟩
  let Δ : ℝ≥0 := t - s
  let W_sh : ℝ≥0 → Ω → ℝ := fun r ω ↦ W (s + r) ω - W s ω
  have hW_sh_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W_sh r ω) :=
    fun ω ↦ ((hW_cont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  let 𝒢 : MeasurableSpace Ω := MeasurableSpace.comap (fun ω r ↦ W_sh r ω) inferInstance
  let u : ℕ → ℕ → ℝ := fun n k ↦ k * ((Δ : ℝ) / (n + 1 : ℝ))
  let Rn : ℕ → Ω → ℝ := fun n ω ↦ W_sh Δ ω - c * ∑ k ∈ Finset.range (n + 1),
    ((Δ : ℝ) / (n + 1 : ℝ)) • (rexp (-c * ((Δ : ℝ) - u n k)) * W_sh (u n k).toNNReal ω)
  have hRn_meas : ∀ n : ℕ, Measurable[𝒢] (Rn n) := fun n ↦ by
    have hG : Measurable[𝒢] (fun ω (r : ℝ≥0) ↦ W_sh r ω) := measurable_iff_comap_le.mpr le_rfl
    have hproj : ∀ r : ℝ≥0, Measurable[𝒢] (fun ω ↦ W_sh r ω) :=
      fun r ↦ (measurable_pi_apply r).comp hG
    exact (hproj Δ).sub (Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦
      Measurable.const_mul (Measurable.const_mul (hproj _) _) _) _)
  have hRn_tend : ∀ ω : Ω, Tendsto (fun n ↦ Rn n ω) atTop (𝓝 (I_st ω)) := fun ω ↦ by
    change Tendsto (fun n ↦ Rn n ω) atTop (𝓝 (ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) t -
      rexp (-c * ((t : ℝ) - s)) * ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) s))
    rw [ouInnovation_eq_shifted hW_cont c x₀ hst ω]
    have hint_eq : ∫ r in (0 : ℝ)..(Δ : ℝ), c * rexp (-c * ((Δ : ℝ) - r)) * W_sh r.toNNReal ω =
        c * ∫ r in (0 : ℝ)..(Δ : ℝ), rexp (-c * ((Δ : ℝ) - r)) * W_sh r.toNNReal ω := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
    change Tendsto (fun n ↦ Rn n ω) atTop
      (𝓝 (W_sh Δ ω - ∫ r in (0 : ℝ)..(Δ : ℝ), c * rexp (-c * ((Δ : ℝ) - r)) * W_sh r.toNNReal ω))
    rw [hint_eq]
    have hlim := tendsto_leftRiemannSum_intervalIntegral (Δ.coe_nonneg : (0 : ℝ) ≤ Δ)
      ((by fun_prop : Continuous fun r ↦ rexp (-c * ((Δ : ℝ) - r))).mul
        ((hW_sh_cont ω).comp continuous_real_toNNReal)).continuousOn
    have hlim' : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((Δ : ℝ) / (n + 1 : ℝ)) • (rexp (-c * ((Δ : ℝ) - u n k)) * W_sh (u n k).toNNReal ω))
        atTop (𝓝 (∫ r in (0 : ℝ)..(Δ : ℝ), rexp (-c * ((Δ : ℝ) - r)) * W_sh r.toNNReal ω)) := by
      simpa only [u, zero_add, sub_zero, Pi.mul_apply, Function.comp_apply] using hlim
    simpa only [Rn] using tendsto_const_nhds.sub (hlim'.const_mul c)
  have hI_meas : Measurable[𝒢] I_st :=
    measurable_of_tendsto_metrizable (fun n ↦ hRn_meas n) (tendsto_pi_nhds.mpr hRn_tend)
  exact indep_of_indep_of_le_left (indep_shift_of_isFilteredPreBrownianReal hW hW_cont s)
    hI_meas.comap_le

/-- Gaussian law and $\mathcal{F}_s$-independence of the stationary OU innovation
$X_t - e^{-\lambda(t - s)} X_s$. -/
theorem ouInnovation_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    let X := stationaryOUProcess lam x₀ W
    let I_st : Ω → ℝ := fun ω ↦ X t ω - rexp (-lam * ((t : ℝ) - s)) * X s ω
    HasLaw I_st (gaussianReal 0 (ouVarMinus lam ((t : ℝ) - s)).toNNReal) P ∧
      Indep (.comap I_st inferInstance) (ℱ s) P := by
  have h := ouInnovation_hasLaw_and_indep hW hW_cont hlam.ne' x₀ hst
  simpa only [stationaryOUProcess_def, ouVarMinus_def] using h

/-- Exact marginal Gaussian law of `stationaryOUProcess` at time $t \ge 0$, requiring only
`IsPreBrownianReal` and sample-path continuity. -/
theorem hasLaw_stationaryOUProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω))
    {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) (t : ℝ≥0) :
    HasLaw (stationaryOUProcess lam x₀ W t)
      (gaussianReal (x₀ * rexp (-lam * t)) (ouVarMinus lam t).toNNReal) P := by
  have h0 : stationaryOUProcess lam x₀ W 0 =ᵐ[P] fun _ ↦ x₀ := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    rw [stationaryOUProcess_def, ouNoiseXProcess_def, NNReal.coe_zero, mul_zero, exp_zero,
      mul_one, Real.toNNReal_zero, hω, add_zero, intervalIntegral.integral_same, mul_zero,
      sub_zero]
  have hi := ouInnovation_hasLaw_of_isPreBrownianReal hW hW_cont hlam.ne' x₀
    (by positivity : (0 : ℝ≥0) ≤ t)
  simp only [NNReal.coe_zero, sub_zero] at hi
  have hi' : HasLaw (fun ω ↦ stationaryOUProcess lam x₀ W t ω -
      rexp (-lam * (t : ℝ)) * stationaryOUProcess lam x₀ W 0 ω)
      (gaussianReal 0 (ouVarMinus lam t).toNNReal) P := by
    simpa only [stationaryOUProcess_def, ouVarMinus_def, NNReal.coe_zero] using hi
  have hae : (fun ω ↦ stationaryOUProcess lam x₀ W t ω -
      rexp (-lam * (t : ℝ)) * stationaryOUProcess lam x₀ W 0 ω) =ᵐ[P]
      fun ω ↦ stationaryOUProcess lam x₀ W t ω - x₀ * rexp (-lam * t) := by
    filter_upwards [h0] with ω hω
    rw [hω, mul_comm x₀]
  simpa only [zero_add, sub_add_cancel] using
    gaussianReal_add_const (hi'.congr hae.symm) (x₀ * rexp (-lam * t))

/-- Filtration adaptedness of `stationaryOUProcess`. -/
theorem stronglyAdapted_stationaryOUProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (lam x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} (hW_adap : Adapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ W r ω)) :
    Adapted ℱ (stationaryOUProcess lam x₀ W) := fun t ↦ by
  let u : ℕ → ℕ → ℝ := fun n k ↦ k * ((t : ℝ) / (n + 1 : ℝ))
  let Sn : ℕ → Ω → ℝ := fun n ω ↦ x₀ * rexp (-lam * t) + W t ω -
    lam * ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / (n + 1 : ℝ)) • (rexp (-lam * ((t : ℝ) - u n k)) * W (u n k).toNNReal ω)
  have hSn_meas : ∀ n : ℕ, Measurable[ℱ t] (Sn n) := fun n ↦ by
    have hle : ∀ k ∈ Finset.range (n + 1), (u n k).toNNReal ≤ t := fun k hk ↦ by
      rw [Real.toNNReal_le_iff_le_coe]
      have hk_le : (k : ℝ) ≤ n + 1 := by exact_mod_cast (Finset.mem_range.mp hk).le
      calc (k : ℝ) * ((t : ℝ) / (n + 1 : ℝ)) ≤ (n + 1 : ℝ) * ((t : ℝ) / (n + 1 : ℝ)) := by
            gcongr
        _ = t := by field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
    exact ((measurable_const.add (hW_adap t)).sub (Measurable.const_mul
      (Finset.measurable_sum _ fun k hk ↦ Measurable.const_mul (Measurable.const_mul
        ((hW_adap _).mono (ℱ.mono (hle k hk)) le_rfl) _) _) _))
  have hSn_tend : ∀ ω : Ω, Tendsto (fun n ↦ Sn n ω) atTop
      (𝓝 (stationaryOUProcess lam x₀ W t ω)) := fun ω ↦ by
    have hlim := tendsto_leftRiemannSum_intervalIntegral t.coe_nonneg
      ((by fun_prop : Continuous fun s ↦ rexp (-lam * ((t : ℝ) - s))).mul
        ((hW_cont ω).comp continuous_real_toNNReal)).continuousOn
    have hlim' : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((t : ℝ) / (n + 1 : ℝ)) • (rexp (-lam * ((t : ℝ) - u n k)) * W (u n k).toNNReal ω))
        atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), rexp (-lam * ((t : ℝ) - s)) * W s.toNNReal ω)) := by
      simpa only [u, zero_add, sub_zero, Pi.mul_apply, Function.comp_apply] using hlim
    simpa only [Sn, stationaryOUProcess_def, ouNoiseXProcess_def, Real.toNNReal_coe] using
      (tendsto_const_nhds.sub (hlim'.const_mul lam))
  exact (stronglyMeasurable_of_tendsto atTop (fun n ↦ (hSn_meas n).stronglyMeasurable)
    (tendsto_pi_nhds.mpr hSn_tend)).measurable

end Papers.arxiv_2301_09225

end
