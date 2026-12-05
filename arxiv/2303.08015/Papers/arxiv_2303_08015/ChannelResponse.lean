module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuting Fang, Stuart T. Johnston, Matt
   Faria, Xinyu Huang, Andrew W. Eckford, Jamie Evans, "Molecular Communication for Quorum
   Sensing Inspired Cooperative Drug Delivery", arXiv:2303.08015 (v1),
   https://arxiv.org/abs/2303.08015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Continuous Channel Responses for Quorum Sensing Molecular Communication

Formalization under standard Lean axioms of the diffusive molecular communication channel
responses under continuous point emission in three-dimensional Euclidean space `ℝ³`, following
Section III and Appendix B of Fang et al. (`arXiv:2303.08015v1`).

## Main declarations

* `Papers.arxiv_2303_08015.integrableOn_rpow_neg_three_halves_exp`,
  `Papers.arxiv_2303_08015.integral_rpow_neg_three_halves_exp`: inverse-Gaussian Laplace
  integrability and closed-form evaluation
  `∫₀^∞ t^(-3/2) exp(-a²/t - b t) dt = (√π / a) e^(-2a√b)` for `0 < a` and `0 ≤ b` (via
  Euler's inverted Gamma integral at `b = 0` and Macdonald's modified Bessel function `K_{1/2}`
  at `0 < b`).
* `Papers.arxiv_2303_08015.passiveImpulseUCA`,
  `Papers.arxiv_2303_08015.passiveContinuousKernel`,
  `Papers.arxiv_2303_08015.passiveImpulseUCA_eq_volume_ball`,
  `Papers.arxiv_2303_08015.passiveContinuousKernel_eq_integral_uca`,
  `Papers.arxiv_2303_08015.passiveContinuousKernel_anti_dist`: passive spherical receiver
  uniform-concentration impulse response, 3D ball volume identification, steady-state continuous
  emission kernel, and distance antitonicity.
* `Papers.arxiv_2303_08015.passiveSelfResponse`,
  `Papers.arxiv_2303_08015.passiveSelfResponse_eq`,
  `Papers.arxiv_2303_08015.passiveSelfResponse_nonneg`,
  `Papers.arxiv_2303_08015.passiveSelfResponse_pos`,
  `Papers.arxiv_2303_08015.yukawaGreens3D`,
  `Papers.arxiv_2303_08015.passiveInteriorSteady`,
  `Papers.arxiv_2303_08015.tendsto_passiveInteriorSteady_nhdsGT_zero`,
  `Papers.arxiv_2303_08015.passiveSelfResponse_eq_ball_integral`: steady-state passive
  self-response for emission from the receiver center, its limit from the interior steady-state
  formula as `d → 0⁺`, and its exact representation as the 3D ball integral of the screened
  Yukawa Green's function.
* `Papers.arxiv_2303_08015.absorbingImpulseHittingRate`,
  `Papers.arxiv_2303_08015.absorbingContinuousKernel`,
  `Papers.arxiv_2303_08015.absorbingContinuousKernel_eq_integral`,
  `Papers.arxiv_2303_08015.absorbingImpulseHittingRate_integral_interior`,
  `Papers.arxiv_2303_08015.absorbingImpulseHittingRate_interior_counterexample`: spherical
  absorbing receiver hitting rate, repaired exterior steady-state hitting rate
  (`R_ab < ‖x_ab - x_i‖`), exact evaluation for interior nonzero transmitters
  (`0 < ‖x_ab - x_i‖ < R_ab`), and a concrete counterexample on `EuclideanSpace ℝ (Fin 3)`
  showing that the exterior domain condition cannot be relaxed to `‖x_ab - x_i‖ ≠ 0`.

## Source correspondence

* `QS_drugDelivery_Final_arXiv.tex` (Section III & Appendix B):
  - `\label{Theorem:continuous,any}`, Eq. (1), and Appendix B Eq. (14):
    `passiveImpulseUCA`, `passiveContinuousKernel`, `passiveImpulseUCA_eq_volume_ball`,
    `passiveContinuousKernel_eq_integral_uca`, `passiveContinuousKernel_anti_dist`.
  - `\label{Theorem:continuous,0}`, Eq. (2), and Appendix B Eqs. (15)–(17):
    `passiveSelfResponse`, `passiveSelfResponse_eq`, `passiveSelfResponse_nonneg`,
    `passiveSelfResponse_pos`, `yukawaGreens3D`, `passiveInteriorSteady`,
    `tendsto_passiveInteriorSteady_nhdsGT_zero`, `passiveSelfResponse_eq_ball_integral`.
  - `\label{Theorem:continuous,any,ab}`, Eq. (3), and Appendix B Eq. (18):
    `absorbingImpulseHittingRate`, `absorbingContinuousKernel`,
    `absorbingContinuousKernel_eq_integral`, `absorbingImpulseHittingRate_integral_interior`,
    `absorbingImpulseHittingRate_interior_counterexample`.

## Formalization Notes

* In `arXiv:2303.08015v1`, Section III (`\label{Theorem:continuous,any,ab}`, Eq. (3)), the
  steady-state hitting rate at an absorbing sphere of radius `R_ab` is stated for all nonzero
  separations `‖x_ab - x_i‖ ≠ 0`. Integrating the first-passage hitting-rate density of Appendix B
  Eq. (18) over `(0, ∞)` yields Eq. (3) when the point transmitter lies strictly outside the
  absorbing sphere (`R_ab < ‖x_ab - x_i‖`), whereas for an interior nonzero point source
  (`0 < ‖x_ab - x_i‖ < R_ab`) the integral equals
  `-exp (√(k_D / D_D) * (‖x_ab - x_i‖ - R_ab)) * (q_D * R_ab / ‖x_ab - x_i‖)` (which is negative)
  and Eq. (3) exceeds the emission rate `q_D` when `k_D = 0`.
* In Section III (`\label{Theorem:continuous,0}`, Eq. (2)), the steady-state passive self-response
  has `k_QS ^ (3 / 2)` in the denominator and implicitly requires `0 < D_QS` and `0 < k_QS`.
* In Appendix B, the section heading duplicates
  `\ref{Theorem:continuous,any}` in place of `\ref{Theorem:continuous,0}`, and the final
  sentence writes `k_{QS}` and `q_{QS}` instead of `k_D` and `q_D`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped Topology

namespace Papers.arxiv_2303_08015

/-! ### Inverse-Gaussian Laplace integral -/

/-- Integrability of the inverse-Gaussian Laplace integrand
`t ↦ t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - b * t)` on `(0, ∞)` for `0 < a` and
`0 ≤ b`. -/
theorem integrableOn_rpow_neg_three_halves_exp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - b * t))
      (Set.Ioi 0) := by
  have hbase := TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi
    (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos ha)
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t)))
      (Set.Ioi 0) :=
    hbase.congr_fun (fun t _ ↦ by norm_num) measurableSet_Ioi
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hexp : Real.exp (-(a ^ 2 / t) - b * t) ≤ Real.exp (-(a ^ 2 / t)) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hb ht.le])
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.le _)

private lemma integral_rpow_neg_three_halves_exp_zero {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - 0 * t) =
      (Real.sqrt Real.pi / a) * Real.exp (-2 * a * Real.sqrt 0) := by
  have h := TauCeti.integral_rpow_mul_exp_neg_div_Ioi
    (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos ha)
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - 0 * t)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-((1 / 2 : ℝ) + 1)) * Real.exp (-(a ^ 2 / t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 2
    · norm_num
    · ring
  have hpow : (1 / a ^ 2) ^ (1 / 2 : ℝ) = 1 / a := by
    rw [one_div, Real.inv_rpow (sq_nonneg a), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le, one_div]
  rw [hcongr, h, Real.Gamma_one_half_eq, hpow]
  simp only [Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, one_div_mul_eq_div]

private lemma integral_rpow_neg_three_halves_exp_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - b * t) =
      (Real.sqrt Real.pi / a) * Real.exp (-2 * a * Real.sqrt b) := by
  let g : ℝ → ℝ := fun u ↦ u ^ (-1 / 2 : ℝ) * Real.exp (-(a ^ 2 * u) - b / u)
  have hinv : ∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - b * t) =
      ∫ u in Set.Ioi (0 : ℝ), g u := by
    rw [← integral_comp_rpow_Ioi g (p := -1) (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [g]
    rw [smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one,
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, div_inv_eq_mul, ← mul_assoc,
      ← Real.rpow_add ht]
    congr 2
    ring
  set c : ℝ := Real.sqrt b / a
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hb) ha
  have hscale : ∫ u in Set.Ioi (0 : ℝ), g u = c * ∫ w in Set.Ioi (0 : ℝ), g (c * w) := by
    have hs := integral_comp_mul_left_Ioi g 0 hc
    rw [mul_zero, smul_eq_mul] at hs
    rw [hs, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  set x : ℝ := 2 * a * Real.sqrt b
  have hx : 0 < x := by positivity
  have hcpow : c * c ^ (-1 / 2 : ℝ) = Real.sqrt c := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv, Real.div_sqrt]
  have hbasset : c * ∫ w in Set.Ioi (0 : ℝ), g (c * w) =
      2 * Real.sqrt c * Real.besselK (1 / 2) x := by
    rw [Real.besselK_eq_basset_integral (1 / 2) hx,
      show 2 * Real.sqrt c * ((1 / 2) * ∫ w in Set.Ioi (0 : ℝ),
        w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(x / 2) * (w + w⁻¹))) =
        Real.sqrt c * ∫ w in Set.Ioi (0 : ℝ),
          w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(x / 2) * (w + w⁻¹)) by ring,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
    dsimp only [g]
    rw [Real.mul_rpow hc.le hw.le]
    have hexp : -(a ^ 2 * (c * w)) - b / (c * w) = -(x / 2) * (w + w⁻¹) := by
      obtain ⟨sb, hsb, rfl⟩ : ∃ sb : ℝ, 0 < sb ∧ sb ^ 2 = b :=
        ⟨Real.sqrt b, Real.sqrt_pos.mpr hb, Real.sq_sqrt hb.le⟩
      dsimp only [c, x]
      rw [Real.sqrt_sq hsb.le]
      field_simp [ha.ne', hsb.ne', hw.ne']
      ring
    rw [hexp, show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num]
    linear_combination w ^ (-1 / 2 : ℝ) * Real.exp (-(x / 2) * (w + w⁻¹)) * hcpow
  rw [hinv, hscale, hbasset, Real.besselK_one_half hx]
  have hconst : 2 * Real.sqrt c * Real.sqrt (Real.pi / (2 * x)) = Real.sqrt Real.pi / a := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (by positivity), div_pow,
      Real.sq_sqrt Real.pi_pos.le]
    dsimp only [c, x]
    field_simp [ha.ne', (Real.sqrt_pos.mpr hb).ne']
  rw [show 2 * Real.sqrt c * (Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x)) =
      (2 * Real.sqrt c * Real.sqrt (Real.pi / (2 * x))) * Real.exp (-x) by ring,
    hconst, show -x = -2 * a * Real.sqrt b by dsimp only [x]; ring]

/-- **Inverse-Gaussian Laplace integral**: for `0 < a` and `0 ≤ b`,
`∫ t in Set.Ioi 0, t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - b * t) =`
`(Real.sqrt Real.pi / a) * Real.exp (-2 * a * Real.sqrt b)`. -/
theorem integral_rpow_neg_three_halves_exp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - b * t) =
      (Real.sqrt Real.pi / a) * Real.exp (-2 * a * Real.sqrt b) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · exact integral_rpow_neg_three_halves_exp_zero ha
  · exact integral_rpow_neg_three_halves_exp_pos ha hb_pos

/-! ### Passive spherical receiver under continuous emission -/

/-- Instantaneous expected observation rate at time `t` for a spherical passive receiver of radius
`R₀` centered at `x_i` under the uniform concentration assumption, due to continuous emission at
mean rate `q_QS` from `x_j` with diffusion coefficient `D_QS` and degradation rate `k_QS`. -/
def passiveImpulseUCA (R₀ q_QS D_QS k_QS : ℝ) (x_i x_j : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : ℝ :=
  q_QS * ((4 / 3 * Real.pi * R₀ ^ 3) / (4 * Real.pi * D_QS * t) ^ (3 / 2 : ℝ) *
    Real.exp (-(‖x_i - x_j‖ ^ 2 / (4 * D_QS * t)) - k_QS * t))

/-- Unfolding lemma for `passiveImpulseUCA`. -/
theorem passiveImpulseUCA_def (R₀ q_QS D_QS k_QS : ℝ) (x_i x_j : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    passiveImpulseUCA R₀ q_QS D_QS k_QS x_i x_j t =
      q_QS * ((4 / 3 * Real.pi * R₀ ^ 3) / (4 * Real.pi * D_QS * t) ^ (3 / 2 : ℝ) *
        Real.exp (-(‖x_i - x_j‖ ^ 2 / (4 * D_QS * t)) - k_QS * t)) :=
  rfl

/-- Asymptotic expected number of molecules observed at a spherical passive receiver of radius `R₀`
centered at `x_i` due to continuous emission at mean rate `q_QS` from `x_j ≠ x_i` under the
uniform concentration assumption. -/
def passiveContinuousKernel (R₀ q_QS D_QS k_QS : ℝ)
    (x_i x_j : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-Real.sqrt (k_QS / D_QS) * ‖x_i - x_j‖) * q_QS * R₀ ^ 3 /
    (3 * D_QS * ‖x_i - x_j‖)

/-- Unfolding lemma for `passiveContinuousKernel`. -/
theorem passiveContinuousKernel_def (R₀ q_QS D_QS k_QS : ℝ)
    (x_i x_j : EuclideanSpace ℝ (Fin 3)) :
    passiveContinuousKernel R₀ q_QS D_QS k_QS x_i x_j =
      Real.exp (-Real.sqrt (k_QS / D_QS) * ‖x_i - x_j‖) * q_QS * R₀ ^ 3 /
        (3 * D_QS * ‖x_i - x_j‖) :=
  rfl

/-- Symmetry of `passiveContinuousKernel` in the transmitter and receiver positions. -/
theorem passiveContinuousKernel_symm (R₀ q_QS D_QS k_QS : ℝ)
    (x_i x_j : EuclideanSpace ℝ (Fin 3)) :
    passiveContinuousKernel R₀ q_QS D_QS k_QS x_j x_i =
      passiveContinuousKernel R₀ q_QS D_QS k_QS x_i x_j := by
  simp only [passiveContinuousKernel_def, norm_sub_rev]

/-- Nonnegativity of `passiveContinuousKernel` for nonnegative physical parameters. -/
theorem passiveContinuousKernel_nonneg {R₀ q_QS D_QS : ℝ} (k_QS : ℝ)
    (x_i x_j : EuclideanSpace ℝ (Fin 3)) (hR : 0 ≤ R₀) (hq : 0 ≤ q_QS) (hD : 0 ≤ D_QS) :
    0 ≤ passiveContinuousKernel R₀ q_QS D_QS k_QS x_i x_j := by
  rw [passiveContinuousKernel_def]
  positivity

/-- Identification of the spherical receiver volume factor `(4 / 3) * π * R₀ ^ 3` in
`passiveImpulseUCA` with the 3D Lebesgue volume of `Metric.ball x_i R₀` for `0 ≤ R₀`. -/
theorem passiveImpulseUCA_eq_volume_ball {R₀ : ℝ} (hR : 0 ≤ R₀)
    (x_i : EuclideanSpace ℝ (Fin 3)) :
    (4 / 3 : ℝ) * Real.pi * R₀ ^ 3 = (MeasureTheory.volume (Metric.ball x_i R₀)).toReal := by
  rw [EuclideanSpace.volume_ball_fin_three x_i R₀, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Time-integral identity for the passive spherical receiver under continuous emission: for
`x_i ≠ x_j`, `0 < D_QS`, and `0 ≤ k_QS`, integrating `passiveImpulseUCA` over `(0, ∞)` yields
`passiveContinuousKernel`. -/
theorem passiveContinuousKernel_eq_integral_uca (R₀ q_QS : ℝ) {D_QS k_QS : ℝ}
    {x_i x_j : EuclideanSpace ℝ (Fin 3)} (hne : x_i ≠ x_j) (hD : 0 < D_QS) (hk : 0 ≤ k_QS) :
    ∫ t in Set.Ioi (0 : ℝ), passiveImpulseUCA R₀ q_QS D_QS k_QS x_i x_j t =
      passiveContinuousKernel R₀ q_QS D_QS k_QS x_i x_j := by
  set d : ℝ := ‖x_i - x_j‖
  have hd : 0 < d := norm_sub_pos_iff.mpr hne
  set a : ℝ := d / (2 * Real.sqrt D_QS)
  have ha : 0 < a := div_pos hd (mul_pos two_pos (Real.sqrt_pos.mpr hD))
  set C : ℝ := q_QS * (4 / 3 * Real.pi * R₀ ^ 3) / (4 * Real.pi * D_QS) ^ (3 / 2 : ℝ)
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), passiveImpulseUCA R₀ q_QS D_QS k_QS x_i x_j t) =
      C * ∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - k_QS * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [passiveImpulseUCA_def]
    have hpow : (4 * Real.pi * D_QS * t) ^ (3 / 2 : ℝ) =
        (4 * Real.pi * D_QS) ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (by positivity) ht.le
    have htpow : (t ^ (3 / 2 : ℝ))⁻¹ = t ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg ht.le]
      congr 1; norm_num
    have hexp : -(d ^ 2 / (4 * D_QS * t)) - k_QS * t = -(a ^ 2 / t) - k_QS * t := by
      dsimp only [a]
      rw [div_pow, mul_pow, Real.sq_sqrt hD.le]
      ring
    rw [hpow, hexp]
    dsimp only [C]
    rw [div_eq_mul_inv (4 / 3 * Real.pi * R₀ ^ 3), mul_inv, htpow]
    ring
  rw [hcongr, integral_rpow_neg_three_halves_exp ha hk, passiveContinuousKernel_def]
  have h4piD : (4 * Real.pi * D_QS) ^ (3 / 2 : ℝ) =
      8 * Real.pi * Real.sqrt Real.pi * D_QS * Real.sqrt D_QS := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow,
      show 4 * Real.pi * D_QS = 2 ^ 2 * (Real.pi * D_QS) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two,
      Real.sqrt_mul Real.pi_pos.le]
    ring
  have hexp_eq : -2 * a * Real.sqrt k_QS = -Real.sqrt (k_QS / D_QS) * ‖x_i - x_j‖ := by
    dsimp only [a, d]
    rw [Real.sqrt_div hk]
    field_simp [(Real.sqrt_pos.mpr hD).ne']
  rw [hexp_eq]
  dsimp only [C, a, d]
  rw [h4piD]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    hD.ne', (Real.sqrt_pos.mpr hD).ne', hd.ne']
  ring

/-- Distance antitonicity of `passiveContinuousKernel`: for positive separations
`0 < ‖x₁ - y₁‖ ≤ ‖x₂ - y₂‖` and nonnegative parameters (`0 ≤ R₀`, `0 ≤ q_QS`, `0 < D_QS`,
`0 ≤ k_QS`), the steady-state observation decreases with separation distance. -/
theorem passiveContinuousKernel_anti_dist {R₀ q_QS D_QS k_QS : ℝ}
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : 0 < ‖x₁ - y₁‖) (hdist : ‖x₁ - y₁‖ ≤ ‖x₂ - y₂‖)
    (hR : 0 ≤ R₀) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 ≤ k_QS) :
    passiveContinuousKernel R₀ q_QS D_QS k_QS x₂ y₂ ≤
      passiveContinuousKernel R₀ q_QS D_QS k_QS x₁ y₁ := by
  rw [passiveContinuousKernel_def, passiveContinuousKernel_def]
  have hsqrt : 0 ≤ Real.sqrt (k_QS / D_QS) :=
    Real.sqrt_zero ▸ Real.sqrt_le_sqrt (div_nonneg hk hD.le)
  have hnum : Real.exp (-Real.sqrt (k_QS / D_QS) * ‖x₂ - y₂‖) * q_QS * R₀ ^ 3 ≤
      Real.exp (-Real.sqrt (k_QS / D_QS) * ‖x₁ - y₁‖) * q_QS * R₀ ^ 3 := by
    have hexp : Real.exp (-Real.sqrt (k_QS / D_QS) * ‖x₂ - y₂‖) ≤
        Real.exp (-Real.sqrt (k_QS / D_QS) * ‖x₁ - y₁‖) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp hq) (pow_nonneg hR 3)
  have hden_pos : 0 < 3 * D_QS * ‖x₁ - y₁‖ := mul_pos (mul_pos three_pos hD) hd₁
  have hden : 3 * D_QS * ‖x₁ - y₁‖ ≤ 3 * D_QS * ‖x₂ - y₂‖ := by nlinarith
  exact div_le_div₀ (by positivity) hnum hden_pos hden

/-! ### Passive spherical receiver self-response and Yukawa ball integral -/

/-- Steady-state expected number of molecules observed at a spherical passive receiver of radius
`R₀` due to continuous emission at mean rate `q_QS` from its own center. -/
def passiveSelfResponse (R₀ q_QS D_QS k_QS : ℝ) : ℝ :=
  (q_QS / (D_QS * k_QS ^ (3 / 2 : ℝ))) *
    (D_QS * Real.sqrt k_QS - Real.sqrt D_QS * Real.exp (-Real.sqrt (k_QS / D_QS) * R₀) *
      (Real.sqrt (D_QS * k_QS) + k_QS * R₀))

/-- Unfolding lemma for `passiveSelfResponse`. -/
theorem passiveSelfResponse_def (R₀ q_QS D_QS k_QS : ℝ) :
    passiveSelfResponse R₀ q_QS D_QS k_QS =
      (q_QS / (D_QS * k_QS ^ (3 / 2 : ℝ))) *
        (D_QS * Real.sqrt k_QS - Real.sqrt D_QS * Real.exp (-Real.sqrt (k_QS / D_QS) * R₀) *
          (Real.sqrt (D_QS * k_QS) + k_QS * R₀)) :=
  rfl

/-- Simplified dimensionless form of `passiveSelfResponse` for `0 < D_QS` and `0 < k_QS`. -/
theorem passiveSelfResponse_eq (R₀ q_QS : ℝ) {D_QS k_QS : ℝ} (hD : 0 < D_QS) (hk : 0 < k_QS) :
    passiveSelfResponse R₀ q_QS D_QS k_QS =
      (q_QS / k_QS) * (1 - (1 + Real.sqrt (k_QS / D_QS) * R₀) *
        Real.exp (-Real.sqrt (k_QS / D_QS) * R₀)) := by
  rw [passiveSelfResponse_def]
  obtain ⟨sD, hsD, rfl⟩ : ∃ sD : ℝ, 0 < sD ∧ sD ^ 2 = D_QS :=
    ⟨Real.sqrt D_QS, Real.sqrt_pos.mpr hD, Real.sq_sqrt hD.le⟩
  obtain ⟨sk, hsk, rfl⟩ : ∃ sk : ℝ, 0 < sk ∧ sk ^ 2 = k_QS :=
    ⟨Real.sqrt k_QS, Real.sqrt_pos.mpr hk, Real.sq_sqrt hk.le⟩
  have hk32 : (sk ^ 2) ^ (3 / 2 : ℝ) = sk ^ 3 := by
    rw [← Real.rpow_natCast sk 2, ← Real.rpow_mul hsk.le]
    norm_num
  rw [hk32, Real.sqrt_mul (sq_nonneg sD), Real.sqrt_div (sq_nonneg sk),
    Real.sqrt_sq hsD.le, Real.sqrt_sq hsk.le]
  field_simp [hsD.ne', hsk.ne']

/-- Nonnegativity of `passiveSelfResponse` for nonnegative parameters. -/
theorem passiveSelfResponse_nonneg {R₀ q_QS D_QS k_QS : ℝ}
    (hR : 0 ≤ R₀) (hq : 0 ≤ q_QS) (hD : 0 ≤ D_QS) (hk : 0 ≤ k_QS) :
    0 ≤ passiveSelfResponse R₀ q_QS D_QS k_QS := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · simp [passiveSelfResponse_def]
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · simp [passiveSelfResponse_def]
  rw [passiveSelfResponse_eq R₀ q_QS hD_pos hk_pos]
  set u : ℝ := Real.sqrt (k_QS / D_QS) * R₀
  have hu : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) hR
  have hbound : (1 + u) * Real.exp (-u) ≤ 1 := by
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    calc (1 + u) * Real.exp (-u)
        ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show -Real.sqrt (k_QS / D_QS) * R₀ = -u by dsimp only [u]; ring]
  exact mul_nonneg (div_nonneg hq hk_pos.le) (sub_nonneg.mpr hbound)

/-- Strict positivity of `passiveSelfResponse` for strictly positive parameters. -/
theorem passiveSelfResponse_pos {R₀ q_QS D_QS k_QS : ℝ}
    (hR : 0 < R₀) (hq : 0 < q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS) :
    0 < passiveSelfResponse R₀ q_QS D_QS k_QS := by
  rw [passiveSelfResponse_eq R₀ q_QS hD hk]
  set u : ℝ := Real.sqrt (k_QS / D_QS) * R₀
  have hu : 0 < u := mul_pos (Real.sqrt_pos.mpr (div_pos hk hD)) hR
  have hbound : (1 + u) * Real.exp (-u) < 1 := by
    have h1 : 1 + u < Real.exp u := by linarith [Real.add_one_lt_exp hu.ne']
    calc (1 + u) * Real.exp (-u)
        < Real.exp u * Real.exp (-u) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show -Real.sqrt (k_QS / D_QS) * R₀ = -u by dsimp only [u]; ring]
  exact mul_pos (div_pos hq hk) (sub_pos.mpr hbound)

/-- Three-dimensional screened Yukawa Green's function for point emission at rate `q_QS` with
diffusivity `D_QS` and degradation rate `k_QS`. -/
def yukawaGreens3D (q_QS D_QS k_QS : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q_QS / (4 * Real.pi * D_QS * ‖y - x‖) *
    Real.exp (-Real.sqrt (k_QS / D_QS) * ‖y - x‖)

/-- Unfolding lemma for `yukawaGreens3D`. -/
theorem yukawaGreens3D_def (q_QS D_QS k_QS : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) :
    yukawaGreens3D q_QS D_QS k_QS y x =
      q_QS / (4 * Real.pi * D_QS * ‖y - x‖) *
        Real.exp (-Real.sqrt (k_QS / D_QS) * ‖y - x‖) :=
  rfl

/-- Steady-state passive receiver response when the point transmitter `x_j` lies inside the
receiver ball (`0 < ‖x_i - x_j‖ < R₀`). -/
def passiveInteriorSteady (R₀ q_QS D_QS k_QS : ℝ)
    (x_i x_j : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q_QS / (2 * k_QS ^ 2)) * (2 * k_QS -
    Real.exp (-Real.sqrt (k_QS / D_QS) * (R₀ + ‖x_i - x_j‖)) *
      ((-1 + Real.exp (2 * ‖x_i - x_j‖ * Real.sqrt (k_QS / D_QS))) *
        (Real.sqrt (D_QS * k_QS) + k_QS * R₀) / ‖x_i - x_j‖))

/-- Unfolding lemma for `passiveInteriorSteady`. -/
theorem passiveInteriorSteady_def (R₀ q_QS D_QS k_QS : ℝ)
    (x_i x_j : EuclideanSpace ℝ (Fin 3)) :
    passiveInteriorSteady R₀ q_QS D_QS k_QS x_i x_j =
      (q_QS / (2 * k_QS ^ 2)) * (2 * k_QS -
        Real.exp (-Real.sqrt (k_QS / D_QS) * (R₀ + ‖x_i - x_j‖)) *
          ((-1 + Real.exp (2 * ‖x_i - x_j‖ * Real.sqrt (k_QS / D_QS))) *
            (Real.sqrt (D_QS * k_QS) + k_QS * R₀) / ‖x_i - x_j‖)) :=
  rfl

/-- Limit of the interior steady-state response `passiveInteriorSteady` as the separation distance
`d → 0⁺` along any unit direction `u`: it converges to `passiveSelfResponse R₀ q_QS D_QS k_QS`. -/
theorem tendsto_passiveInteriorSteady_nhdsGT_zero (R₀ q_QS D_QS k_QS : ℝ)
    (hD : 0 < D_QS) (hk : 0 < k_QS) (x_i u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    Tendsto (fun d : ℝ ↦ passiveInteriorSteady R₀ q_QS D_QS k_QS x_i (x_i + d • u))
      (𝓝[>] 0) (𝓝 (passiveSelfResponse R₀ q_QS D_QS k_QS)) := by
  set μ : ℝ := Real.sqrt (k_QS / D_QS)
  have hslope : Tendsto (fun d : ℝ ↦ (-1 + Real.exp (2 * d * μ)) / d)
      (𝓝[>] 0) (𝓝 (2 * μ)) := by
    have hd0 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * μ * t)) (2 * μ) 0 := by
      refine (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * μ)).exp).congr_deriv ?_
      simp [mul_comm]
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (h : 0 < _) ↦ h.ne'
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left (nhdsWithin_mono 0 hsub)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d _
    simp only [smul_eq_mul, zero_add, mul_zero, Real.exp_zero]
    rw [mul_right_comm 2 μ d]
    ring
  have hexp_lim : Tendsto (fun d : ℝ ↦ Real.exp (-μ * (R₀ + d)))
      (𝓝[>] 0) (𝓝 (Real.exp (-μ * R₀))) := by
    have hcont : Continuous fun d : ℝ ↦ Real.exp (-μ * (R₀ + d)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_all : Tendsto
      (fun d : ℝ ↦ (q_QS / (2 * k_QS ^ 2)) * (2 * k_QS -
        Real.exp (-μ * (R₀ + d)) *
          (((-1 + Real.exp (2 * d * μ)) / d) * (Real.sqrt (D_QS * k_QS) + k_QS * R₀))))
      (𝓝[>] 0)
      (𝓝 ((q_QS / (2 * k_QS ^ 2)) * (2 * k_QS -
        Real.exp (-μ * R₀) * ((2 * μ) * (Real.sqrt (D_QS * k_QS) + k_QS * R₀))))) := by
    refine Tendsto.const_mul _ (Tendsto.const_sub _
      (hexp_lim.mul (hslope.mul_const _)))
  have htarget :
      (q_QS / (2 * k_QS ^ 2)) * (2 * k_QS -
        Real.exp (-μ * R₀) * ((2 * μ) * (Real.sqrt (D_QS * k_QS) + k_QS * R₀))) =
      passiveSelfResponse R₀ q_QS D_QS k_QS := by
    rw [passiveSelfResponse_eq R₀ q_QS hD hk]
    dsimp only [μ]
    obtain ⟨sD, hsD, rfl⟩ : ∃ sD : ℝ, 0 < sD ∧ sD ^ 2 = D_QS :=
      ⟨Real.sqrt D_QS, Real.sqrt_pos.mpr hD, Real.sq_sqrt hD.le⟩
    obtain ⟨sk, hsk, rfl⟩ : ∃ sk : ℝ, 0 < sk ∧ sk ^ 2 = k_QS :=
      ⟨Real.sqrt k_QS, Real.sqrt_pos.mpr hk, Real.sq_sqrt hk.le⟩
    rw [Real.sqrt_mul (sq_nonneg sD), Real.sqrt_div (sq_nonneg sk),
      Real.sqrt_sq hsD.le, Real.sqrt_sq hsk.le]
    field_simp [hsD.ne', hsk.ne']
  rw [htarget] at hlim_all
  refine hlim_all.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  have hnorm : ‖x_i - (x_i + d • u)‖ = d := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hd.le, hu, mul_one]
  rw [passiveInteriorSteady_def, hnorm]
  dsimp only [μ]
  ring

private lemma hausdorff_sphere_fin_three (x_i : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    μHE[finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] (Metric.sphere x_i r) =
      ENNReal.ofReal (4 * Real.pi * r ^ 2) := by
  rw [TauCeti.euclideanHausdorffMeasure_sphere x_i hr, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_three 0 1]
  simp only [Nat.reduceSub, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma integrableOn_yukawaGreens3D_ball (q_QS : ℝ) {D_QS : ℝ} (k_QS R₀ : ℝ)
    (hD : 0 < D_QS) (x_i : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun y ↦ yukawaGreens3D q_QS D_QS k_QS y x_i) (Metric.ball x_i R₀) := by
  have hmeas : AEStronglyMeasurable (fun y ↦ yukawaGreens3D q_QS D_QS k_QS y x_i)
      (volume.restrict (Metric.ball x_i R₀)) := by
    simp only [yukawaGreens3D_def]
    exact (Measurable.aestronglyMeasurable (by fun_prop))
  refine ⟨hmeas, ?_⟩
  set C : ℝ := |q_QS| / (4 * Real.pi * D_QS)
  have hC : 0 ≤ C := by positivity
  have hle : (∫⁻ y in Metric.ball x_i R₀, ‖yukawaGreens3D q_QS D_QS k_QS y x_i‖ₑ) ≤
      ENNReal.ofReal C * ∫⁻ y in Metric.ball x_i R₀, ENNReal.ofReal ‖y - x_i‖⁻¹ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun y _ ↦ ?_)
    rw [← ENNReal.ofReal_mul hC, ← ofReal_norm, Real.norm_eq_abs, yukawaGreens3D_def,
      abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * Real.pi * D_QS) (norm_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-Real.sqrt (k_QS / D_QS) * ‖y - x_i‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (by nlinarith [Real.sqrt_nonneg (k_QS / D_QS), norm_nonneg (y - x_i)])
    calc |q_QS| / (4 * Real.pi * D_QS * ‖y - x_i‖) *
          Real.exp (-Real.sqrt (k_QS / D_QS) * ‖y - x_i‖)
        ≤ |q_QS| / (4 * Real.pi * D_QS * ‖y - x_i‖) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C * ‖y - x_i‖⁻¹ := by dsimp only [C]; rw [mul_one, div_mul_eq_div_div, div_eq_mul_inv]
  have hpolar : (∫⁻ y in Metric.ball x_i R₀, ENNReal.ofReal ‖y - x_i‖⁻¹) =
      ∫⁻ r in Set.Ioo 0 R₀, ENNReal.ofReal (4 * Real.pi * r) := by
    rw [TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere x_i R₀ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hconst : ∫⁻ _ in Metric.sphere x_i r, ENNReal.ofReal r⁻¹
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] =
        ENNReal.ofReal r⁻¹ *
          μHE[finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] (Metric.sphere x_i r) :=
      setLIntegral_const _ _
    have hcongr : ∫⁻ y in Metric.sphere x_i r, ENNReal.ofReal ‖y - x_i‖⁻¹
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] =
        ∫⁻ _ in Metric.sphere x_i r, ENNReal.ofReal r⁻¹
          ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] := by
      refine setLIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
      rw [← dist_eq_norm, mem_sphere.mp hy]
    rw [hcongr, hconst, hausdorff_sphere_fin_three x_i hr.1,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.1.le)]
    congr 1
    field_simp [hr.1.ne']
  have hbound : (∫⁻ r in Set.Ioo 0 R₀, ENNReal.ofReal (4 * Real.pi * r)) < ⊤ := by
    have hmono : (∫⁻ r in Set.Ioo 0 R₀, ENNReal.ofReal (4 * Real.pi * r)) ≤
        ∫⁻ _ in Set.Ioo (0 : ℝ) R₀, ENNReal.ofReal (4 * Real.pi * R₀) :=
      setLIntegral_mono_ae measurable_const.aemeasurable
        (Eventually.of_forall fun r hr ↦
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr.2.le (by positivity)))
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero] at hmono
    exact hmono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  rw [hpolar] at hle
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbound)

/-- Exact 3D ball integral identity for `passiveSelfResponse`: for `0 ≤ R₀`, `0 < D_QS`, and
`0 < k_QS`, `passiveSelfResponse R₀ q_QS D_QS k_QS` equals the Lebesgue integral of
`yukawaGreens3D q_QS D_QS k_QS · x_i` over `Metric.ball x_i R₀`. -/
theorem passiveSelfResponse_eq_ball_integral {R₀ : ℝ} (q_QS : ℝ) {D_QS k_QS : ℝ}
    (hR : 0 ≤ R₀) (hD : 0 < D_QS) (hk : 0 < k_QS) (x_i : EuclideanSpace ℝ (Fin 3)) :
    passiveSelfResponse R₀ q_QS D_QS k_QS =
      ∫ y in Metric.ball x_i R₀, yukawaGreens3D q_QS D_QS k_QS y x_i := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [Metric.ball_zero, Measure.restrict_empty, integral_zero_measure,
      passiveSelfResponse_eq 0 q_QS hD hk]
    simp
  set μ : ℝ := Real.sqrt (k_QS / D_QS)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (div_pos hk hD)
  have hint : IntegrableOn (fun y ↦ yukawaGreens3D q_QS D_QS k_QS y x_i)
      (Metric.ball x_i R₀) :=
    integrableOn_yukawaGreens3D_ball q_QS k_QS R₀ hD x_i
  rw [TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere x_i R₀ hint]
  have hsphere : (∫ r in Set.Ioo 0 R₀, ∫ y in Metric.sphere x_i r,
      yukawaGreens3D q_QS D_QS k_QS y x_i
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1]) =
      ∫ r in Set.Ioo 0 R₀, (q_QS / D_QS) * (r * Real.exp (-μ * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    set val : ℝ := q_QS / (4 * Real.pi * D_QS * r) * Real.exp (-μ * r)
    have hcongr : (∫ y in Metric.sphere x_i r, yukawaGreens3D q_QS D_QS k_QS y x_i
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1]) =
        ∫ _ in Metric.sphere x_i r, val
          ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1] := by
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
      rw [yukawaGreens3D_def, ← dist_eq_norm, mem_sphere.mp hy]
    rw [hcongr, setIntegral_const, Measure.real_def, hausdorff_sphere_fin_three x_i hr.1,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    dsimp only [val]
    field_simp [Real.pi_pos.ne', hD.ne', hr.1.ne']
  rw [hsphere, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
    intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun r ↦ -(r / μ + 1 / μ ^ 2) * Real.exp (-μ * r)
  have hF : ∀ r : ℝ, HasDerivAt F (r * Real.exp (-μ * r)) r := by
    intro r
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t / μ + 1 / μ ^ 2)) (-(1 / μ)) r :=
      (((hasDerivAt_id' r).div_const μ).add_const (1 / μ ^ 2)).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-μ * t)) (-μ * Real.exp (-μ * r)) r :=
      (((hasDerivAt_id' r).const_mul (-μ)).exp).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hμ.ne']
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF r)
    ((by fun_prop : Continuous fun r : ℝ ↦ r * Real.exp (-μ * r)).intervalIntegrable 0 R₀)
  rw [hftc, passiveSelfResponse_eq R₀ q_QS hD hk]
  have hμsq : μ ^ 2 = k_QS / D_QS := Real.sq_sqrt (div_pos hk hD).le
  dsimp only [F]
  simp only [zero_div, zero_add, mul_zero, Real.exp_zero, mul_one]
  set E : ℝ := Real.exp (-μ * R₀)
  field_simp [hμ.ne', hD.ne', hk.ne']
  rw [hμsq]
  field_simp [hD.ne', hk.ne']
  ring

/-! ### Absorbing spherical receiver under continuous emission -/

/-- Instantaneous hitting rate at time `t` at a spherical absorbing receiver of radius `R_ab`
centered at `x_ab`, due to continuous emission at mean rate `q_D` from `x_i` with diffusion
coefficient `D_D` and degradation rate `k_D`. -/
def absorbingImpulseHittingRate (R_ab q_D D_D k_D : ℝ)
    (x_ab x_i : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  q_D * ((R_ab / ‖x_ab - x_i‖) * (1 / Real.sqrt (4 * Real.pi * D_D * t)) *
    ((‖x_ab - x_i‖ - R_ab) / t) *
    Real.exp (-((‖x_ab - x_i‖ - R_ab) ^ 2 / (4 * D_D * t)) - k_D * t))

/-- Unfolding lemma for `absorbingImpulseHittingRate`. -/
theorem absorbingImpulseHittingRate_def (R_ab q_D D_D k_D : ℝ)
    (x_ab x_i : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    absorbingImpulseHittingRate R_ab q_D D_D k_D x_ab x_i t =
      q_D * ((R_ab / ‖x_ab - x_i‖) * (1 / Real.sqrt (4 * Real.pi * D_D * t)) *
        ((‖x_ab - x_i‖ - R_ab) / t) *
        Real.exp (-((‖x_ab - x_i‖ - R_ab) ^ 2 / (4 * D_D * t)) - k_D * t)) :=
  rfl

/-- Asymptotic hitting rate at a spherical absorbing receiver of radius `R_ab` centered at `x_ab`
due to continuous emission at mean rate `q_D` from an exterior point `x_i`. -/
def absorbingContinuousKernel (R_ab q_D D_D k_D : ℝ)
    (x_ab x_i : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (Real.sqrt (k_D / D_D) * (R_ab - ‖x_ab - x_i‖)) * (q_D * R_ab / ‖x_ab - x_i‖)

/-- Unfolding lemma for `absorbingContinuousKernel`. -/
theorem absorbingContinuousKernel_def (R_ab q_D D_D k_D : ℝ)
    (x_ab x_i : EuclideanSpace ℝ (Fin 3)) :
    absorbingContinuousKernel R_ab q_D D_D k_D x_ab x_i =
      Real.exp (Real.sqrt (k_D / D_D) * (R_ab - ‖x_ab - x_i‖)) *
        (q_D * R_ab / ‖x_ab - x_i‖) :=
  rfl

/-- Nonnegativity of `absorbingContinuousKernel` for nonnegative `R_ab` and `q_D`. -/
theorem absorbingContinuousKernel_nonneg {R_ab q_D : ℝ} (D_D k_D : ℝ)
    (x_ab x_i : EuclideanSpace ℝ (Fin 3)) (hR : 0 ≤ R_ab) (hq : 0 ≤ q_D) :
    0 ≤ absorbingContinuousKernel R_ab q_D D_D k_D x_ab x_i := by
  rw [absorbingContinuousKernel_def]
  positivity

/-- Strict positivity of `absorbingContinuousKernel` for `0 < R_ab`, `0 < q_D`, and
`x_ab ≠ x_i`. -/
theorem absorbingContinuousKernel_pos {R_ab q_D : ℝ} (D_D k_D : ℝ)
    {x_ab x_i : EuclideanSpace ℝ (Fin 3)} (hR : 0 < R_ab) (hq : 0 < q_D) (hne : x_ab ≠ x_i) :
    0 < absorbingContinuousKernel R_ab q_D D_D k_D x_ab x_i := by
  have hd : 0 < ‖x_ab - x_i‖ := norm_sub_pos_iff.mpr hne
  rw [absorbingContinuousKernel_def]
  positivity

private lemma absorbingImpulseHittingRate_integral_of_ne {R_ab : ℝ} (q_D : ℝ) {D_D k_D : ℝ}
    {x_ab x_i : EuclideanSpace ℝ (Fin 3)} (hne : ‖x_ab - x_i‖ - R_ab ≠ 0)
    (hD : 0 < D_D) (hk : 0 ≤ k_D) :
    ∫ t in Set.Ioi (0 : ℝ), absorbingImpulseHittingRate R_ab q_D D_D k_D x_ab x_i t =
      (q_D * R_ab / ‖x_ab - x_i‖) * ((‖x_ab - x_i‖ - R_ab) / |‖x_ab - x_i‖ - R_ab|) *
        Real.exp (-Real.sqrt (k_D / D_D) * |‖x_ab - x_i‖ - R_ab|) := by
  set d : ℝ := ‖x_ab - x_i‖
  set δ : ℝ := |d - R_ab|
  have hδ : 0 < δ := abs_pos.mpr hne
  set a : ℝ := δ / (2 * Real.sqrt D_D)
  have ha : 0 < a := div_pos hδ (mul_pos two_pos (Real.sqrt_pos.mpr hD))
  set C : ℝ := q_D * (R_ab / d) * ((d - R_ab) / Real.sqrt (4 * Real.pi * D_D))
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
      absorbingImpulseHittingRate R_ab q_D D_D k_D x_ab x_i t) =
      C * ∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - k_D * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [absorbingImpulseHittingRate_def]
    have hsqrt : Real.sqrt (4 * Real.pi * D_D * t) =
        Real.sqrt (4 * Real.pi * D_D) * Real.sqrt t :=
      Real.sqrt_mul (by positivity) t
    have htpow : (Real.sqrt t)⁻¹ * t⁻¹ = t ^ (-3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_neg_one, ← Real.rpow_add ht]
      congr 1; norm_num
    have hexp : -((d - R_ab) ^ 2 / (4 * D_D * t)) - k_D * t = -(a ^ 2 / t) - k_D * t := by
      dsimp only [a, δ]
      rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hD.le]
      ring
    rw [hsqrt, hexp]
    dsimp only [C]
    rw [one_div, mul_inv, mul_comm (Real.sqrt (4 * Real.pi * D_D))⁻¹ (Real.sqrt t)⁻¹]
    calc q_D * (R_ab / d * ((Real.sqrt t)⁻¹ * (Real.sqrt (4 * Real.pi * D_D))⁻¹) *
          ((d - R_ab) / t) * Real.exp (-(a ^ 2 / t) - k_D * t))
        = (q_D * (R_ab / d) * ((d - R_ab) / Real.sqrt (4 * Real.pi * D_D))) *
            (((Real.sqrt t)⁻¹ * t⁻¹) * Real.exp (-(a ^ 2 / t) - k_D * t)) := by ring
      _ = C * (t ^ (-3 / 2 : ℝ) * Real.exp (-(a ^ 2 / t) - k_D * t)) := by rw [htpow]
  rw [hcongr, integral_rpow_neg_three_halves_exp ha hk]
  have hexp_eq : -2 * a * Real.sqrt k_D = -Real.sqrt (k_D / D_D) * δ := by
    dsimp only [a]
    rw [Real.sqrt_div hk]
    field_simp [(Real.sqrt_pos.mpr hD).ne']
  rw [hexp_eq]
  have hsqrt4piD : Real.sqrt (4 * Real.pi * D_D) = 2 * Real.sqrt Real.pi * Real.sqrt D_D := by
    rw [show 4 * Real.pi * D_D = 2 ^ 2 * (Real.pi * D_D) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, Real.sqrt_mul Real.pi_pos.le]
    ring
  rcases eq_or_ne d 0 with hd0 | hd0
  · simp [C, d, hd0]
  · dsimp only [C, a]
    rw [hsqrt4piD]
    field_simp [hd0, (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr hD).ne', hδ.ne']

/-- **Repaired continuous absorbing-receiver hitting rate**: when the point transmitter `x_i`
lies strictly outside the absorbing sphere (`R_ab < ‖x_ab - x_i‖`), with `0 < D_D` and `0 ≤ k_D`,
integrating `absorbingImpulseHittingRate` over `(0, ∞)` equals `absorbingContinuousKernel`. -/
theorem absorbingContinuousKernel_eq_integral {R_ab : ℝ} (q_D : ℝ) {D_D k_D : ℝ}
    {x_ab x_i : EuclideanSpace ℝ (Fin 3)} (hdist : R_ab < ‖x_ab - x_i‖)
    (hD : 0 < D_D) (hk : 0 ≤ k_D) :
    ∫ t in Set.Ioi (0 : ℝ), absorbingImpulseHittingRate R_ab q_D D_D k_D x_ab x_i t =
      absorbingContinuousKernel R_ab q_D D_D k_D x_ab x_i := by
  have hpos : 0 < ‖x_ab - x_i‖ - R_ab := sub_pos.mpr hdist
  rw [absorbingImpulseHittingRate_integral_of_ne q_D hpos.ne' hD hk,
    abs_of_pos hpos, div_self hpos.ne', mul_one, absorbingContinuousKernel_def,
    show -Real.sqrt (k_D / D_D) * (‖x_ab - x_i‖ - R_ab) =
      Real.sqrt (k_D / D_D) * (R_ab - ‖x_ab - x_i‖) by ring,
    mul_comm]

/-- **Interior transmitter hitting-rate integral**: when the point transmitter `x_i` lies
strictly inside the absorbing sphere (`0 < ‖x_ab - x_i‖ < R_ab`), with `0 < D_D` and `0 ≤ k_D`,
integrating `absorbingImpulseHittingRate` over `(0, ∞)` yields the negated expression
`-Real.exp (Real.sqrt (k_D / D_D) * (‖x_ab - x_i‖ - R_ab)) * (q_D * R_ab / ‖x_ab - x_i‖)`. -/
theorem absorbingImpulseHittingRate_integral_interior {R_ab : ℝ} (q_D : ℝ) {D_D k_D : ℝ}
    {x_ab x_i : EuclideanSpace ℝ (Fin 3)} (hpos : 0 < ‖x_ab - x_i‖)
    (hdist : ‖x_ab - x_i‖ < R_ab) (hD : 0 < D_D) (hk : 0 ≤ k_D) :
    ∫ t in Set.Ioi (0 : ℝ), absorbingImpulseHittingRate R_ab q_D D_D k_D x_ab x_i t =
      -Real.exp (Real.sqrt (k_D / D_D) * (‖x_ab - x_i‖ - R_ab)) *
        (q_D * R_ab / ‖x_ab - x_i‖) := by
  have hneg : ‖x_ab - x_i‖ - R_ab < 0 := sub_neg.mpr hdist
  have hd0 : ‖x_ab - x_i‖ ≠ 0 := hpos.ne'
  rw [absorbingImpulseHittingRate_integral_of_ne q_D hneg.ne hD hk, abs_of_neg hneg,
    div_neg_self hneg.ne,
    show -Real.sqrt (k_D / D_D) * -(‖x_ab - x_i‖ - R_ab) =
      Real.sqrt (k_D / D_D) * (‖x_ab - x_i‖ - R_ab) by ring]
  field_simp [hd0]

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 3)` demonstrating that the exterior domain
condition `R_ab < ‖x_ab - x_i‖` cannot be relaxed to `‖x_ab - x_i‖ ≠ 0`: for an interior point
transmitter at `x_i = (1 / 2) • e₀` inside an absorbing sphere of radius `R_ab = 1` centered at
`0` (`q_D = 1`, `D_D = 1`, `k_D = 0`), the time integral of `absorbingImpulseHittingRate` is `-2`
whereas `absorbingContinuousKernel` evaluates to `2 > q_D`. -/
theorem absorbingImpulseHittingRate_interior_counterexample :
    let R_ab : ℝ := 1
    let x_ab : EuclideanSpace ℝ (Fin 3) := 0
    let x_i : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let q_D : ℝ := 1
    let D_D : ℝ := 1
    let k_D : ℝ := 0
    0 < R_ab ∧ 0 < q_D ∧ 0 < D_D ∧ 0 ≤ k_D ∧ ‖x_ab - x_i‖ ≠ 0 ∧
      (∫ t in Set.Ioi (0 : ℝ), absorbingImpulseHittingRate R_ab q_D D_D k_D x_ab x_i t) = -2 ∧
      absorbingContinuousKernel R_ab q_D D_D k_D x_ab x_i = 2 ∧
      q_D < absorbingContinuousKernel R_ab q_D D_D k_D x_ab x_i := by
  intro R_ab x_ab x_i q_D D_D k_D
  have hnorm : ‖x_ab - x_i‖ = 1 / 2 := by
    dsimp only [x_ab, x_i]
    rw [zero_sub, norm_neg, norm_smul]
    simp
  have hint := absorbingImpulseHittingRate_integral_interior q_D
    (by rw [hnorm]; norm_num : 0 < ‖x_ab - x_i‖)
    (by rw [hnorm]; norm_num : ‖x_ab - x_i‖ < R_ab)
    (by norm_num : 0 < D_D) (by norm_num : 0 ≤ k_D)
  rw [hnorm] at hint
  have hkern : absorbingContinuousKernel R_ab q_D D_D k_D x_ab x_i = 2 := by
    rw [absorbingContinuousKernel_def, hnorm]
    norm_num [R_ab, q_D, D_D, k_D]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hnorm]; norm_num, ?_, hkern, by rw [hkern]; norm_num⟩
  rw [hint]
  norm_num [R_ab, q_D, D_D, k_D]

end Papers.arxiv_2303_08015

end
