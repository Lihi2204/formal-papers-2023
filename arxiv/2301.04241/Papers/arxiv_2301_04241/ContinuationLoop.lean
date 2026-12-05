module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2301_04241.ChebyshevSpectral
public import Papers.arxiv_2301_04241.ClosureReposition
public import Papers.arxiv_2301_04241.FourierFilter

import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian Perturbations, Termination Criterion, and Continuation Loop (§3.6–§3.8)

Formalization of §3.6 (`sec:perturb`), §3.7, and §3.8 of *A Continuation Method for Fitting a
Bandlimited Curve to Points in the Plane* (`arXiv:2301.04241v1`) in Lean with standard Lean axioms,
together with a concrete non-degenerate intended-domain planar curve witness (per-point non-uniform
bandwidths `σ : Fin (n + 1) → ℝ`, the non-uniform singularity counterexample, and the `min_i σ_i`
diagonal-dominance regime are developed in `Papers/arxiv_2301_04241/GaussianSchedule.lean`):

* **Gaussian Perturbations & Collocation (§3.6)**: open Gaussian basis `openGaussianBasis` and
  periodized Gaussian basis `periodicGaussianBasis`, unconditional summability, exact Fourier
  series via Poisson summation (`periodicGaussianBasis_eq_tsum_fourier`), $L$-periodicity,
  $C^\infty$ smoothness (`contDiff_periodicGaussianBasis`), `perturbedPlanarCurve`, strict
  positive definiteness (`posDef_openGaussianMatrix`, `posDef_periodicGaussianMatrix`) and
  unique exact target-point collocation (`existsUnique_openGaussian_perturbation`,
  `existsUnique_periodicGaussian_perturbation`), plus the orthogonal-perturbation characterization
  for recomputed closest footpoints (`tangential_orthogonality_of_closest_point`, Remark
  `rem:perturb1`).
* **Termination Criterion (§3.7)**: differentiation error `openDiffErr` / `closedDiffErr`,
  angle and speed coefficient thresholds (`openAngleThresh`, `openSpeedThresh`,
  `closedAngleThresh`, `closedSpeedThresh`), discrete quadrature variants, exponential-decay mode
  count `modeCountThreshold`, exact identity `exp_neg_decayRate_mul_modeCountThreshold`, scale
  invariance `openAngleThresh_scale_invariant`, and termination criterion `SatisfiesTermination`.
* **Closed-Loop Continuation Algorithm (§3.2, §3.3, §3.8)**: canonical curve-to-angle/speed
  extraction (`curveSpeed`, `curveOpenAngleLift`, `quasiPeriodicExtend`, `curveClosedAngleLift`,
  `windingJump`) and coupled curve-feedback continuation iterations `closedContinuationStep` /
  `closedContinuationIterate` (Fourier filtering with curve-derived winding jump, speed closure via
  `closeContinuousSpeed`, reconstruction, rigid repositioning, periodic Gaussian perturbation, and
  re-extraction of `(theta, speed)` from `γNext`) and `openContinuationStep` /
  `openContinuationIterate` (Chebyshev filtering, reconstruction, rigid repositioning, open Gaussian
  perturbation, and re-extraction of `(theta, speed)` from `γNext`), proving $C^\infty$ smoothness,
  exact $L$-periodicity/closure, and exact target interpolation at every iteration `k ≥ 1`.
* **Intended-Domain Witness**: `ellipseCurve` (`t ↦ (2 cos(2π t), sin(2π t))`) with 4 sample
  nodes, proving non-circular non-constant speed, non-degenerate trigonometric closure
  denominators, nonvanishing repositioning cross-correlation, invertible open and periodic Gaussian
  collocation matrices, and exact curve-feedback continuation-step invariants.

## Main declarations

* `openGaussianBasis`, `periodicGaussianBasis`, `summable_periodicGaussianTerm`,
  `periodicGaussianBasis_eq_tsum_fourier`, `periodicGaussianBasis_periodic`,
  `contDiff_periodicGaussianBasis`, `perturbedPlanarCurve`, `openGaussianMatrix`,
  `periodicGaussianMatrix`, `posDef_openGaussianMatrix`, `posDef_periodicGaussianMatrix`,
  `existsUnique_openGaussian_perturbation`, `existsUnique_periodicGaussian_perturbation`,
  `tangential_orthogonality_of_closest_point`.
* `openDiffErr`, `closedDiffErr`, `openAngleThresh`, `openSpeedThresh`, `closedAngleThresh`,
  `closedSpeedThresh`, `expDecayRate`, `modeCountThreshold`,
  `exp_neg_decayRate_mul_modeCountThreshold`, `openAngleThresh_scale_invariant`,
  `SatisfiesTermination`.
* `curveSpeed`, `curveOpenAngleLift`, `quasiPeriodicExtend`, `curveClosedAngleLift`,
  `windingJump`, `ContinuationState`, `closedContinuationStep`, `closedContinuationIterate`,
  `closedContinuationStep_spec`, `closedContinuationIterate_spec`, `openContinuationStep`,
  `openContinuationIterate`, `openContinuationStep_spec`, `openContinuationIterate_spec`.
* `ellipseCurve`, `ellipseAngle`, `ellipse_intended_domain_witness`.

## Source correspondence

* `test131.tex` (`arXiv:2301.04241v1`), §3.6 (`sec:perturb`,
  `rem:perturb1`, lines 1337–1405): `openGaussianBasis`, `periodicGaussianBasis`,
  `perturbedPlanarCurve`, `gaussianCollocationMatrix`, `existsUnique_openGaussian_perturbation`,
  `existsUnique_periodicGaussian_perturbation`, `tangential_orthogonality_of_closest_point`.
* `test131.tex` (`arXiv:2301.04241v1`), §3.7
  (`eq:delta0`–`eq:delta2`, lines 1407–1522): `openDiffErr`, `closedDiffErr`, `openAngleThresh`,
  `openSpeedThresh`, `closedAngleThresh`, `closedSpeedThresh`, `expDecayRate`,
  `modeCountThreshold`, `exp_neg_decayRate_mul_modeCountThreshold`, `SatisfiesTermination`.
* `test131.tex` (`arXiv:2301.04241v1`), §3.2–§3.8
  (lines 1076–1582): `curveSpeed`, `curveOpenAngleLift`, `curveClosedAngleLift`, `windingJump`,
  `closedContinuationStep`, `closedContinuationIterate`, `closedContinuationStep_spec`,
  `closedContinuationIterate_spec`, `openContinuationStep`, `openContinuationIterate`,
  `openContinuationStep_spec`, `openContinuationIterate_spec`.

## Formalization Notes

See `Papers/arxiv_2301_04241/GaussianSchedule.lean` and `README.md#formalization-notes` (§6) for
per-point non-uniform bandwidth collocation in §3.6 (lines 1345, 1354, 1379–1391).
-/

public section

noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Real Topology Matrix ComplexOrder

namespace Papers.arxiv_2301_04241

/-! ### Part 1: Gaussian Perturbation Basis and Exact Collocation (§3.6) -/

/-- Open-curve Gaussian perturbation basis function
`g_i(t) = exp (-σ ((t - t̃) / L)^2)` (`§3.6`, line 1345). -/
def openGaussianBasis (L σ t0 t : ℝ) : ℝ :=
  Real.exp (-σ * ((t - t0) / L) ^ 2)

theorem openGaussianBasis_def (L σ t0 t : ℝ) :
    openGaussianBasis L σ t0 t = Real.exp (-σ * ((t - t0) / L) ^ 2) := by rfl

theorem openGaussianBasis_pos (L σ t0 t : ℝ) : 0 < openGaussianBasis L σ t0 t :=
  Real.exp_pos _

@[simp, grind =]
theorem openGaussianBasis_self (L σ t0 : ℝ) : openGaussianBasis L σ t0 t0 = 1 := by
  simp [openGaussianBasis_def]

theorem openGaussianBasis_symm (L σ a b : ℝ) :
    openGaussianBasis L σ a b = openGaussianBasis L σ b a := by
  rw [openGaussianBasis_def, openGaussianBasis_def]; congr 2; ring

theorem openGaussianBasis_le_one {L σ t0 t : ℝ} (hσ : 0 ≤ σ) :
    openGaussianBasis L σ t0 t ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((t - t0) / L)])

@[fun_prop] theorem contDiff_openGaussianBasis {m : ℕ∞ω} (L σ t0 : ℝ) :
    ContDiff ℝ m (openGaussianBasis L σ t0) := by
  change ContDiff ℝ m (fun t ↦ Real.exp (-σ * ((t - t0) / L) ^ 2)); fun_prop

theorem openGaussianBasis_decay {L σ t0 t δ : ℝ} (hL : 0 < L) (hσ : 0 ≤ σ)
    (hdist : δ ≤ |t - t0|) (hδ : 0 ≤ δ) :
    openGaussianBasis L σ t0 t ≤ Real.exp (-σ * (δ / L) ^ 2) := by
  rw [openGaussianBasis_def, Real.exp_le_exp]
  have hdiv : δ / L ≤ |t - t0| / L := div_le_div_of_nonneg_right hdist hL.le
  have hsq : (δ / L) ^ 2 ≤ ((t - t0) / L) ^ 2 := by
    have h1 : 0 ≤ δ / L := div_nonneg hδ hL.le
    calc (δ / L) ^ 2 ≤ (|t - t0| / L) ^ 2 := pow_le_pow_left₀ h1 hdiv 2
      _ = ((t - t0) / L) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
  nlinarith

/-- Closed-curve $L$-periodized Gaussian perturbation basis function
`g_i(t) = ∑' k : ℤ, exp (-σ ((t - t̃) / L + k)^2)` (`§3.6`, line 1354). -/
def periodicGaussianBasis (L σ t0 t : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-σ * ((t - t0) / L + (k : ℝ)) ^ 2)

theorem periodicGaussianBasis_def (L σ t0 t : ℝ) :
    periodicGaussianBasis L σ t0 t =
      ∑' k : ℤ, Real.exp (-σ * ((t - t0) / L + (k : ℝ)) ^ 2) := by rfl

/-- Unconditional summability of the integer-shifted Gaussian series for `σ > 0`. -/
theorem summable_periodicGaussianTerm {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-σ * (x + (k : ℝ)) ^ 2)) := by
  let S : ℝ := σ * |x| / Real.pi
  let T : ℝ := σ / Real.pi
  have hT : 0 < T := div_pos hσ Real.pi_pos
  have hu : Summable (fun k : ℤ ↦ Real.exp (-Real.pi * (T * (k : ℝ) ^ 2 - 2 * S * |(k : ℝ)|))) :=
    by simpa only [pow_zero, one_mul, Int.cast_abs] using
      summable_pow_mul_jacobiTheta₂_term_bound S hT 0
  refine (hu.mul_left (Real.exp (-σ * x ^ 2))).of_nonneg_of_le
    (fun k ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hpiT : Real.pi * T = σ := mul_div_cancel₀ σ Real.pi_ne_zero
  have hpiS : Real.pi * S = σ * |x| := mul_div_cancel₀ (σ * |x|) Real.pi_ne_zero
  have hxk : -(2 * σ * x * (k : ℝ)) ≤ 2 * (Real.pi * (S * |(k : ℝ)|)) := by
    have h1 : -(2 * σ * x * (k : ℝ)) ≤ 2 * σ * |x| * |(k : ℝ)| := by
      have hab : -(x * (k : ℝ)) ≤ |x| * |(k : ℝ)| := by
        rw [← abs_mul]; exact neg_le_abs _
      nlinarith
    calc -(2 * σ * x * (k : ℝ)) ≤ 2 * σ * |x| * |(k : ℝ)| := h1
      _ = 2 * (Real.pi * (S * |(k : ℝ)|)) := by
          rw [← mul_assoc Real.pi S, hpiS]; ring
  calc -σ * (x + (k : ℝ)) ^ 2
      = -σ * x ^ 2 - σ * (k : ℝ) ^ 2 - 2 * σ * x * (k : ℝ) := by ring
    _ ≤ -σ * x ^ 2 - σ * (k : ℝ) ^ 2 + 2 * (Real.pi * (S * |(k : ℝ)|)) := by linarith
    _ = -σ * x ^ 2 + -Real.pi * (T * (k : ℝ) ^ 2 - 2 * S * |(k : ℝ)|) := by
        rw [← hpiT]; ring

theorem periodicGaussianBasis_symm (L σ a b : ℝ) :
    periodicGaussianBasis L σ a b = periodicGaussianBasis L σ b a := by
  rw [periodicGaussianBasis_def, periodicGaussianBasis_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]; congr 2; ring

theorem periodicGaussianBasis_pos {L σ t0 t : ℝ} (hσ : 0 < σ) :
    0 < periodicGaussianBasis L σ t0 t := by
  have hs := summable_periodicGaussianTerm hσ ((t - t0) / L)
  have h0 : Real.exp (-σ * ((t - t0) / L + ((0 : ℤ) : ℝ)) ^ 2) ≤
      ∑' k : ℤ, Real.exp (-σ * ((t - t0) / L + (k : ℝ)) ^ 2) :=
    hs.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le
  exact lt_of_lt_of_le (Real.exp_pos _) h0

theorem periodicGaussianBasis_periodic {L σ t0 : ℝ} (hL : L ≠ 0) :
    Function.Periodic (periodicGaussianBasis L σ t0) L := fun t ↦ by
  rw [periodicGaussianBasis_def, periodicGaussianBasis_def, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have harg : (t + L - t0) / L + (((k - 1 : ℤ) : ℝ)) = (t - t0) / L + (k : ℝ) := by
    push_cast; field_simp [hL]; ring
  simp only [Equiv.subRight_apply]; rw [harg]

/-- Exact Poisson-summation Fourier representation of the periodic Gaussian kernel (`ℤ`-sum). -/
theorem periodicGaussianBasis_eq_tsum_fourier {σ : ℝ} (hσ : 0 < σ) (L t0 t : ℝ) :
    (periodicGaussianBasis L σ t0 t : ℂ) =
      (√(Real.pi / σ) : ℂ) * ∑' m : ℤ,
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (((t - t0) / L : ℝ) : ℂ)) := by
  let x : ℝ := (t - t0) / L
  let a : ℂ := ((Real.pi / σ : ℝ) : ℂ)
  let b : ℂ := -Complex.I * (x : ℂ)
  have ha : 0 < a.re := by simp [a, div_pos Real.pi_pos hσ]
  have hpoiss := Complex.tsum_exp_neg_quadratic ha b
  have h_lhs : (∑' m : ℤ, Complex.exp (-Real.pi * a * (m : ℂ) ^ 2 + 2 * Real.pi * b * (m : ℂ))) =
      ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) :=
    tsum_congr fun m ↦ by congr 1; dsimp [a, b]; push_cast; ring
  have h_rhs : (∑' k : ℤ, Complex.exp (-Real.pi / a * ((k : ℂ) + Complex.I * b) ^ 2)) =
      (periodicGaussianBasis L σ t0 t : ℂ) := by
    rw [periodicGaussianBasis_def, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_exp]; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hib : Complex.I * b = (x : ℂ) := by
      dsimp [b]; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hib]; dsimp [a, x]; push_cast; field_simp [hpi, hσc]; ring
  have hsqrt : (1 : ℂ) / a ^ (1 / 2 : ℂ) = (√(Real.pi / σ) : ℂ)⁻¹ := by
    have hpiσ : 0 ≤ Real.pi / σ := (div_pos Real.pi_pos hσ).le
    dsimp [a]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpiσ, Real.sqrt_eq_rpow, one_div]
  rw [h_lhs, h_rhs, hsqrt] at hpoiss
  have hc : (√(Real.pi / σ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (div_pos Real.pi_pos hσ))
  calc (periodicGaussianBasis L σ t0 t : ℂ)
      = (√(Real.pi / σ) : ℂ) *
          ((√(Real.pi / σ) : ℂ)⁻¹ * (periodicGaussianBasis L σ t0 t : ℂ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    _ = (√(Real.pi / σ) : ℂ) * ∑' m : ℤ,
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
            2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) := by rw [← hpoiss]

/-- Identification of `periodicGaussianBasis` with `jacobiTheta₂` in the upper half-plane. -/
theorem periodicGaussianBasis_eq_re_jacobiTheta₂ {σ : ℝ} (hσ : 0 < σ) (L t0 t : ℝ) :
    (periodicGaussianBasis L σ t0 t : ℂ) =
      (√(Real.pi / σ) : ℂ) *
        jacobiTheta₂ (((t - t0) / L : ℝ) : ℂ) (Complex.I * ((Real.pi / σ : ℝ) : ℂ)) := by
  rw [periodicGaussianBasis_eq_tsum_fourier hσ L t0 t]; congr 1
  rw [jacobiTheta₂, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [Equiv.neg_apply, jacobiTheta₂_term]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Every periodic Gaussian basis function `periodicGaussianBasis L σ t̃` is `C^∞` smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_periodicGaussianBasis {m : ℕ∞ω} {L σ : ℝ} (hσ : 0 < σ) (t0 : ℝ) :
    ContDiff ℝ m (periodicGaussianBasis L σ t0) := by
  set τ : ℂ := Complex.I * ((Real.pi / σ : ℝ) : ℂ)
  have hτ : 0 < τ.im := by
    simp only [τ, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    exact div_pos Real.pi_pos hσ
  have hj_diff : Differentiable ℂ (fun z : ℂ ↦ jacobiTheta₂ z τ) :=
    fun z ↦ differentiableAt_jacobiTheta₂_fst z hτ
  have hj_cd : ContDiff ℝ m (fun z : ℂ ↦ jacobiTheta₂ z τ) :=
    (hj_diff.contDiff (n := m)).restrict_scalars ℝ
  have hcomp : ContDiff ℝ m (fun t : ℝ ↦
      Complex.reCLM ((√(Real.pi / σ) : ℂ) * jacobiTheta₂ (((t - t0) / L : ℝ) : ℂ) τ)) := by
    refine Complex.reCLM.contDiff.comp (contDiff_const.mul (hj_cd.comp ?_))
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.sub contDiff_const).div_const L)
  have heq : (fun t : ℝ ↦
      Complex.reCLM ((√(Real.pi / σ) : ℂ) * jacobiTheta₂ (((t - t0) / L : ℝ) : ℂ) τ)) =
      periodicGaussianBasis L σ t0 := by
    ext t
    change (((√(Real.pi / σ) : ℂ) *
      jacobiTheta₂ (((t - t0) / L : ℝ) : ℂ) τ)).re = periodicGaussianBasis L σ t0 t
    rw [← periodicGaussianBasis_eq_re_jacobiTheta₂ hσ L t0 t, Complex.ofReal_re]
  exact heq ▸ hcomp

/-- Planar curve obtained by adding coordinatewise smooth perturbations `∑ c_i g_i(t)`
(`§3.6`, lines 1363, 1369). -/
def perturbedPlanarCurve {n : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin 2))
    (g : Fin (n + 1) → ℝ → ℝ) (cx cy : Fin (n + 1) → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  p t + ∑ i : Fin (n + 1), g i t • planarPoint (cx i) (cy i)

theorem perturbedPlanarCurve_def {n : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin 2))
    (g : Fin (n + 1) → ℝ → ℝ) (cx cy : Fin (n + 1) → ℝ) (t : ℝ) :
    perturbedPlanarCurve p g cx cy t =
      p t + ∑ i : Fin (n + 1), g i t • planarPoint (cx i) (cy i) := by rfl

@[simp, grind =]
theorem coordX_perturbedPlanarCurve {n : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin 2))
    (g : Fin (n + 1) → ℝ → ℝ) (cx cy : Fin (n + 1) → ℝ) (t : ℝ) :
    coordX (perturbedPlanarCurve p g cx cy t) =
      coordX (p t) + ∑ i : Fin (n + 1), cx i * g i t := by
  rw [perturbedPlanarCurve_def, coordX_add, ← coordXCLM_apply (∑ i : Fin (n + 1), _), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordXCLM_apply, coordX_smul, coordX_planarPoint, mul_comm]

@[simp, grind =]
theorem coordY_perturbedPlanarCurve {n : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin 2))
    (g : Fin (n + 1) → ℝ → ℝ) (cx cy : Fin (n + 1) → ℝ) (t : ℝ) :
    coordY (perturbedPlanarCurve p g cx cy t) =
      coordY (p t) + ∑ i : Fin (n + 1), cy i * g i t := by
  rw [perturbedPlanarCurve_def, coordY_add, ← coordYCLM_apply (∑ i : Fin (n + 1), _), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordYCLM_apply, coordY_smul, coordY_planarPoint, mul_comm]

@[fun_prop]
theorem contDiff_perturbedPlanarCurve {n : ℕ} {m : ℕ∞ω}
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} {g : Fin (n + 1) → ℝ → ℝ}
    (hp : ContDiff ℝ m p) (hg : ∀ i, ContDiff ℝ m (g i)) (cx cy : Fin (n + 1) → ℝ) :
    ContDiff ℝ m (perturbedPlanarCurve p g cx cy) := by
  change ContDiff ℝ m (fun t ↦ p t + ∑ i : Fin (n + 1), g i t • planarPoint (cx i) (cy i))
  exact hp.add (ContDiff.sum fun i _ ↦ (hg i).smul contDiff_const)

theorem periodic_perturbedPlanarCurve {n : ℕ} {L : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} {g : Fin (n + 1) → ℝ → ℝ}
    (hp : Function.Periodic p L) (hg : ∀ i, Function.Periodic (g i) L)
    (cx cy : Fin (n + 1) → ℝ) :
    Function.Periodic (perturbedPlanarCurve p g cx cy) L := fun t ↦ by
  simp only [perturbedPlanarCurve_def, hp t]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hg i t]

/-- Collocation matrix `G_{i j} = g_j(t̃_i)` for the linear perturbation systems
(`§3.6`, lines 1378–1388). -/
def gaussianCollocationMatrix {n : ℕ} (g : Fin (n + 1) → ℝ → ℝ) (t0 : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ g j (t0 i)

theorem gaussianCollocationMatrix_apply {n : ℕ} (g : Fin (n + 1) → ℝ → ℝ) (t0 : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) :
    gaussianCollocationMatrix g t0 i j = g j (t0 i) := by rfl

/-- Open-curve Gaussian Gram matrix `G_{i j} = openGaussianBasis L σ (t̃ j) (t̃ i)`. -/
def openGaussianMatrix {n : ℕ} (L σ : ℝ) (t0 : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  gaussianCollocationMatrix (fun j ↦ openGaussianBasis L σ (t0 j)) t0

/-- Closed-curve periodic Gaussian Gram matrix
`G_{i j} = periodicGaussianBasis L σ (t̃ j) (t̃ i)`. -/
def periodicGaussianMatrix {n : ℕ} (L σ : ℝ) (t0 : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  gaussianCollocationMatrix (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0

theorem openGaussianMatrix_def {n : ℕ} (L σ : ℝ) (t0 : Fin (n + 1) → ℝ) :
    openGaussianMatrix L σ t0 =
      gaussianCollocationMatrix (fun j ↦ openGaussianBasis L σ (t0 j)) t0 := by rfl

theorem periodicGaussianMatrix_def {n : ℕ} (L σ : ℝ) (t0 : Fin (n + 1) → ℝ) :
    periodicGaussianMatrix L σ t0 =
      gaussianCollocationMatrix (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0 := by rfl

theorem openGaussianMatrix_apply {n : ℕ} (L σ : ℝ) (t0 : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    openGaussianMatrix L σ t0 i j = openGaussianBasis L σ (t0 j) (t0 i) := by rfl

theorem periodicGaussianMatrix_apply {n : ℕ} (L σ : ℝ) (t0 : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) :
    periodicGaussianMatrix L σ t0 i j = periodicGaussianBasis L σ (t0 j) (t0 i) := by rfl

/-- Exact equivalence between target-point interpolation
`perturbedPlanarCurve p g cx cy (t̃ i) = C i` and the two `(n + 1) × (n + 1)` linear systems
`G *ᵥ cx = dx` and `G *ᵥ cy = dy`. -/
theorem perturbedPlanarCurve_eq_target_iff {n : ℕ} (p : ℝ → EuclideanSpace ℝ (Fin 2))
    (g : Fin (n + 1) → ℝ → ℝ) (t0 : Fin (n + 1) → ℝ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (cx cy : Fin (n + 1) → ℝ) :
    (∀ i : Fin (n + 1), perturbedPlanarCurve p g cx cy (t0 i) = C i) ↔
      gaussianCollocationMatrix g t0 *ᵥ cx = (fun i ↦ coordX (C i - p (t0 i))) ∧
        gaussianCollocationMatrix g t0 *ᵥ cy = (fun i ↦ coordY (C i - p (t0 i))) := by
  simp_rw [planarPoint_ext_iff, coordX_perturbedPlanarCurve, coordY_perturbedPlanarCurve,
    funext_iff, Matrix.mulVec, dotProduct, gaussianCollocationMatrix_apply, coordX_sub, coordY_sub]
  have hcomm : ∀ (v : Fin (n + 1) → ℝ) i,
      ∑ j : Fin (n + 1), g j (t0 i) * v j = ∑ j : Fin (n + 1), v j * g j (t0 i) :=
    fun v i ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨fun h ↦ ⟨fun i ↦ by linarith [(h i).1, hcomm cx i],
      fun i ↦ by linarith [(h i).2, hcomm cy i]⟩,
    fun ⟨hx, hy⟩ i ↦ ⟨by linarith [hx i, hcomm cx i], by linarith [hy i, hcomm cy i]⟩⟩

/-- Strict positive definiteness of the open Gaussian collocation matrix for `L ≠ 0`, `σ > 0`, and
pairwise distinct footpoints `t̃_i`. -/
theorem posDef_openGaussianMatrix {n : ℕ} {L σ : ℝ} (hL : L ≠ 0) (hσ : 0 < σ)
    {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0) :
    (openGaussianMatrix L σ t0).PosDef := by
  let vNN : NNReal := ⟨2 * σ / L ^ 2, by positivity⟩
  have hv_ne : vNN ≠ 0 := by
    apply Subtype.ext_iff.not.mpr
    change 2 * σ / L ^ 2 ≠ 0
    positivity
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 vNN
  have hopen : ∀ W : Set ℝ, IsOpen W → W.Nonempty → W ⊆ Set.univ → μ W ≠ 0 := by
    intro W hW hW_ne _ hzero
    rw [ProbabilityTheory.gaussianReal_apply 0 hv_ne W, setLIntegral_eq_zero_iff
      hW.measurableSet
      (ProbabilityTheory.stronglyMeasurable_gaussianPDF 0 vNN).measurable] at hzero
    have hvol : volume W ≠ 0 := hW.measure_ne_zero volume hW_ne
    have hAE_pos : ∀ x : ℝ, ProbabilityTheory.gaussianPDF 0 vNN x ≠ 0 := fun x ↦
      (ENNReal.ofReal_pos.mpr (ProbabilityTheory.gaussianPDFReal_pos 0 vNN x hv_ne)).ne'
    have hsub : W ⊆ {x : ℝ | ¬(x ∈ W → ProbabilityTheory.gaussianPDF 0 vNN x = 0)} :=
      fun x hx hmem ↦ hAE_pos x (hmem hx)
    exact hvol (measure_mono_null hsub (MeasureTheory.ae_iff.mp hzero))
  have hspd_c : TauCeti.IsStrictlyPositiveDefiniteSub (MeasureTheory.charFun μ) :=
    TauCeti.isStrictlyPositiveDefiniteSub_charFun_of_open_pos μ
      ⟨Set.univ, isOpen_univ, ⟨0, Set.mem_univ 0⟩, hopen⟩
  have hchar_eq : ∀ d : ℝ,
      MeasureTheory.charFun μ d =
        ((Real.exp (-σ * (d / L) ^ 2) : ℝ) : ℂ) := fun d ↦ by
    rw [ProbabilityTheory.charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    have hv : (vNN : ℝ) = 2 * σ / L ^ 2 := by rfl
    rw [hv]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    push_cast; field_simp [hL]
  have hker_c : Matrix.IsStrictlyPosDef
      (fun x y : ℝ ↦ ((Real.exp (-σ * ((x - y) / L) ^ 2) : ℝ) : ℂ)) := by
    convert TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hspd_c using 3
    exact (hchar_eq _).symm
  have hker_r : Matrix.IsStrictlyPosDef (fun x y : ℝ ↦ Real.exp (-σ * ((x - y) / L) ^ 2)) :=
    (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp hker_c
  have heq : openGaussianMatrix L σ t0 =
      Matrix.of fun i j : Fin (n + 1) ↦ Real.exp (-σ * ((t0 i - t0 j) / L) ^ 2) := by
    ext i j; simp [openGaussianMatrix_apply, openGaussianBasis_def]
  exact heq ▸ hker_r.posDef_submatrix ht

theorem isUnit_openGaussianMatrix {n : ℕ} {L σ : ℝ} (hL : L ≠ 0) (hσ : 0 < σ)
    {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0) :
    IsUnit (openGaussianMatrix L σ t0) :=
  (posDef_openGaussianMatrix hL hσ ht).isUnit

/-- Strict positive definiteness of the periodic Gaussian collocation matrix for `σ > 0` and
footpoints `t̃_i` that are pairwise distinct modulo `L`. -/
theorem posDef_periodicGaussianMatrix {n : ℕ} {L σ : ℝ} (hσ : 0 < σ)
    {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ)) :
    (periodicGaussianMatrix L σ t0).PosDef := by
  have hsymm : (periodicGaussianMatrix L σ t0).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, periodicGaussianMatrix_apply]
    exact periodicGaussianBasis_symm L σ (t0 i) (t0 j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun c hc ↦ ?_
  have hc_c : (fun i ↦ (c i : ℂ)) ≠ 0 := fun h ↦ hc (funext fun i ↦ by
    simpa using congrArg Complex.re (congrFun h i))
  let w : ℤ → ℝ := fun m ↦ √(Real.pi / σ) * Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 / σ)
  have hw_pos : ∀ m : ℤ, 0 < w m := fun m ↦
    mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hσ)) (Real.exp_pos _)
  let f : Fin (n + 1) → ℂ := fun j ↦
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t0 j / L : ℝ) : ℂ))
  let S : ℤ → ℝ := fun m ↦
    ‖∑ j : Fin (n + 1), (c j : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t0 j / L : ℝ) : ℂ))‖ ^ 2
  have hS_bd : ∀ m : ℤ, S m ≤ (∑ j : Fin (n + 1), |c j|) ^ 2 := fun m ↦ by
    dsimp [S]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖∑ j : Fin (n + 1), (c j : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t0 j / L : ℝ) : ℂ))‖
        ≤ ∑ j : Fin (n + 1), ‖(c j : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t0 j / L : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin (n + 1), |c j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hnorm1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              ((t0 j / L : ℝ) : ℂ))‖ = 1 := by
            rw [show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t0 j / L : ℝ) : ℂ) =
                (((-2 * Real.pi * (m : ℝ) * (t0 j / L) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hnorm1, mul_one]
  have hw_sum : Summable w := by
    have hz : Summable (fun m : ℤ ↦ Real.exp (-Real.pi * (Real.pi / σ) * (m : ℝ) ^ 2)) := by
      have hsub := summable_periodicGaussianTerm (σ := Real.pi ^ 2 / σ)
        (div_pos (pow_pos Real.pi_pos 2) hσ) 0
      exact hsub.congr fun m ↦ by simp only [zero_add]; congr 1; ring
    exact (hz.mul_left (√(Real.pi / σ))).congr fun m ↦ by dsimp [w]; congr 2; ring
  have hwS_sum : Summable (fun m : ℤ ↦ w m * S m) := by
    refine (hw_sum.mul_left ((∑ j : Fin (n + 1), |c j|) ^ 2)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (hw_pos m).le (sq_nonneg _)) (fun m ↦ ?_)
    rw [mul_comm _ (w m)]; exact mul_le_mul_of_nonneg_left (hS_bd m) (hw_pos m).le
  have hterm_sum (i j : Fin (n + 1)) :
      Summable (fun m : ℤ ↦ (c i : ℂ) * (c j : ℂ) *
        (√(Real.pi / σ) : ℂ) * Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (((t0 i - t0 j) / L : ℝ) : ℂ))) := by
    have hnorm : Summable (fun m : ℤ ↦ ‖(c i : ℂ) * (c j : ℂ) *
        (√(Real.pi / σ) : ℂ) * Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (((t0 i - t0 j) / L : ℝ) : ℂ))‖) := by
      refine (hw_sum.mul_left (|c i| * |c j|)).congr fun m ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hcexp : ‖Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (((t0 i - t0 j) / L : ℝ) : ℂ))‖ =
          Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 / σ) := by
        rw [Complex.norm_exp, show (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
            2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (((t0 i - t0 j) / L : ℝ) : ℂ)) =
              ((-Real.pi ^ 2 * (m : ℝ) ^ 2 / σ : ℝ) : ℂ) +
                ((-2 * Real.pi * (m : ℝ) * ((t0 i - t0 j) / L) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]
      rw [hcexp]; dsimp [w]; ring
    exact hnorm.of_norm
  have hquad_c : ((star c ⬝ᵥ (periodicGaussianMatrix L σ t0 *ᵥ c) : ℝ) : ℂ) =
      ∑' m : ℤ, ((w m * S m : ℝ) : ℂ) := by
    calc ((star c ⬝ᵥ (periodicGaussianMatrix L σ t0 *ᵥ c) : ℝ) : ℂ)
        = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (c i : ℂ) * (c j : ℂ) * (periodicGaussianBasis L σ (t0 j) (t0 i) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, Complex.ofReal_sum,
            Complex.ofReal_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [periodicGaussianMatrix_apply]; ring
      _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑' m : ℤ,
            (c i : ℂ) * (c j : ℂ) * (√(Real.pi / σ) : ℂ) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
                2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (((t0 i - t0 j) / L : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [periodicGaussianBasis_eq_tsum_fourier hσ L (t0 j) (t0 i), ← tsum_mul_left,
            ← tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          ring
      _ = ∑' m : ℤ, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (c i : ℂ) * (c j : ℂ) * (√(Real.pi / σ) : ℂ) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
                2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (((t0 i - t0 j) / L : ℝ) : ℂ)) := by
          have h1 : ∀ i : Fin (n + 1),
              (∑ j : Fin (n + 1), ∑' m : ℤ,
                (c i : ℂ) * (c j : ℂ) * (√(Real.pi / σ) : ℂ) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
                    2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                      (((t0 i - t0 j) / L : ℝ) : ℂ))) =
                ∑' m : ℤ, ∑ j : Fin (n + 1),
                  (c i : ℂ) * (c j : ℂ) * (√(Real.pi / σ) : ℂ) *
                    Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
                      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                        (((t0 i - t0 j) / L : ℝ) : ℂ)) := fun i ↦
            (Summable.tsum_finsetSum (fun j _ ↦ hterm_sum i j)).symm
          simp_rw [h1]
          exact (Summable.tsum_finsetSum (fun i _ ↦
            summable_sum fun j _ ↦ hterm_sum i j)).symm
      _ = ∑' m : ℤ, ((w m * S m : ℝ) : ℂ) := by
          refine tsum_congr fun m ↦ ?_
          rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
          dsimp [w, S]
          rw [Complex.ofReal_mul, Complex.ofReal_exp, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hconj : starRingEnd ℂ (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              ((t0 j / L : ℝ) : ℂ))) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t0 i / L : ℝ) : ℂ)) =
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                (((t0 i - t0 j) / L : ℝ) : ℂ)) := by
            rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
            simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
              map_intCast]
            push_cast; ring
          rw [map_mul, Complex.conj_ofReal, show (c i : ℂ) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((t0 i / L : ℝ) : ℂ)) *
              ((c j : ℂ) * starRingEnd ℂ (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                ((t0 j / L : ℝ) : ℂ)))) = (c i : ℂ) * (c j : ℂ) *
                (starRingEnd ℂ (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                  ((t0 j / L : ℝ) : ℂ))) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                  ((t0 i / L : ℝ) : ℂ))) by ring, hconj]
          have hexp_eq : Complex.exp (-(Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 / (σ : ℂ) -
              2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (((t0 i - t0 j) / L : ℝ) : ℂ)) =
              Complex.exp ((-Real.pi ^ 2 * (m : ℝ) ^ 2 / σ : ℝ) : ℂ) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                  (((t0 i - t0 j) / L : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp_eq]; ring
  have hquad : star c ⬝ᵥ (periodicGaussianMatrix L σ t0 *ᵥ c) = ∑' m : ℤ, w m * S m := by
    have h1 := congrArg Complex.re hquad_c; rw [Complex.ofReal_re] at h1
    have h2 : (∑' m : ℤ, ((w m * S m : ℝ) : ℂ)).re = ∑' m : ℤ, w m * S m := by
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    exact h1.trans h2
  have hnn : 0 ≤ ∑' m : ℤ, w m * S m := tsum_nonneg fun m ↦ mul_nonneg (hw_pos m).le (sq_nonneg _)
  rw [hquad]; refine lt_of_le_of_ne hnn (fun h0 ↦ ?_)
  have hm_zero : ∀ m : ℤ, w m * S m = 0 := fun m ↦ le_antisymm
    ((hwS_sum.le_tsum m fun k _ ↦ mul_nonneg (hw_pos k).le (sq_nonneg _)).trans h0.symm.le)
    (mul_nonneg (hw_pos m).le (sq_nonneg _))
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hdiv : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((t0 i - t0 j) / L : ℝ) : ℂ)) = 1 := by
      have h1 : f i / f j = 1 := by rw [hij, div_self (Complex.exp_ne_zero _)]
      dsimp [f] at h1; rw [← Complex.exp_sub] at h1
      have harg : -2 * (Real.pi : ℂ) * Complex.I * ((t0 i / L : ℝ) : ℂ) -
          -2 * (Real.pi : ℂ) * Complex.I * ((t0 j / L : ℝ) : ℂ) =
          -(2 * (Real.pi : ℂ) * Complex.I * (((t0 i - t0 j) / L : ℝ) : ℂ)) := by push_cast; ring
      rwa [harg, Complex.exp_neg, inv_eq_one] at h1
    rw [Complex.exp_eq_one_iff] at hdiv; obtain ⟨k, hk⟩ := hdiv
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hk' : (((t0 i - t0 j) / L : ℝ) : ℂ) = ((k : ℝ) : ℂ) :=
      mul_left_cancel₀ h2piI (by simpa [mul_comm (k : ℂ)] using hk)
    exact ht_mod i j hne k (Complex.ofReal_injective hk')
  have hvan : ∀ m : Fin (n + 1), ∑ j : Fin (n + 1), (c j : ℂ) * f j ^ (m : ℕ) = 0 := fun m ↦ by
    have hSm : S (m : ℤ) = 0 := (mul_eq_zero.mp (hm_zero m)).resolve_left (hw_pos m).ne'
    have hnorm0 : ‖∑ j : Fin (n + 1), (c j : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) *
          ((t0 j / L : ℝ) : ℂ))‖ = 0 := sq_eq_zero_iff.mp hSm
    rw [norm_eq_zero] at hnorm0; convert hnorm0 using 2 with j
    dsimp [f]; rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
  exact hc_c (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hvan)

theorem isUnit_periodicGaussianMatrix {n : ℕ} {L σ : ℝ} (hσ : 0 < σ)
    {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ)) :
    IsUnit (periodicGaussianMatrix L σ t0) :=
  (posDef_periodicGaussianMatrix hσ ht_mod).isUnit

/-- Generic unique collocation solver for any invertible `(n + 1) × (n + 1)` matrix `G`. -/
theorem existsUnique_perturbationCoeffs_of_isUnit {n : ℕ}
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) (g : Fin (n + 1) → ℝ → ℝ) (t0 : Fin (n + 1) → ℝ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (hG : IsUnit (gaussianCollocationMatrix g t0)) :
    ∃! c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      ∀ i : Fin (n + 1), perturbedPlanarCurve p g c.1 c.2 (t0 i) = C i := by
  let G := gaussianCollocationMatrix g t0
  let dx : Fin (n + 1) → ℝ := fun i ↦ coordX (C i - p (t0 i))
  let dy : Fin (n + 1) → ℝ := fun i ↦ coordY (C i - p (t0 i))
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  refine ⟨(G⁻¹ *ᵥ dx, G⁻¹ *ᵥ dy), ?_, ?_⟩
  · dsimp only
    rw [perturbedPlanarCurve_eq_target_iff]
    exact ⟨by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec],
      by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]⟩
  · rintro ⟨cx, cy⟩ hc
    dsimp only at hc
    rw [perturbedPlanarCurve_eq_target_iff] at hc
    ext i
    · have h1 := congrFun (congrArg (G⁻¹ *ᵥ ·) hc.1) i
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec] at h1
    · have h1 := congrFun (congrArg (G⁻¹ *ᵥ ·) hc.2) i
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec] at h1

/-- Unique open-curve `C^∞` Gaussian perturbation interpolating `C_0, ..., C_n` at distinct
footpoints `t̃_i` (`§3.6`). -/
theorem existsUnique_openGaussian_perturbation {n : ℕ} {L σ : ℝ} (hL : L ≠ 0) (hσ : 0 < σ)
    {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ∃! c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      ∀ i : Fin (n + 1),
        perturbedPlanarCurve p (fun j ↦ openGaussianBasis L σ (t0 j)) c.1 c.2 (t0 i) = C i :=
  existsUnique_perturbationCoeffs_of_isUnit p _ t0 C (isUnit_openGaussianMatrix hL hσ ht)

/-- Unique closed-curve `C^∞` $L$-periodic Gaussian perturbation interpolating `C_0, ..., C_n` at
footpoints `t̃_i` distinct modulo `L` (`§3.6`). -/
theorem existsUnique_periodicGaussian_perturbation {n : ℕ} {L σ : ℝ} (hσ : 0 < σ)
    {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ))
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ∃! c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
      ∀ i : Fin (n + 1),
        perturbedPlanarCurve p (fun j ↦ periodicGaussianBasis L σ (t0 j)) c.1 c.2 (t0 i) = C i :=
  existsUnique_perturbationCoeffs_of_isUnit p _ t0 C (isUnit_periodicGaussianMatrix hσ ht_mod)

/-- **Remark `rem:perturb1` (§3.6, lines 1393–1405)**: if `t̃` minimizes `t ↦ ‖p t - C‖^2` on an
open neighborhood of `t̃`, then the discrepancy vector `p t̃ - C` is orthogonal to the curve
tangent `p'(t̃)`. -/
theorem tangential_orthogonality_of_closest_point {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : EuclideanSpace ℝ (Fin 2)} {t0 : ℝ} (hp : DifferentiableAt ℝ p t0)
    (hmin : IsLocalMin (fun t ↦ ‖p t - C‖ ^ 2) t0) :
    inner ℝ (tangentVec p t0) (p t0 - C) = 0 := by
  have hd : HasDerivAt (fun t ↦ ‖p t - C‖ ^ 2) (2 * inner ℝ (deriv p t0) (p t0 - C)) t0 := by
    have hp_sub : HasDerivAt (fun t ↦ p t - C) (deriv p t0) t0 := hp.hasDerivAt.sub_const C
    exact (HasDerivAt.norm_sq hp_sub).congr_deriv (by rw [real_inner_comm])
  have hzero : deriv (fun t ↦ ‖p t - C‖ ^ 2) t0 = 0 := hmin.deriv_eq_zero
  rw [hd.deriv] at hzero
  rw [tangentVec_def]
  linarith

/-! ### Part 2: Termination Criterion and Spectral Thresholds (§3.7) -/

/-- Open-curve differentiation error scale (`eq:delta0`, line 1441):
`ε N^(3/2) √(‖x‖_{L^2[0,L]}^2 + ‖y‖_{L^2[0,L]}^2)`. -/
def openDiffErr (eps : ℝ) (N : ℕ) (l2SqSum : ℝ) : ℝ :=
  eps * (N : ℝ) ^ ((3 : ℝ) / 2) * √l2SqSum

/-- Closed-curve differentiation error scale (`§3.7`, lines 1472–1477):
`ε N √(‖x‖_{L^2[0,L]}^2 + ‖y‖_{L^2[0,L]}^2)`. -/
def closedDiffErr (eps : ℝ) (N : ℕ) (l2SqSum : ℝ) : ℝ :=
  eps * (N : ℝ) * √l2SqSum

/-- Continuous $L^2[0, L]$ squared norm sum `∫ t in 0..L, ‖γ t‖^2`. -/
def curveL2SqNorm (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (0 : ℝ)..L, ‖γ t‖ ^ 2

theorem curveL2SqNorm_def (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveL2SqNorm L γ = ∫ t in (0 : ℝ)..L, ‖γ t‖ ^ 2 := by rfl

/-- Discrete quadrature approximation `∑_j w_j ‖γ(t_j)‖^2`. -/
def discreteL2SqNorm {N : ℕ} (w : Fin N → ℝ) (γNodes : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin N, w j * ‖γNodes j‖ ^ 2

/-- Open-curve continuous angle-coefficient threshold `δ_θ` (`eq:delta1`, line 1454):
`openDiffErr * invSpeedLInf`. -/
def openAngleThresh (eps : ℝ) (N : ℕ) (l2SqSum invSpeedLInf : ℝ) : ℝ :=
  openDiffErr eps N l2SqSum * invSpeedLInf

/-- Open-curve speed-coefficient threshold `δ_{s'}` (`eq:delta2`, line 1467). -/
def openSpeedThresh (eps : ℝ) (N : ℕ) (l2SqSum : ℝ) : ℝ :=
  openDiffErr eps N l2SqSum

/-- Closed-curve angle-coefficient threshold `δ_θ` (`§3.7`, lines 1472–1477). -/
def closedAngleThresh (eps : ℝ) (N : ℕ) (l2SqSum invSpeedLInf : ℝ) : ℝ :=
  closedDiffErr eps N l2SqSum * invSpeedLInf

/-- Closed-curve speed-coefficient threshold `δ_{s'}` (`§3.7`, lines 1472–1477). -/
def closedSpeedThresh (eps : ℝ) (N : ℕ) (l2SqSum : ℝ) : ℝ :=
  closedDiffErr eps N l2SqSum

/-- Exponential decay rate `C = log(1 / ε) / n_coefs` (`§3.7`, line 1492). -/
def expDecayRate (eps nCoefs : ℝ) : ℝ :=
  Real.log (1 / eps) / nCoefs

/-- Expected number of modes exceeding threshold `δ`:
`n_coefs^δ = n_coefs * (log(1 / δ) / log(1 / ε))` (`§3.7`, line 1500). -/
def modeCountThreshold (eps delta nCoefs : ℝ) : ℝ :=
  nCoefs * (Real.log (1 / delta) / Real.log (1 / eps))

theorem openDiffErr_def (eps : ℝ) (N : ℕ) (l2SqSum : ℝ) :
    openDiffErr eps N l2SqSum = eps * (N : ℝ) ^ ((3 : ℝ) / 2) * √l2SqSum := by rfl

theorem closedDiffErr_def (eps : ℝ) (N : ℕ) (l2SqSum : ℝ) :
    closedDiffErr eps N l2SqSum = eps * (N : ℝ) * √l2SqSum := by rfl

theorem openAngleThresh_def (eps : ℝ) (N : ℕ) (l2SqSum invSpeedLInf : ℝ) :
    openAngleThresh eps N l2SqSum invSpeedLInf = openDiffErr eps N l2SqSum * invSpeedLInf := by rfl

theorem modeCountThreshold_def (eps delta nCoefs : ℝ) :
    modeCountThreshold eps delta nCoefs =
      nCoefs * (Real.log (1 / delta) / Real.log (1 / eps)) := by rfl

/-- Exact exponential identity (`§3.7`, line 1495): `exp (-C * n_coefs^δ) = δ` for `0 < ε < 1`,
`0 < δ`, and `n_coefs ≠ 0`. -/
theorem exp_neg_decayRate_mul_modeCountThreshold {eps delta nCoefs : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1) (hdelta : 0 < delta) (hn : nCoefs ≠ 0) :
    Real.exp (-expDecayRate eps nCoefs * modeCountThreshold eps delta nCoefs) = delta := by
  have hlog_eps : Real.log eps ≠ 0 := (Real.log_neg heps0 heps1).ne
  have hprod : -expDecayRate eps nCoefs * modeCountThreshold eps delta nCoefs = Real.log delta := by
    rw [expDecayRate, modeCountThreshold, one_div, Real.log_inv, one_div, Real.log_inv]
    field_simp [hn, hlog_eps]
  rw [hprod, Real.exp_log hdelta]

theorem modeCountThreshold_nonneg {eps delta nCoefs : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (hn : 0 ≤ nCoefs) :
    0 ≤ modeCountThreshold eps delta nCoefs := by
  rw [modeCountThreshold_def]
  have h1 : 0 < Real.log (1 / eps) := Real.log_pos (one_lt_one_div heps0 heps1)
  have h2 : 0 ≤ Real.log (1 / delta) := Real.log_nonneg (one_le_one_div hdelta0 hdelta1)
  positivity

theorem modeCountThreshold_le_of_le {eps delta nCoefs : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1) (hle : eps ≤ delta) (hn : 0 ≤ nCoefs) :
    modeCountThreshold eps delta nCoefs ≤ nCoefs := by
  rw [modeCountThreshold_def]
  have hlog_pos : 0 < Real.log (1 / eps) := Real.log_pos (one_lt_one_div heps0 heps1)
  have hdiv : Real.log (1 / delta) / Real.log (1 / eps) ≤ 1 := by
    rw [div_le_one hlog_pos]
    exact Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le heps0 hle))
      (one_div_le_one_div_of_le heps0 hle)
  nlinarith

theorem modeCountThreshold_antitone {eps delta₁ delta₂ nCoefs : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1) (hd1 : 0 < delta₁) (hd12 : delta₁ ≤ delta₂)
    (hn : 0 ≤ nCoefs) :
    modeCountThreshold eps delta₂ nCoefs ≤ modeCountThreshold eps delta₁ nCoefs := by
  rw [modeCountThreshold_def, modeCountThreshold_def]
  have hlog_pos : 0 < Real.log (1 / eps) := Real.log_pos (one_lt_one_div heps0 heps1)
  have hlog_le : Real.log (1 / delta₂) ≤ Real.log (1 / delta₁) :=
    Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le hd1 hd12))
      (one_div_le_one_div_of_le hd1 hd12)
  gcongr

/-- Scaling invariance of `openAngleThresh`: multiplying the curve `(x, y)` by `λ ≠ 0` scales
`l2SqSum` by `λ^2` and `invSpeedLInf` by `|λ|⁻¹`, leaving `openAngleThresh` invariant. -/
theorem openAngleThresh_scale_invariant {eps lam : ℝ} (hlam : lam ≠ 0) (N : ℕ)
    {l2SqSum invSpeedLInf : ℝ} :
    openAngleThresh eps N (lam ^ 2 * l2SqSum) (|lam|⁻¹ * invSpeedLInf) =
      openAngleThresh eps N l2SqSum invSpeedLInf := by
  rw [openAngleThresh_def, openAngleThresh_def, openDiffErr_def,
    Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq_eq_abs]
  have habs : |lam| ≠ 0 := abs_ne_zero.mpr hlam
  calc eps * (N : ℝ) ^ ((3 : ℝ) / 2) * (|lam| * √l2SqSum) * (|lam|⁻¹ * invSpeedLInf)
      = openDiffErr eps N l2SqSum * invSpeedLInf * (|lam| * |lam|⁻¹) := by
        rw [openDiffErr_def]; ring
    _ = openDiffErr eps N l2SqSum * invSpeedLInf := by rw [mul_inv_cancel₀ habs, mul_one]

/-- Number of spectral coefficients in `c : Fin M → ℝ` whose magnitude strictly exceeds `δ`. -/
def countModesAbove {M : ℕ} (delta : ℝ) (c : Fin M → ℝ) : ℕ :=
  (Finset.univ.filter fun k : Fin M ↦ delta < |c k|).card

/-- Termination criterion predicate (`§3.7`, lines 1505–1512): both `θ` and `s'` have at most
`nThreshTheta` and `nThreshSpeed` coefficients exceeding `deltaTheta` and `deltaSpeed`. -/
def SatisfiesTermination {M₁ M₂ : ℕ} (deltaTheta deltaSpeed nThreshTheta nThreshSpeed : ℝ)
    (cTheta : Fin M₁ → ℝ) (cSpeed : Fin M₂ → ℝ) : Prop :=
  (countModesAbove deltaTheta cTheta : ℝ) ≤ nThreshTheta ∧
    (countModesAbove deltaSpeed cSpeed : ℝ) ≤ nThreshSpeed

private lemma countModesAbove_le_of_tail_le {M : ℕ} {delta : ℝ} {K : ℕ} (c : Fin M → ℝ)
    (h : ∀ k : Fin M, K ≤ k.val → |c k| ≤ delta) :
    (countModesAbove delta c : ℝ) ≤ K := by
  have hsub : (Finset.univ.filter fun k : Fin M ↦ delta < |c k|) ⊆
      (Finset.univ.filter fun k : Fin M ↦ k.val < K) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra hge
    exact absurd (h k (not_lt.mp hge)) (not_le.mpr hk)
  have hcard : (Finset.univ.filter fun k : Fin M ↦ k.val < K).card ≤ K := by
    have hinj : ∀ a ∈ (Finset.univ.filter fun k : Fin M ↦ k.val < K),
        ∀ b ∈ (Finset.univ.filter fun k : Fin M ↦ k.val < K), a.val = b.val → a = b :=
      fun _ _ _ _ h ↦ Fin.ext h
    calc (Finset.univ.filter fun k : Fin M ↦ k.val < K).card
        = ((Finset.univ.filter fun k : Fin M ↦ k.val < K).image Fin.val).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range K).card := Finset.card_le_card fun m hm ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      _ = K := Finset.card_range K
  exact_mod_cast (Finset.card_le_card hsub).trans hcard

theorem satisfiesTermination_of_tail_le {M₁ M₂ : ℕ}
    {deltaTheta deltaSpeed : ℝ} {K₁ K₂ : ℕ} (cTheta : Fin M₁ → ℝ) (cSpeed : Fin M₂ → ℝ)
    (h1 : ∀ k : Fin M₁, K₁ ≤ k.val → |cTheta k| ≤ deltaTheta)
    (h2 : ∀ k : Fin M₂, K₂ ≤ k.val → |cSpeed k| ≤ deltaSpeed) :
    SatisfiesTermination deltaTheta deltaSpeed (K₁ : ℝ) (K₂ : ℝ) cTheta cSpeed :=
  ⟨countModesAbove_le_of_tail_le cTheta h1, countModesAbove_le_of_tail_le cSpeed h2⟩

/-! ### Part 3: Curve State Extraction & Closed-Loop Continuation Steps (§3.2, §3.3, §3.8) -/

/-- Canonical arc-length speed extracted from a planar curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)`. -/
def curveSpeed (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ‖tangentVec γ t‖

theorem curveSpeed_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    curveSpeed γ t = ‖tangentVec γ t‖ := by rfl

theorem curveSpeed_periodic_of_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hγ : Differentiable ℝ γ) (hper : Function.Periodic γ L) :
    Function.Periodic (curveSpeed γ) L :=
  speed_periodic_of_periodic hγ hper

/-- Canonical continuous tangential-angle lift for a planar curve `γ` on `[0, L]`: selects a
continuous lift via `exists_isContinuousAngleLift` when `γ` is `C¹` and regular on `[0, L]`,
and falls back to `tangentialAngle γ` otherwise. -/
def curveOpenAngleLift (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) : ℝ → ℝ := by
  classical
  exact if h : 0 ≤ L ∧ ContinuousOn (tangentVec γ) (Set.Icc 0 L) ∧
      ∀ t ∈ Set.Icc 0 L, tangentVec γ t ≠ 0 then
    Classical.choose (exists_isContinuousAngleLift h.1 h.2.1 h.2.2)
  else
    tangentialAngle γ

theorem curveOpenAngleLift_of_regular {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hL : 0 ≤ L)
    (hcont : ContinuousOn (tangentVec γ) (Set.Icc 0 L))
    (hreg : ∀ t ∈ Set.Icc 0 L, tangentVec γ t ≠ 0) :
    IsContinuousAngleLift γ 0 L (curveOpenAngleLift γ L) ∧
      curveOpenAngleLift γ L 0 = tangentialAngle γ 0 := by
  classical
  have h : 0 ≤ L ∧ ContinuousOn (tangentVec γ) (Set.Icc 0 L) ∧
      ∀ t ∈ Set.Icc 0 L, tangentVec γ t ≠ 0 := ⟨hL, hcont, hreg⟩
  rw [curveOpenAngleLift]
  split_ifs
  exact Classical.choose_spec (exists_isContinuousAngleLift h.1 h.2.1 h.2.2)

theorem contDiffOn_curveOpenAngleLift_of_contDiff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 ≤ L) (hγ : ContDiff ℝ 2 γ) (hreg : ∀ t ∈ Set.Icc 0 L, tangentVec γ t ≠ 0) :
    ContDiffOn ℝ 1 (curveOpenAngleLift γ L) (Set.Icc 0 L) := by
  have hcont : ContinuousOn (tangentVec γ) (Set.Icc 0 L) := by
    rw [funext (tangentVec_def γ)]; exact (hγ.continuous_deriv (by norm_num)).continuousOn
  exact contDiffOn_angleLift_of_contDiff hγ hreg
    (curveOpenAngleLift_of_regular hL hcont hreg).1

/-- Extend a function `θ : [0, L] → ℝ` quasi-periodically to all of `ℝ` via
`θ(t - q L) + q (θ L - θ 0)` where `q = ⌊t / L⌋`. -/
def quasiPeriodicExtend (θ : ℝ → ℝ) (L t : ℝ) : ℝ :=
  let q : ℤ := ⌊t / L⌋
  θ (t - (q : ℝ) * L) + (q : ℝ) * (θ L - θ 0)

theorem quasiPeriodicExtend_def (θ : ℝ → ℝ) (L t : ℝ) :
    quasiPeriodicExtend θ L t =
      θ (t - (⌊t / L⌋ : ℝ) * L) + (⌊t / L⌋ : ℝ) * (θ L - θ 0) := by rfl

theorem quasiPeriodicExtend_eqOn {θ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) :
    Set.EqOn (quasiPeriodicExtend θ L) θ (Set.Icc 0 L) := by
  intro t ht
  rw [quasiPeriodicExtend_def]
  rcases lt_or_eq_of_le ht.2 with hlt | hEq
  · have hq0 : ⌊t / L⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg ht.1 hL.le, (div_lt_one hL).mpr hlt⟩
    simp [hq0]
  · rw [hEq, div_self hL.ne', Int.floor_one]; simp

theorem isQuasiPeriodic_quasiPeriodicExtend (θ : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) :
    IsQuasiPeriodic (quasiPeriodicExtend θ L) (θ L - θ 0) L := by
  rw [isQuasiPeriodic_def]
  intro t
  rw [quasiPeriodicExtend_def, quasiPeriodicExtend_def]
  have hdiv : (t + L) / L = t / L + 1 := by field_simp [hL]
  rw [hdiv, Int.floor_add_one]
  have hsub : t + L - (((⌊t / L⌋ + 1 : ℤ) : ℝ)) * L = t - (⌊t / L⌋ : ℝ) * L := by
    push_cast; ring
  rw [hsub]; push_cast; ring

theorem periodic_unitVec_quasiPeriodicExtend {θ : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0) {w : ℤ}
    (hw : θ L - θ 0 = 2 * Real.pi * (w : ℝ)) :
    Function.Periodic (fun t ↦ unitVec (quasiPeriodicExtend θ L t)) L := fun t ↦ by
  dsimp only
  rw [(isQuasiPeriodic_def _ _ _).mp (isQuasiPeriodic_quasiPeriodicExtend θ hL) t, hw,
    unitVec_add_int_mul_two_pi]

/-- Canonical quasi-periodic continuous angle lift extracted from a closed curve `γ` on `[0, L]`.
-/
def curveClosedAngleLift (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) : ℝ → ℝ :=
  quasiPeriodicExtend (curveOpenAngleLift γ L) L

theorem curveClosedAngleLift_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    curveClosedAngleLift γ L = quasiPeriodicExtend (curveOpenAngleLift γ L) L := by rfl

theorem curveClosedAngleLift_of_regular {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ} (hL : 0 < L)
    (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ L)
    (hreg : ∀ t ∈ Set.Icc 0 L, tangentVec γ t ≠ 0) :
    IsContinuousAngleLift γ 0 L (curveClosedAngleLift γ L) ∧
      (∃! w : ℤ, IsQuasiPeriodic (curveClosedAngleLift γ L) (2 * Real.pi * (w : ℝ)) L) ∧
      Function.Periodic (fun t ↦ unitVec (curveClosedAngleLift γ L t)) L := by
  have hcont : ContinuousOn (tangentVec γ) (Set.Icc 0 L) := by
    rw [funext (tangentVec_def γ)]; exact (hγ.continuous_deriv le_rfl).continuousOn
  have hlift₀ := (curveOpenAngleLift_of_regular hL.le hcont hreg).1
  have hlift₀' := (isContinuousAngleLift_def _ _ _ _).mp hlift₀
  have heqOn : Set.EqOn (curveClosedAngleLift γ L) (curveOpenAngleLift γ L) (Set.Icc 0 L) :=
    quasiPeriodicExtend_eqOn hL
  have hlift : IsContinuousAngleLift γ 0 L (curveClosedAngleLift γ L) :=
    (isContinuousAngleLift_def _ _ _ _).mpr
      ⟨hlift₀'.1.congr heqOn, fun t ht ↦ by rw [heqOn ht]; exact hlift₀'.2 t ht⟩
  have htan_eq : tangentVec γ 0 = tangentVec γ L := by
    simpa [zero_add] using
      (tangentVec_periodic_of_periodic (hγ.differentiable one_ne_zero) hper 0).symm
  obtain ⟨w, hw⟩ := exists_int_sub_eq_two_pi_mul_of_closed hL.le hlift₀ htan_eq
    (hreg 0 (left_mem_Icc.mpr hL.le))
  have hqp : IsQuasiPeriodic (curveClosedAngleLift γ L) (2 * Real.pi * (w : ℝ)) L := by
    rw [← hw]; exact isQuasiPeriodic_quasiPeriodicExtend (curveOpenAngleLift γ L) hL.ne'
  refine ⟨hlift, ⟨w, hqp, fun w' hw' ↦ ?_⟩,
    periodic_unitVec_quasiPeriodicExtend hL.ne' hw⟩
  have h0 := ((isQuasiPeriodic_def _ _ _).mp hw' 0).symm.trans
    ((isQuasiPeriodic_def _ _ _).mp hqp 0)
  have hmul : 2 * Real.pi * (w' : ℝ) = 2 * Real.pi * (w : ℝ) := by linarith
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' hmul

/-- Nearest integer winding number `round (c / (2π))` computed from an angle jump `c`. -/
def windingJump (c : ℝ) : ℤ :=
  ⌊c / (2 * Real.pi) + 1 / 2⌋

theorem windingJump_def (c : ℝ) : windingJump c = ⌊c / (2 * Real.pi) + 1 / 2⌋ := by rfl

@[simp, grind =]
theorem windingJump_two_pi_mul (w : ℤ) : windingJump (2 * Real.pi * (w : ℝ)) = w := by
  rw [windingJump_def, mul_div_cancel_left₀ _ Real.two_pi_pos.ne', Int.floor_eq_iff]
  exact ⟨by linarith, by linarith⟩

theorem two_pi_mul_windingJump_eq_of_closed {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hL : 0 < L) (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ L)
    (hreg : ∀ t ∈ Set.Icc 0 L, tangentVec γ t ≠ 0) :
    2 * Real.pi * (windingJump (curveClosedAngleLift γ L L - curveClosedAngleLift γ L 0) : ℝ) =
      curveClosedAngleLift γ L L - curveClosedAngleLift γ L 0 ∧
      IsQuasiPeriodic (curveClosedAngleLift γ L)
        (2 * Real.pi * (windingJump (curveClosedAngleLift γ L L - curveClosedAngleLift γ L 0) : ℝ))
        L := by
  obtain ⟨_, ⟨w, hqp, _⟩, _⟩ := curveClosedAngleLift_of_regular hL hγ hper hreg
  have hdiff : curveClosedAngleLift γ L L - curveClosedAngleLift γ L 0 = 2 * Real.pi * (w : ℝ) := by
    have h := (isQuasiPeriodic_def _ _ _).mp hqp 0; rw [zero_add] at h; linarith
  rw [hdiff, windingJump_two_pi_mul]
  exact ⟨rfl, hqp⟩

/-- State carried across iterations of the continuation algorithm (`§3.8`, Steps 3–9):
current tangential-angle lift `θ`, speed `sPrime`, and planar curve `γ`. -/
@[ext]
structure ContinuationState where
  /-- Current tangential angle lift `θ(t)`. -/
  theta : ℝ → ℝ
  /-- Current arc-length speed `s'(t)`. -/
  speed : ℝ → ℝ
  /-- Current reconstructed, repositioned, and perturbed planar curve `γ(t)`. -/
  curve : ℝ → EuclideanSpace ℝ (Fin 2)

/-- Coupled Step 8–9 rigid repositioning (`§3.5`) followed by Gaussian collocation perturbation
(`§3.6`) applied to reconstructed curve `γRaw`. -/
def gaussianRepositionStep {n : ℕ} (g : Fin (n + 1) → ℝ → ℝ) (t0 : Fin (n + 1) → ℝ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (γRaw : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  let pSamples : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦ γRaw (t0 i)
  let ψStar := repositionOptAngle C pSamples
  let ΔStar := repositionOptShift C pSamples
  let pBar := pointCentroid pSamples
  let γRep : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ repositionPoint pBar ΔStar ψStar (γRaw t)
  let G := gaussianCollocationMatrix g t0
  let cx := G⁻¹ *ᵥ (fun i ↦ coordX (C i - γRep (t0 i)))
  let cy := G⁻¹ *ᵥ (fun i ↦ coordY (C i - γRep (t0 i)))
  perturbedPlanarCurve γRep g cx cy

theorem gaussianRepositionStep_def {n : ℕ} (g : Fin (n + 1) → ℝ → ℝ) (t0 : Fin (n + 1) → ℝ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (γRaw : ℝ → EuclideanSpace ℝ (Fin 2)) :
    gaussianRepositionStep g t0 C γRaw =
      let pSamples : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦ γRaw (t0 i)
      let γRep : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ repositionPoint (pointCentroid pSamples)
        (repositionOptShift C pSamples) (repositionOptAngle C pSamples) (γRaw t)
      let G := gaussianCollocationMatrix g t0
      perturbedPlanarCurve γRep g (G⁻¹ *ᵥ fun i ↦ coordX (C i - γRep (t0 i)))
        (G⁻¹ *ᵥ fun i ↦ coordY (C i - γRep (t0 i))) := by rfl

theorem contDiff_gaussianRepositionStep {n : ℕ} {g : Fin (n + 1) → ℝ → ℝ}
    {t0 : Fin (n + 1) → ℝ} {C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {γRaw : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γRaw) (hg : ∀ j, ContDiff ℝ ∞ (g j)) :
    ContDiff ℝ ∞ (gaussianRepositionStep g t0 C γRaw) := by
  dsimp only [gaussianRepositionStep]
  refine contDiff_perturbedPlanarCurve ?_ hg _ _
  simp_rw [repositionPoint_def]
  exact contDiff_const.add ((contDiff_rotateVec _).comp (hγ.sub contDiff_const))

theorem periodic_gaussianRepositionStep {n : ℕ} {L : ℝ} {g : Fin (n + 1) → ℝ → ℝ}
    {t0 : Fin (n + 1) → ℝ} {C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {γRaw : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : Function.Periodic γRaw L) (hg : ∀ j, Function.Periodic (g j) L) :
    Function.Periodic (gaussianRepositionStep g t0 C γRaw) L := by
  dsimp only [gaussianRepositionStep]
  exact periodic_perturbedPlanarCurve (fun t ↦ by rw [hγ t]) hg _ _

theorem gaussianRepositionStep_interpolates {n : ℕ} {g : Fin (n + 1) → ℝ → ℝ}
    {t0 : Fin (n + 1) → ℝ} (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (γRaw : ℝ → EuclideanSpace ℝ (Fin 2)) (hG : IsUnit (gaussianCollocationMatrix g t0))
    (i : Fin (n + 1)) :
    gaussianRepositionStep g t0 C γRaw (t0 i) = C i := by
  dsimp only [gaussianRepositionStep]
  have hdet : IsUnit (gaussianCollocationMatrix g t0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hG
  refine (perturbedPlanarCurve_eq_target_iff _ g t0 C _ _).mpr ⟨?_, ?_⟩ i <;>
    exact by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- One closed-loop closed-curve continuation step (`§3.2.2`, `§3.3.2`, `§3.4`–`§3.6`, `§3.8`):
extracts `(θ_in, s_in)` and integer winding shift `c = 2π * windingJump(θ_in L - θ_in 0)` from
`st.curve`, applies centered Fourier Gaussian filtering at bandwidth `a`, projects speed via
`closeContinuousSpeed`, reconstructs, repositions, adds periodic Gaussian perturbations, and
re-extracts updated `(theta, speed)` from `γNext`. -/
def closedContinuationStep {n : ℕ} (L σ a : ℝ) (N : ℕ) (t0 : Fin (n + 1) → ℝ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) : ContinuationState :=
  let θIn := curveClosedAngleLift st.curve L
  let c : ℝ := 2 * Real.pi * (windingJump (θIn L - θIn 0) : ℝ)
  let θ₁ := filteredClosedAngle L c a (fun j : Fin N ↦ θIn (fourierNode L N j))
  let s₁ := filteredClosedSpeed L a (fun j : Fin N ↦ curveSpeed st.curve (fourierNode L N j))
  let γNext := gaussianRepositionStep (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0 C
    (reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁)
  { theta := curveClosedAngleLift γNext L, speed := curveSpeed γNext, curve := γNext }

theorem closedContinuationStep_def {n : ℕ} (L σ a : ℝ) (N : ℕ) (t0 : Fin (n + 1) → ℝ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    closedContinuationStep L σ a N t0 C st =
      let θIn := curveClosedAngleLift st.curve L
      let c : ℝ := 2 * Real.pi * (windingJump (θIn L - θIn 0) : ℝ)
      let θ₁ := filteredClosedAngle L c a (fun j : Fin N ↦ θIn (fourierNode L N j))
      let s₁ := filteredClosedSpeed L a (fun j : Fin N ↦ curveSpeed st.curve (fourierNode L N j))
      let γNext := gaussianRepositionStep (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0 C
        (reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁)
      { theta := curveClosedAngleLift γNext L, speed := curveSpeed γNext, curve := γNext } := by
  rfl

/-- `k`-fold iteration of `closedContinuationStep` along bandwidth schedule `aSched : ℕ → ℝ`. -/
def closedContinuationIterate {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ℕ → ContinuationState → ContinuationState
  | 0, st => st
  | k + 1, st =>
      closedContinuationStep L σ (aSched k) N t0 C
        (closedContinuationIterate L σ aSched N t0 C k st)

@[simp] theorem closedContinuationIterate_zero {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    closedContinuationIterate L σ aSched N t0 C 0 st = st := by rfl

theorem closedContinuationIterate_succ {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (st : ContinuationState) :
    closedContinuationIterate L σ aSched N t0 C (k + 1) st =
      closedContinuationStep L σ (aSched k) N t0 C
        (closedContinuationIterate L σ aSched N t0 C k st) := by rfl

/-- One closed-loop open-curve continuation step (`§3.2.1`, `§3.3.1`, `§3.5`–`§3.6`, `§3.8`). -/
def openContinuationStep {n : ℕ} (L σ a : ℝ) (N : ℕ) (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) : ContinuationState :=
  let θIn := curveOpenAngleLift st.curve L
  let θ₁ := filteredOpenFunction L a
    (discreteChebyshevCoeff hN (fun j : Fin N ↦ θIn (cglNodeInterval L N j)))
  let s₁ := filteredOpenFunction L a
    (discreteChebyshevCoeff hN (fun j : Fin N ↦ curveSpeed st.curve (cglNodeInterval L N j)))
  let γNext := gaussianRepositionStep (fun j ↦ openGaussianBasis L σ (t0 j)) t0 C
    (reconstructCurve (C 0) 0 s₁ θ₁)
  { theta := curveOpenAngleLift γNext L, speed := curveSpeed γNext, curve := γNext }

theorem openContinuationStep_def {n : ℕ} (L σ a : ℝ) (N : ℕ) (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    openContinuationStep L σ a N hN t0 C st =
      let θIn := curveOpenAngleLift st.curve L
      let θ₁ := filteredOpenFunction L a
        (discreteChebyshevCoeff hN (fun j : Fin N ↦ θIn (cglNodeInterval L N j)))
      let s₁ := filteredOpenFunction L a
        (discreteChebyshevCoeff hN (fun j : Fin N ↦ curveSpeed st.curve (cglNodeInterval L N j)))
      let γNext := gaussianRepositionStep (fun j ↦ openGaussianBasis L σ (t0 j)) t0 C
        (reconstructCurve (C 0) 0 s₁ θ₁)
      { theta := curveOpenAngleLift γNext L, speed := curveSpeed γNext, curve := γNext } := by
  rfl

/-- `k`-fold iteration of `openContinuationStep` along bandwidth schedule `aSched : ℕ → ℝ`. -/
def openContinuationIterate {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ℕ → ContinuationState → ContinuationState
  | 0, st => st
  | k + 1, st =>
      openContinuationStep L σ (aSched k) N hN t0 C
        (openContinuationIterate L σ aSched N hN t0 C k st)

@[simp] theorem openContinuationIterate_zero {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ)
    (hN : 2 ≤ N) (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (st : ContinuationState) : openContinuationIterate L σ aSched N hN t0 C 0 st = st := by rfl

theorem openContinuationIterate_succ {n : ℕ} (L σ : ℝ) (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
    (t0 : Fin (n + 1) → ℝ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (st : ContinuationState) :
    openContinuationIterate L σ aSched N hN t0 C (k + 1) st =
      openContinuationStep L σ (aSched k) N hN t0 C
        (openContinuationIterate L σ aSched N hN t0 C k st) := by rfl

/-- Single-step invariants for `closedContinuationStep`: unconditionally for any input state `st`,
the output curve is `C^∞`, `L`-periodic, closed, interpolates `C i` at `t0 i`, updates `(theta,
speed)` directly from `st'.curve`, and under regularity gives a `C¹` quasi-periodic lift with
unique integer winding number. -/
theorem closedContinuationStep_spec {n : ℕ} {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) (a : ℝ)
    (N : ℕ) {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    let st' := closedContinuationStep L σ a N t0 C st
    ContDiff ℝ ∞ st'.curve ∧
      Function.Periodic st'.curve L ∧
      st'.curve 0 = st'.curve L ∧
      st'.speed = curveSpeed st'.curve ∧
      Function.Periodic st'.speed L ∧
      st'.theta = curveClosedAngleLift st'.curve L ∧
      (∀ i : Fin (n + 1), st'.curve (t0 i) = C i) ∧
      ((∀ t ∈ Set.Icc 0 L, tangentVec st'.curve t ≠ 0) →
        IsContinuousAngleLift st'.curve 0 L st'.theta ∧
          ContDiffOn ℝ 1 st'.theta (Set.Icc 0 L) ∧
          ∃! w : ℤ, IsQuasiPeriodic st'.theta (2 * Real.pi * (w : ℝ)) L) := by
  dsimp only [closedContinuationStep]
  set θIn := curveClosedAngleLift st.curve L
  set sIn := curveSpeed st.curve
  set w₀ : ℤ := windingJump (θIn L - θIn 0)
  set c : ℝ := 2 * Real.pi * (w₀ : ℝ)
  set θ₁ := filteredClosedAngle L c a (fun j : Fin N ↦ θIn (fourierNode L N j))
  set s₁ := filteredClosedSpeed L a (fun j : Fin N ↦ sIn (fourierNode L N j))
  set γRaw := reconstructCurve (C 0) 0 (closeContinuousSpeed L θ₁ s₁) θ₁
  set γNext := gaussianRepositionStep (fun j ↦ periodicGaussianBasis L σ (t0 j)) t0 C γRaw
  have hθ₁_cd : ContDiff ℝ ∞ θ₁ := contDiff_filteredClosedAngle L c a _ ∞
  have hs₁_cd : ContDiff ℝ ∞ s₁ := contDiff_filteredClosedSpeed L a _ ∞
  have hθ₁_per : Function.Periodic (fun t ↦ unitVec (θ₁ t)) L := fun t ↦ by
    dsimp only [θ₁]
    rw [(isQuasiPeriodic_def _ _ _).mp (quasiPeriodic_filteredClosedAngle hL.ne' c a _) t]
    exact unitVec_add_int_mul_two_pi (θ₁ t) w₀
  have hγRaw_cd : ContDiff ℝ ∞ γRaw :=
    contDiff_reconstructCurve_closeContinuousSpeed_infty (C 0) L hθ₁_cd hs₁_cd
  have hγRaw_per : Function.Periodic γRaw L :=
    periodic_reconstructCurve_closeContinuousSpeed hL hθ₁_cd.continuous hs₁_cd.continuous
      (periodic_filteredClosedSpeed hL.ne' a _) hθ₁_per
  have hγNext_cd : ContDiff ℝ ∞ γNext :=
    contDiff_gaussianRepositionStep hγRaw_cd fun j ↦ contDiff_periodicGaussianBasis hσ (t0 j)
  have hγNext_per : Function.Periodic γNext L :=
    periodic_gaussianRepositionStep hγRaw_per fun j ↦ periodicGaussianBasis_periodic hL.ne'
  refine ⟨hγNext_cd, hγNext_per, by simpa [zero_add] using (hγNext_per 0).symm, rfl,
    curveSpeed_periodic_of_periodic (hγNext_cd.differentiable (by simp)) hγNext_per, rfl,
    fun i ↦ gaussianRepositionStep_interpolates C γRaw
      (isUnit_periodicGaussianMatrix hσ ht_mod) i,
    fun hreg ↦ ?_⟩
  obtain ⟨hlift, huniq, _⟩ :=
    curveClosedAngleLift_of_regular hL (hγNext_cd.of_le (by simp)) hγNext_per hreg
  have hcd1 : ContDiffOn ℝ 1 (curveClosedAngleLift γNext L) (Set.Icc 0 L) :=
    (contDiffOn_curveOpenAngleLift_of_contDiff hL.le (hγNext_cd.of_le (by simp)) hreg).congr
      (quasiPeriodicExtend_eqOn hL)
  exact ⟨hlift, hcd1, huniq⟩

/-- Multi-step loop invariant for `closedContinuationIterate`: for every `k ≥ 1`, smoothness,
`L`-periodicity, closure, curve-feedback state coherence, and exact interpolation hold. -/
theorem closedContinuationIterate_spec {n : ℕ} {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (N : ℕ) {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / L ≠ (k : ℝ))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st₀ : ContinuationState) :
    ∀ {k : ℕ}, 1 ≤ k →
      let stk := closedContinuationIterate L σ aSched N t0 C k st₀
      ContDiff ℝ ∞ stk.curve ∧
        Function.Periodic stk.curve L ∧
        stk.curve 0 = stk.curve L ∧
        stk.speed = curveSpeed stk.curve ∧
        Function.Periodic stk.speed L ∧
        stk.theta = curveClosedAngleLift stk.curve L ∧
        (∀ i : Fin (n + 1), stk.curve (t0 i) = C i) := by
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have h := closedContinuationStep_spec hL hσ (aSched m) N ht_mod C
    (closedContinuationIterate L σ aSched N t0 C m st₀)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Single-step invariants for `openContinuationStep`: unconditionally for any input state `st`,
the output curve is `C^∞`, interpolates `C i` at `t0 i`, updates `(theta, speed)` directly from
`st'.curve`, and under regularity gives a `C¹` continuous angle lift on `[0, L]`. -/
theorem openContinuationStep_spec {n : ℕ} {L σ : ℝ} (hL : 0 ≤ L) (hL_ne : L ≠ 0) (hσ : 0 < σ)
    (a : ℝ) (N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st : ContinuationState) :
    let st' := openContinuationStep L σ a N hN t0 C st
    ContDiff ℝ ∞ st'.curve ∧
      st'.speed = curveSpeed st'.curve ∧
      st'.theta = curveOpenAngleLift st'.curve L ∧
      (∀ i : Fin (n + 1), st'.curve (t0 i) = C i) ∧
      ((∀ t ∈ Set.Icc 0 L, tangentVec st'.curve t ≠ 0) →
        IsContinuousAngleLift st'.curve 0 L st'.theta ∧
          ContDiffOn ℝ 1 st'.theta (Set.Icc 0 L)) := by
  dsimp only [openContinuationStep]
  set θIn := curveOpenAngleLift st.curve L
  set sIn := curveSpeed st.curve
  set θ₁ := filteredOpenFunction L a
    (discreteChebyshevCoeff hN (fun j : Fin N ↦ θIn (cglNodeInterval L N j)))
  set s₁ := filteredOpenFunction L a
    (discreteChebyshevCoeff hN (fun j : Fin N ↦ sIn (cglNodeInterval L N j)))
  set γRaw := reconstructCurve (C 0) 0 s₁ θ₁
  set γNext := gaussianRepositionStep (fun j ↦ openGaussianBasis L σ (t0 j)) t0 C γRaw
  have hγRaw_cd : ContDiff ℝ ∞ γRaw :=
    contDiff_reconstructCurve_infty (contDiff_filteredOpenFunction L a _ ∞)
      (contDiff_filteredOpenFunction L a _ ∞)
  have hγNext_cd : ContDiff ℝ ∞ γNext :=
    contDiff_gaussianRepositionStep hγRaw_cd fun j ↦ contDiff_openGaussianBasis L σ (t0 j)
  refine ⟨hγNext_cd, rfl, rfl,
    fun i ↦ gaussianRepositionStep_interpolates C γRaw (isUnit_openGaussianMatrix hL_ne hσ ht) i,
    fun hreg ↦ ?_⟩
  have hcont : ContinuousOn (tangentVec γNext) (Set.Icc 0 L) := by
    rw [funext (tangentVec_def γNext)]; exact (hγNext_cd.continuous_deriv (by simp)).continuousOn
  exact ⟨(curveOpenAngleLift_of_regular hL hcont hreg).1,
    contDiffOn_curveOpenAngleLift_of_contDiff hL (hγNext_cd.of_le (by simp)) hreg⟩

/-- Multi-step loop invariant for `openContinuationIterate`: for every `k ≥ 1`, smoothness,
curve-feedback state coherence, and exact interpolation hold. -/
theorem openContinuationIterate_spec {n : ℕ} {L σ : ℝ} (hL : 0 ≤ L) (hL_ne : L ≠ 0) (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (st₀ : ContinuationState) :
    ∀ {k : ℕ}, 1 ≤ k →
      let stk := openContinuationIterate L σ aSched N hN t0 C k st₀
      ContDiff ℝ ∞ stk.curve ∧
        stk.speed = curveSpeed stk.curve ∧
        stk.theta = curveOpenAngleLift stk.curve L ∧
        (∀ i : Fin (n + 1), stk.curve (t0 i) = C i) := by
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have h := openContinuationStep_spec hL hL_ne hσ (aSched m) N hN ht C
    (openContinuationIterate L σ aSched N hN t0 C m st₀)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### Part 4: Non-Degenerate Intended-Domain Planar Curve Witness -/

/-- Non-circular `C^∞` `1`-periodic ellipse `E(t) = (2 cos(2π t), sin(2π t))` in `ℝ²` used to
verify joint hypothesis satisfiability across `ClosureReposition` and `ContinuationLoop`. -/
def ellipseCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (2 * Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))

theorem ellipseCurve_def (t : ℝ) :
    ellipseCurve t = planarPoint (2 * Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) := by
  rfl

@[fun_prop] theorem contDiff_ellipseCurve {m : ℕ∞ω} : ContDiff ℝ m ellipseCurve := by
  change ContDiff ℝ m (fun t ↦ planarPoint (2 * Real.cos (2 * Real.pi * t))
    (Real.sin (2 * Real.pi * t)))
  rw [contDiff_planarPoint_iff]
  exact ⟨(contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))),
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)⟩

theorem periodic_ellipseCurve : Function.Periodic ellipseCurve 1 := fun t ↦ by
  rw [ellipseCurve_def, ellipseCurve_def, planarPoint_ext_iff, coordX_planarPoint,
    coordY_planarPoint, coordX_planarPoint, coordY_planarPoint,
    show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact ⟨rfl, rfl⟩

theorem tangentVec_ellipseCurve (t : ℝ) :
    tangentVec ellipseCurve t =
      planarPoint (-4 * Real.pi * Real.sin (2 * Real.pi * t))
        (2 * Real.pi * Real.cos (2 * Real.pi * t)) := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * Real.pi * τ) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have hd_x : HasDerivAt (fun τ : ℝ ↦ 2 * Real.cos (2 * Real.pi * τ))
      (-4 * Real.pi * Real.sin (2 * Real.pi * t)) t :=
    (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin).const_mul 2).congr_deriv (by ring)
  have hd_y : HasDerivAt (fun τ : ℝ ↦ Real.sin (2 * Real.pi * τ))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t :=
    ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin).congr_deriv (by ring)
  rw [tangentVec_def]
  exact (hasDerivAt_planarPoint hd_x hd_y).deriv

theorem tangentVec_ellipseCurve_ne_zero (t : ℝ) : tangentVec ellipseCurve t ≠ 0 := by
  intro h0
  rw [tangentVec_ellipseCurve, planarPoint_ext_iff, coordX_planarPoint, coordY_planarPoint,
    coordX_zero, coordY_zero] at h0
  have hsin : Real.sin (2 * Real.pi * t) = 0 := by nlinarith [h0.1, Real.pi_pos]
  have hcos : Real.cos (2 * Real.pi * t) = 0 := by nlinarith [h0.2, Real.pi_pos]
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hsin, hcos] at h1; norm_num at h1

theorem norm_tangentVec_ellipseCurve_0 : ‖tangentVec ellipseCurve 0‖ = 2 * Real.pi := by
  rw [tangentVec_ellipseCurve 0, mul_zero, Real.sin_zero, Real.cos_zero, mul_zero, mul_one,
    norm_planarPoint]
  simp [Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi)]

theorem norm_tangentVec_ellipseCurve_quarter :
    ‖tangentVec ellipseCurve (1 / 4)‖ = 4 * Real.pi := by
  rw [tangentVec_ellipseCurve (1 / 4),
    show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    Real.cos_pi_div_two, mul_one, mul_zero, norm_planarPoint,
    show (-4 * Real.pi) ^ 2 + 0 ^ 2 = (4 * Real.pi) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Explicit globally $C^\infty$ tangential angle lift of `ellipseCurve`:
`θ(t) = 2π t + π/2 + atan2(sin(2π t) cos(2π t), 1 + sin^2(2π t))`. -/
def ellipseAngle (t : ℝ) : ℝ :=
  2 * Real.pi * t + Real.pi / 2 +
    atan2Real (Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t))
      (1 + Real.sin (2 * Real.pi * t) ^ 2)

theorem ellipseAngle_def (t : ℝ) :
    ellipseAngle t = 2 * Real.pi * t + Real.pi / 2 +
      atan2Real (Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t))
        (1 + Real.sin (2 * Real.pi * t) ^ 2) := by rfl

@[fun_prop]
theorem contDiff_ellipseAngle {m : ℕ∞ω} : ContDiff ℝ m ellipseAngle := by
  rw [contDiff_iff_contDiffAt]; intro t
  have hx_pos : 0 < 1 + Real.sin (2 * Real.pi * t) ^ 2 := by positivity
  have h_unc : ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ atan2Real p.1 p.2)
      (Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t),
        1 + Real.sin (2 * Real.pi * t) ^ 2) := contDiffAt_atan2Real (Or.inl hx_pos)
  have hy_cd : ContDiffAt ℝ m (fun τ ↦ Real.sin (2 * Real.pi * τ) * Real.cos (2 * Real.pi * τ))
      t := by fun_prop
  have hx_cd : ContDiffAt ℝ m (fun τ ↦ 1 + Real.sin (2 * Real.pi * τ) ^ 2) t := by fun_prop
  have hlin : ContDiffAt ℝ m (fun τ ↦ 2 * Real.pi * τ + Real.pi / 2) t := by fun_prop
  exact hlin.add (ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ atan2Real p.1 p.2) t h_unc
    (hy_cd.prodMk hx_cd))

theorem periodic_unitVec_ellipseAngle :
    Function.Periodic (fun t ↦ unitVec (ellipseAngle t)) 1 := fun t ↦ by
  have hper : ellipseAngle (t + 1) = ellipseAngle t + 2 * Real.pi := by
    simp only [ellipseAngle,
      show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi]; ring
  dsimp only; rw [hper, unitVec_add_two_pi]

theorem isContinuousAngleLift_ellipseCurve :
    IsContinuousAngleLift ellipseCurve 0 1 ellipseAngle := by
  rw [isContinuousAngleLift_def]
  refine ⟨(contDiff_ellipseAngle (m := 0)).continuous.continuousOn, fun t _ ↦ ?_⟩
  set φ := 2 * Real.pi * t
  set X := 1 + Real.sin φ ^ 2
  set Y := Real.sin φ * Real.cos φ
  have hR_eq : X ^ 2 + Y ^ 2 = 4 * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by
    dsimp [X, Y]; linear_combination -(Real.sin_sq_add_cos_sq φ) +
      Real.sin φ ^ 2 * Real.sin_sq_add_cos_sq φ
  have hnorm_tan : ‖tangentVec ellipseCurve t‖ = 2 * Real.pi * √(X ^ 2 + Y ^ 2) := by
    rw [tangentVec_ellipseCurve, norm_planarPoint, hR_eq,
      show (-4 * Real.pi * Real.sin φ) ^ 2 + (2 * Real.pi * Real.cos φ) ^ 2 =
        (2 * Real.pi) ^ 2 * (4 * Real.sin φ ^ 2 + Real.cos φ ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hvec := norm_smul_unitVec_atan2Real Y X
  have hδc : √(X ^ 2 + Y ^ 2) * Real.cos (atan2Real Y X) = X := by
    simpa using congrArg coordX hvec
  have hδs : √(X ^ 2 + Y ^ 2) * Real.sin (atan2Real Y X) = Y := by
    simpa using congrArg coordY hvec
  rw [hnorm_tan, tangentVec_ellipseCurve, planarPoint_ext_iff, coordX_smul, coordY_smul,
    coordX_unitVec, coordY_unitVec, coordX_planarPoint, coordY_planarPoint]
  have hα : ellipseAngle t = (φ + Real.pi / 2) + atan2Real Y X := by rfl
  rw [hα, Real.cos_add (φ + Real.pi / 2), Real.sin_add (φ + Real.pi / 2),
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  constructor
  · calc (2 * Real.pi * √(X ^ 2 + Y ^ 2)) *
          (-Real.sin φ * Real.cos (atan2Real Y X) - Real.cos φ * Real.sin (atan2Real Y X))
        = -2 * Real.pi * (Real.sin φ * (√(X ^ 2 + Y ^ 2) * Real.cos (atan2Real Y X)) +
            Real.cos φ * (√(X ^ 2 + Y ^ 2) * Real.sin (atan2Real Y X))) := by ring
      _ = -2 * Real.pi * (Real.sin φ * X + Real.cos φ * Y) := by rw [hδc, hδs]
      _ = -4 * Real.pi * Real.sin φ := by
          dsimp [X, Y]; linear_combination -2 * Real.pi * Real.sin φ * Real.sin_sq_add_cos_sq φ
  · calc (2 * Real.pi * √(X ^ 2 + Y ^ 2)) *
          (Real.cos φ * Real.cos (atan2Real Y X) + -Real.sin φ * Real.sin (atan2Real Y X))
        = 2 * Real.pi * (Real.cos φ * (√(X ^ 2 + Y ^ 2) * Real.cos (atan2Real Y X)) -
            Real.sin φ * (√(X ^ 2 + Y ^ 2) * Real.sin (atan2Real Y X))) := by ring
      _ = 2 * Real.pi * (Real.cos φ * X - Real.sin φ * Y) := by rw [hδc, hδs]
      _ = 2 * Real.pi * Real.cos φ := by dsimp [X, Y]; ring

/-- **Joint intended-domain non-vacuity witness**: on the non-circular `C^∞` `1`-periodic ellipse
`ellipseCurve` (`‖E'(0)‖ = 2π ≠ 4π = ‖E'(1/4)‖`) sampled at `t̃ = ![0, 1/4, 1/2, 3/4]`, every
standing assumption of `ClosureReposition` and `ContinuationLoop` holds simultaneously, and
`closedContinuationStep` produces a `C^∞`, `1`-periodic curve interpolating all 4 points with
updated state fields extracted from `st₁.curve`. -/
theorem ellipse_intended_domain_witness :
    let t0 : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]
    let C : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ellipseCurve (t0 i)
    ContDiff ℝ ∞ ellipseAngle ∧
      IsContinuousAngleLift ellipseCurve 0 1 ellipseAngle ∧
      Function.Periodic (fun t ↦ unitVec (ellipseAngle t)) 1 ∧
      ‖tangentVec ellipseCurve 0‖ ≠ ‖tangentVec ellipseCurve (1 / 4)‖ ∧
      (0 < contL2Inner 1 (fun t ↦ Real.cos (ellipseAngle t))
          (fun t ↦ Real.cos (ellipseAngle t)) ∧
        0 < contL2Inner 1 (closeContLambda 1 ellipseAngle) (closeContLambda 1 ellipseAngle)) ∧
      repositionCrossCos C C ≠ 0 ∧
      (openGaussianMatrix 1 4 t0).PosDef ∧
      (periodicGaussianMatrix 1 4 t0).PosDef ∧
      let st₀ : ContinuationState :=
        { theta := ellipseAngle, speed := curveSpeed ellipseCurve, curve := ellipseCurve }
      let st₁ := closedContinuationStep 1 4 4 8 t0 C st₀
      ContDiff ℝ ∞ st₁.curve ∧
        Function.Periodic st₁.curve 1 ∧
        st₁.curve 0 = st₁.curve 1 ∧
        st₁.speed = curveSpeed st₁.curve ∧
        st₁.theta = curveClosedAngleLift st₁.curve 1 ∧
        (∀ i : Fin 4, st₁.curve (t0 i) = C i) := by
  intro t0 C
  have hspeed_ne : ‖tangentVec ellipseCurve 0‖ ≠ ‖tangentVec ellipseCurve (1 / 4)‖ := by
    rw [norm_tangentVec_ellipseCurve_0, norm_tangentVec_ellipseCurve_quarter]
    intro heq; linarith [Real.pi_pos]
  have hangle_0 : ellipseAngle 0 = Real.pi / 2 := by
    have hat0 : atan2Real 0 1 = 0 := by
      simpa using atan2Real_sin_cos ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    simp [ellipseAngle, hat0]
  have hangle_q : ellipseAngle (1 / 4) = Real.pi := by
    have hat0 : atan2Real 0 2 = 0 := by
      simpa using atan2Real_smul_sin_cos (by norm_num) ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [ellipseAngle, harg, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, one_pow,
      show (1 : ℝ) + 1 = 2 by norm_num, hat0]; ring
  have hdet_pos : 0 < contL2Inner 1 (fun t ↦ Real.cos (ellipseAngle t))
        (fun t ↦ Real.cos (ellipseAngle t)) ∧
      0 < contL2Inner 1 (closeContLambda 1 ellipseAngle) (closeContLambda 1 ellipseAngle) := by
    refine contL2Inner_pos_of_exists_det_ne_zero zero_lt_one
      (contDiff_ellipseAngle (m := 0)).continuous.continuousOn
      ⟨0, ⟨le_rfl, zero_le_one⟩, 1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hangle_0, hangle_q]; simp
  have hcross_ne : repositionCrossCos C C ≠ 0 := by
    have hC0 : C 0 = planarPoint 2 0 := by simp [C, t0, ellipseCurve]
    have hC1 : C 1 = planarPoint 0 1 := by
      rw [show C 1 = ellipseCurve (1 / 4) from rfl, ellipseCurve_def,
        show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]; simp
    have hC2 : C 2 = planarPoint (-2) 0 := by
      rw [show C 2 = ellipseCurve (1 / 2) from rfl, ellipseCurve_def,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]; simp
    have hC3 : C 3 = planarPoint 0 (-1) := by
      rw [show C 3 = ellipseCurve (3 / 4) from rfl, ellipseCurve_def,
        show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
    have hcent : pointCentroid C = 0 := by
      rw [planarPoint_ext_iff, coordX_pointCentroid, coordY_pointCentroid]
      simp [Fin.sum_univ_four, hC0, hC1, hC2, hC3]
    rw [repositionCrossCos_def]; simp_rw [hcent, sub_zero]
    rw [Fin.sum_univ_four, hC0, hC1, hC2, hC3]; simp only [inner_planarPoint]; norm_num
  have ht_inj : Function.Injective t0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [t0] at hij ⊢ <;> norm_num at hij
  have ht_mod : ∀ i j : Fin 4, i ≠ j → ∀ k : ℤ, (t0 i - t0 j) / 1 ≠ (k : ℝ) := by
    intro i j hij k hk; rw [div_one] at hk
    fin_cases i <;> fin_cases j <;> simp [t0] at hij hk
    all_goals
      have hk0 : k = 0 := by
        have : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
        have : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
        omega
      subst hk0; norm_num at hk
  have hstep := closedContinuationStep_spec zero_lt_one (by norm_num : (0 : ℝ) < 4) 4 8 ht_mod C
    { theta := ellipseAngle, speed := curveSpeed ellipseCurve, curve := ellipseCurve }
  exact ⟨contDiff_ellipseAngle, isContinuousAngleLift_ellipseCurve, periodic_unitVec_ellipseAngle,
    hspeed_ne, hdet_pos, hcross_ne, posDef_openGaussianMatrix one_ne_zero (by norm_num) ht_inj,
    posDef_periodicGaussianMatrix (by norm_num) ht_mod,
    hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1⟩
end Papers.arxiv_2301_04241
