module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roshan Maharana, Kabir Ramola, "Stress
   correlations in near-crystalline packings", arXiv:2312.09555 (v1),
   https://arxiv.org/abs/2312.09555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2312_09555.Defs
public import Papers.arxiv_2312_09555.TwoDimAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuum Limit and Real-Space Green's Functions (`arXiv:2312.09555v1`)

Gaussian-regularized inverse Fourier transforms, homogeneous radial decay, exact 2D real-space
Green's functions for particle-size disorder and point forces, and the continuum Voigt PDE
identity for Maharana and Ramola, *"Stress correlations in near-crystalline packings"*
(`arXiv:2312.09555v1`).

## Main declarations

- `gaussianFourierMoment`, `hasDerivAt_gaussianFourierMoment`, `gaussianFourierMoment_zero`,
  `gaussianFourierMoment_one`, `gaussianFourierMoment_two`, `gaussianFourierMoment_three`,
  `integral_pow_cexp_zero`: 1D Gaussian Fourier moments via `fourierIntegral_gaussian` and
  differentiation under the integral sign.
- `regInvFourier`, `regInvFourier_homogeneous_scaling`,
  `regInvFourier_tendsto_sizeDisorder_decay`, `regInvFourier_tendsto_pointForce_decay`:
  `d`-dimensional Gaussian-regularized inverse Fourier transform and radial `1/r^d` (`m = 0`)
  and `1/r^{d-1}` (`m = -1`) decay laws (Abstract, Eqs. 601–602, Eq. 789, line 863).
- `regInvFourier_2d_Sxx_asympt`, `regInvFourier_2d_Syy_asympt`,
  `regInvFourier_2d_Sxy_asympt`, `errata_2d_realspace_size_eq601_602`: Exact 2D real-space
  size-disorder Green's functions via Schwinger parameterization and Fubini (Eqs. 601–604).
- See `ContinuumPointForce.lean` for 2D real-space point-force stress Green's functions
  (Eqs. 867–872, 880–881), Eq. (869) force-balance errata, and the continuum Voigt PDE /
  amorphous Airy stress force balance (Eqs. 742–766).

## Source correspondence

Corresponds to the Abstract, Sections 6.3–6.5, Section 7 (Eqs. 601–604, 742–766, 789, 863,
867–872, 880–881), and Appendix A.2 (`stress_correlation.tex`, lines 1071–1117) of
`stress_correlation.tex` (`arXiv:2312.09555v1`).

## Formalization Notes

1. Eqs. (601)–(602) and (742) carry an opposite overall sign relative to Eqs. (566)–(568) and
   (714)–(725) (`∂_x^2 e^{i k · r} = -k_x^2 e^{i k · r}` rather than `+k_x^2`), and Eqs.
   (601)–(602) and (867)–(872) omit the `(1/π)` Fourier normalization factor.
2. Eq. (869) omits the leading minus sign on `𝒮^x_{yy}(r) = -a₀ cos(3θ) / (π (2 R₀ - a₀) r)`
   required by both the inverse Fourier transform of line 1072 and force balance.
-/

public section

namespace Papers.arxiv_2312_09555

open Complex Filter MeasureTheory Real Topology
open scoped Topology

/-! ### 1. 1D Gaussian Fourier Moments -/

/-- One-dimensional Gaussian Fourier moment
`I_n(t, a) = ∫ k : ℝ, (I * k) ^ n * exp (I * k * a - t * k ^ 2)`. -/
noncomputable def gaussianFourierMoment (n : ℕ) (t a : ℝ) : ℂ :=
  ∫ k : ℝ,
    (Complex.I * (k : ℂ)) ^ n *
      Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)

/-- Definitional expansion of `gaussianFourierMoment`. -/
theorem gaussianFourierMoment_def (n : ℕ) (t a : ℝ) :
    gaussianFourierMoment n t a =
      ∫ k : ℝ,
        (Complex.I * (k : ℂ)) ^ n *
          Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2) := by
  rfl

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun k : ℝ ↦ |k| ^ n * Real.exp (-t * k ^ 2)) := by
  have hIoi : IntegrableOn (fun k : ℝ ↦ |k| ^ n * Real.exp (-t * k ^ 2)) (Set.Ioi 0) := by
    have hs : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (integrableOn_rpow_mul_exp_neg_mul_sq ht hs).congr_fun (fun k hk ↦ ?_)
      measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hk, Real.rpow_natCast]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by ext x; simp
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding, hpre]
  refine hIoi.congr_fun (fun k _ ↦ ?_) measurableSet_Ioi
  simp only [Function.comp_apply, abs_neg, neg_sq]

private lemma norm_gaussianMomentIntegrand (n : ℕ) (t a k : ℝ) :
    ‖(Complex.I * (k : ℂ)) ^ n *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)‖ =
      |k| ^ n * Real.exp (-t * k ^ 2) := by
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp]
  congr 1
  simp only [sub_re, mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    sq, neg_mul]
  ring_nf

/-- Integrability of the `n`-th Gaussian Fourier moment integrand for `t > 0`. -/
theorem integrable_gaussianFourierMoment (n : ℕ) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Integrable (fun k : ℝ ↦
      (Complex.I * (k : ℂ)) ^ n *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)) := by
  refine ⟨by fun_prop, ?_⟩
  have hfin := (integrable_abs_pow_mul_exp_neg_mul_sq n ht).hasFiniteIntegral
  rw [← hasFiniteIntegral_norm_iff]
  convert hfin using 2 with k
  exact norm_gaussianMomentIntegrand n t a k

/-- Differentiating `gaussianFourierMoment n t` with respect to `a` raises the moment order
to `n + 1`. -/
theorem hasDerivAt_gaussianFourierMoment (n : ℕ) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    HasDerivAt (gaussianFourierMoment n t) (gaussianFourierMoment (n + 1) t a) a := by
  let F : ℝ → ℝ → ℂ := fun b k ↦
    (Complex.I * (k : ℂ)) ^ n *
      Complex.exp (Complex.I * (k : ℂ) * (b : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)
  let F' : ℝ → ℝ → ℂ := fun b k ↦
    (Complex.I * (k : ℂ)) ^ (n + 1) *
      Complex.exp (Complex.I * (k : ℂ) * (b : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)
  have h_diff : ∀ᵐ k : ℝ, ∀ b ∈ (Set.univ : Set ℝ), HasDerivAt (F · k) (F' b k) b := by
    refine Filter.Eventually.of_forall fun k b _ ↦ ?_
    have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (k : ℂ) * (x : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)
        (Complex.I * (k : ℂ)) b := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 b := Complex.ofRealCLM.hasDerivAt
      simpa using ((h1.const_mul (Complex.I * (k : ℂ))).sub_const ((t : ℂ) * (k : ℂ) ^ 2))
    have hexp := hlin.cexp.const_mul ((Complex.I * (k : ℂ)) ^ n)
    refine hexp.congr_deriv ?_
    simp only [F', pow_succ]
    ring
  have h_bound : ∀ᵐ k : ℝ, ∀ b ∈ (Set.univ : Set ℝ),
      ‖F' b k‖ ≤ |k| ^ (n + 1) * Real.exp (-t * k ^ 2) :=
    Filter.Eventually.of_forall fun k b _ ↦ (norm_gaussianMomentIntegrand (n + 1) t b k).le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall fun b ↦ (integrable_gaussianFourierMoment n ht b).1)
    (integrable_gaussianFourierMoment n ht a)
    (integrable_gaussianFourierMoment (n + 1) ht a).1
    h_bound (integrable_abs_pow_mul_exp_neg_mul_sq (n + 1) ht) h_diff).2

/-- Zeroth 1D Gaussian Fourier moment `I₀(t, a) = √(π / t) * exp(-a² / (4 t))`. -/
theorem gaussianFourierMoment_zero {t : ℝ} (ht : 0 < t) (a : ℝ) :
    gaussianFourierMoment 0 t a =
      (Real.sqrt (Real.pi / t) : ℂ) *
        Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := by
  have hb : (0 : ℝ) < (t : ℂ).re := by simpa using ht
  have hfg := fourierIntegral_gaussian hb (a : ℂ)
  have hsqrt : ((Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / t) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos ht).le, Real.sqrt_eq_rpow]
  rw [gaussianFourierMoment_def]
  calc
    ∫ k : ℝ, (Complex.I * (k : ℂ)) ^ 0 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)
        = ∫ k : ℝ, Complex.exp (Complex.I * (a : ℂ) * (k : ℂ)) *
            Complex.exp (-(t : ℂ) * (k : ℂ) ^ 2) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
          dsimp only
          rw [pow_zero, one_mul, ← Complex.exp_add]
          congr 1
          ring
    _ = ((Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := hfg
    _ = (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := by
          rw [hsqrt]

/-- First 1D Gaussian Fourier moment `I₁(t, a) = -(a / (2 t)) * I₀(t, a)`. -/
theorem gaussianFourierMoment_one {t : ℝ} (ht : 0 < t) (a : ℝ) :
    gaussianFourierMoment 1 t a =
      -((a : ℂ) / (2 * (t : ℂ))) * (Real.sqrt (Real.pi / t) : ℂ) *
        Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := by
  have hfun : gaussianFourierMoment 0 t = fun b : ℝ ↦
      (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((b : ℂ) ^ 2) / (4 * (t : ℂ))) :=
    funext (gaussianFourierMoment_zero ht)
  have hd_lhs := hasDerivAt_gaussianFourierMoment 0 ht a
  have hsq : HasDerivAt (fun b : ℝ ↦ ((b : ℂ) ^ 2)) (2 * (a : ℂ)) a := by
    simpa using (hasDerivAt_pow 2 (a : ℂ)).comp_ofReal
  have hd_arg : HasDerivAt (fun b : ℝ ↦ -((b : ℂ) ^ 2) / (4 * (t : ℂ)))
      (-(2 * (a : ℂ)) / (4 * (t : ℂ))) a :=
    (hsq.neg).div_const (4 * (t : ℂ))
  have hd_rhs : HasDerivAt
      (fun b : ℝ ↦ (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((b : ℂ) ^ 2) / (4 * (t : ℂ))))
      ((Real.sqrt (Real.pi / t) : ℂ) *
        (Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) * (-(2 * (a : ℂ)) / (4 * (t : ℂ))))) a :=
    (hd_arg.cexp).const_mul _
  rw [hfun] at hd_lhs
  rw [hd_lhs.unique hd_rhs]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht0]
  ring

/-- Second 1D Gaussian Fourier moment `I₂(t, a) = ((a² - 2 t) / (4 t²)) * I₀(t, a)`. -/
theorem gaussianFourierMoment_two {t : ℝ} (ht : 0 < t) (a : ℝ) :
    gaussianFourierMoment 2 t a =
      (((a : ℂ) ^ 2 - 2 * (t : ℂ)) / (4 * (t : ℂ) ^ 2)) *
        (Real.sqrt (Real.pi / t) : ℂ) *
        Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := by
  have hfun : gaussianFourierMoment 1 t = fun b : ℝ ↦
      -((b : ℂ) / (2 * (t : ℂ))) * (Real.sqrt (Real.pi / t) : ℂ) *
        Complex.exp (-((b : ℂ) ^ 2) / (4 * (t : ℂ))) :=
    funext (gaussianFourierMoment_one ht)
  have hd_lhs := hasDerivAt_gaussianFourierMoment 1 ht a
  have h_id : HasDerivAt (fun b : ℝ ↦ (b : ℂ)) 1 a := Complex.ofRealCLM.hasDerivAt
  have hd_pre : HasDerivAt (fun b : ℝ ↦ -((b : ℂ) / (2 * (t : ℂ))))
      (-(1 / (2 * (t : ℂ)))) a :=
    (h_id.div_const (2 * (t : ℂ))).neg
  have hsq : HasDerivAt (fun b : ℝ ↦ ((b : ℂ) ^ 2)) (2 * (a : ℂ)) a := by
    simpa using (hasDerivAt_pow 2 (a : ℂ)).comp_ofReal
  have hd_arg : HasDerivAt (fun b : ℝ ↦ -((b : ℂ) ^ 2) / (4 * (t : ℂ)))
      (-(2 * (a : ℂ)) / (4 * (t : ℂ))) a :=
    (hsq.neg).div_const (4 * (t : ℂ))
  have hd_rhs := ((hd_pre.mul_const (Real.sqrt (Real.pi / t) : ℂ)).mul hd_arg.cexp)
  rw [hfun] at hd_lhs
  rw [hd_lhs.unique hd_rhs]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht0]
  ring

/-- Third 1D Gaussian Fourier moment `I₃(t, a) = ((6 a t - a³) / (8 t³)) * I₀(t, a)`. -/
theorem gaussianFourierMoment_three {t : ℝ} (ht : 0 < t) (a : ℝ) :
    gaussianFourierMoment 3 t a =
      ((6 * (a : ℂ) * (t : ℂ) - (a : ℂ) ^ 3) / (8 * (t : ℂ) ^ 3)) *
        (Real.sqrt (Real.pi / t) : ℂ) *
        Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := by
  have hfun : gaussianFourierMoment 2 t = fun b : ℝ ↦
      (((b : ℂ) ^ 2 - 2 * (t : ℂ)) / (4 * (t : ℂ) ^ 2)) *
        (Real.sqrt (Real.pi / t) : ℂ) *
        Complex.exp (-((b : ℂ) ^ 2) / (4 * (t : ℂ))) :=
    funext (gaussianFourierMoment_two ht)
  have hd_lhs := hasDerivAt_gaussianFourierMoment 2 ht a
  have hsq : HasDerivAt (fun b : ℝ ↦ ((b : ℂ) ^ 2)) (2 * (a : ℂ)) a := by
    simpa using (hasDerivAt_pow 2 (a : ℂ)).comp_ofReal
  have hd_pre : HasDerivAt
      (fun b : ℝ ↦ ((b : ℂ) ^ 2 - 2 * (t : ℂ)) / (4 * (t : ℂ) ^ 2))
      ((2 * (a : ℂ)) / (4 * (t : ℂ) ^ 2)) a :=
    (hsq.sub_const (2 * (t : ℂ))).div_const (4 * (t : ℂ) ^ 2)
  have hd_arg : HasDerivAt (fun b : ℝ ↦ -((b : ℂ) ^ 2) / (4 * (t : ℂ)))
      (-(2 * (a : ℂ)) / (4 * (t : ℂ))) a :=
    (hsq.neg).div_const (4 * (t : ℂ))
  have hd_rhs := ((hd_pre.mul_const (Real.sqrt (Real.pi / t) : ℂ)).mul hd_arg.cexp)
  rw [hfun] at hd_lhs
  rw [hd_lhs.unique hd_rhs]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht0]
  ring

/-- Zeroth power 1D Gaussian Fourier integral. -/
theorem integral_pow_cexp_zero {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ k : ℝ, (k : ℂ) ^ 0 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2) =
      (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := by
  simpa [gaussianFourierMoment_def] using gaussianFourierMoment_zero ht a

/-- First power 1D Gaussian Fourier integral. -/
theorem integral_pow_cexp_one {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ k : ℝ, (k : ℂ) ^ 1 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2) =
      Complex.I * ((a : ℂ) / (2 * (t : ℂ))) * (Real.sqrt (Real.pi / t) : ℂ) *
        Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := by
  have h : (fun k : ℝ ↦ (k : ℂ) ^ 1 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)) =
      fun k : ℝ ↦ (-Complex.I) * ((Complex.I * (k : ℂ)) ^ 1 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)) := by
    ext k; ring_nf; simp [Complex.I_sq]
  rw [h, integral_const_mul, ← gaussianFourierMoment_def, gaussianFourierMoment_one ht]
  ring_nf

/-- Second power 1D Gaussian Fourier integral. -/
theorem integral_pow_cexp_two {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ k : ℝ, (k : ℂ) ^ 2 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2) =
      ((2 * (t : ℂ) - (a : ℂ) ^ 2) / (4 * (t : ℂ) ^ 2)) *
        (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := by
  have h : (fun k : ℝ ↦ (k : ℂ) ^ 2 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)) =
      fun k : ℝ ↦ (-1 : ℂ) * ((Complex.I * (k : ℂ)) ^ 2 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)) := by
    ext k; ring_nf; simp [Complex.I_sq]
  rw [h, integral_const_mul, ← gaussianFourierMoment_def, gaussianFourierMoment_two ht]
  ring

/-- Third power 1D Gaussian Fourier integral. -/
theorem integral_pow_cexp_three {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ k : ℝ, (k : ℂ) ^ 3 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2) =
      Complex.I * ((6 * (a : ℂ) * (t : ℂ) - (a : ℂ) ^ 3) / (8 * (t : ℂ) ^ 3)) *
        (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((a : ℂ) ^ 2) / (4 * (t : ℂ))) := by
  have h : (fun k : ℝ ↦ (k : ℂ) ^ 3 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)) =
      fun k : ℝ ↦ Complex.I * ((Complex.I * (k : ℂ)) ^ 3 *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ) - (t : ℂ) * (k : ℂ) ^ 2)) := by
    ext k; ring_nf; simp
  rw [h, integral_const_mul, ← gaussianFourierMoment_def, gaussianFourierMoment_three ht]
  ring

/-! ### 2. General `d`-Dimensional Regularized Inverse Fourier Transform & Decay -/

/-- Gaussian-regularized `d`-dimensional inverse Fourier transform
`((2π)^d)⁻¹ ∫ k, exp(i ⟨k, r⟩ - ε ‖k‖²) * H k`. -/
noncomputable def regInvFourier (d : ℕ) (H : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((2 * Real.pi) ^ d : ℂ)⁻¹ *
    ∫ k : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H k

/-- Definitional expansion of `regInvFourier`. -/
theorem regInvFourier_def (d : ℕ) (H : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    regInvFourier d H ε r =
      ((2 * Real.pi) ^ d : ℂ)⁻¹ *
        ∫ k : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H k := by
  rfl

/-- Scalar homogeneity of `regInvFourier` in the Fourier kernel. -/
theorem regInvFourier_const_mul (d : ℕ) (c : ℂ) (H : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    regInvFourier d (fun k ↦ c * H k) ε r = c * regInvFourier d H ε r := by
  simp only [regInvFourier_def]
  have hfun : (fun k : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * (c * H k)) =
      fun k ↦ c * (Complex.exp (Complex.I * (inner ℝ k r : ℂ) -
        (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H k) := by
    ext k; ring
  rw [hfun, integral_const_mul]
  ring

/-- Additivity of `regInvFourier` for integrable Gaussian-damped kernels. -/
theorem regInvFourier_add (d : ℕ) {H₁ H₂ : EuclideanSpace ℝ (Fin d) → ℂ} {ε : ℝ}
    {r : EuclideanSpace ℝ (Fin d)}
    (h₁ : Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H₁ k))
    (h₂ : Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H₂ k)) :
    regInvFourier d (fun k ↦ H₁ k + H₂ k) ε r =
      regInvFourier d H₁ ε r + regInvFourier d H₂ ε r := by
  simp only [regInvFourier_def, mul_add]
  rw [integral_add h₁ h₂]
  ring

/-- Homogeneous scaling law for `regInvFourier`: if `H (c • k) = (c : ℂ) ^ m * H k` for
`c > 0`, then for `r ≠ 0`, `regInvFourier d H ε r` scales as
`‖r‖ ^ (-(d : ℤ) - m) * regInvFourier d H (ε / ‖r‖²) (‖r‖⁻¹ • r)`. -/
theorem regInvFourier_homogeneous_scaling (d : ℕ) (m : ℤ)
    {H : EuclideanSpace ℝ (Fin d) → ℂ}
    (hH : ∀ {c : ℝ}, 0 < c → ∀ k, H (c • k) = (c : ℂ) ^ m * H k)
    (ε : ℝ) {r : EuclideanSpace ℝ (Fin d)} (hr : r ≠ 0) :
    regInvFourier d H ε r =
      ((‖r‖ ^ (-(d : ℤ) - m) : ℝ) : ℂ) *
        regInvFourier d H (ε / ‖r‖ ^ 2) (‖r‖⁻¹ • r) := by
  have hR : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hR0 : ‖r‖ ≠ 0 := hR.ne'
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun k ↦
    Complex.exp (Complex.I * (inner ℝ k (‖r‖⁻¹ • r) : ℂ) -
      ((ε / ‖r‖ ^ 2 : ℝ) : ℂ) * (‖k‖ ^ 2 : ℂ)) * H (‖r‖⁻¹ • k)
  have hcomp : (fun k : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H k) =
      fun k ↦ f (‖r‖ • k) := by
    ext k
    dsimp only [f]
    have h_inner : inner ℝ (‖r‖ • k) (‖r‖⁻¹ • r) = inner ℝ k r := by
      simp [inner_smul_left, inner_smul_right, hR0]
    have h_norm : (ε / ‖r‖ ^ 2) * ‖‖r‖ • k‖ ^ 2 = ε * ‖k‖ ^ 2 := by
      simp only [norm_smul, Real.norm_of_nonneg hR.le]
      field_simp [hR0]
    have h_smul : ‖r‖⁻¹ • (‖r‖ • k) = k := by
      rw [smul_smul, inv_mul_cancel₀ hR0, one_smul]
    rw [h_inner, h_smul]
    congr 2
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      h_norm]
  have hscale : f = fun k ↦ ((‖r‖ : ℂ) ^ (-m)) *
      (Complex.exp (Complex.I * (inner ℝ k (‖r‖⁻¹ • r) : ℂ) -
        ((ε / ‖r‖ ^ 2 : ℝ) : ℂ) * (‖k‖ ^ 2 : ℂ)) * H k) := by
    ext k
    dsimp only [f]
    rw [hH (inv_pos.mpr hR)]
    push_cast
    rw [inv_zpow, zpow_neg]
    ring
  rw [regInvFourier_def, hcomp,
    Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d))) f ‖r‖
      (hR := hR.le),
    finrank_euclideanSpace_fin, hscale, integral_const_mul, regInvFourier_def, real_smul]
  push_cast
  have hR_c : (‖r‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0
  rw [← zpow_natCast (‖r‖ : ℂ) d, ← zpow_neg, zpow_sub₀ hR_c, zpow_neg, div_eq_mul_inv,
    zpow_neg]
  ring

private lemma tendsto_div_sq_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε / c) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : Tendsto (fun ε : ℝ ↦ ε / c) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id (x := (0 : ℝ)).div_const c).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_pos hε hc

/-- Universal `1 / ‖r‖^d` decay law for degree-`0` homogeneous size-disorder kernels
(`m = 0`, Abstract, Eq. 601, Eq. 789). -/
theorem regInvFourier_tendsto_sizeDisorder_decay (d : ℕ)
    {H : EuclideanSpace ℝ (Fin d) → ℂ}
    (hH : ∀ {c : ℝ}, 0 < c → ∀ k, H (c • k) = H k)
    {r : EuclideanSpace ℝ (Fin d)} (hr : r ≠ 0) {L : ℂ}
    (hL : Tendsto (fun ε ↦ regInvFourier d H ε (‖r‖⁻¹ • r)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε ↦ regInvFourier d H ε r) (𝓝[>] 0)
      (𝓝 (((‖r‖ ^ (-(d : ℤ)) : ℝ) : ℂ) * L)) := by
  have hR2 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
  have hHom : ∀ {c : ℝ}, 0 < c → ∀ k, H (c • k) = (c : ℂ) ^ (0 : ℤ) * H k := by
    intro c hc k; simp [hH hc k]
  have hrew : (fun ε ↦ regInvFourier d H ε r) = fun ε ↦
      ((‖r‖ ^ (-(d : ℤ)) : ℝ) : ℂ) * regInvFourier d H (ε / ‖r‖ ^ 2) (‖r‖⁻¹ • r) := by
    ext ε
    simpa only [sub_zero] using regInvFourier_homogeneous_scaling d 0 hHom ε hr
  rw [hrew]
  exact (hL.comp (tendsto_div_sq_nhdsGT_zero hR2)).const_mul _

/-- Universal `1 / ‖r‖^{d-1}` decay law for degree-`-1` homogeneous point-force kernels
(`m = -1`, Abstract, line 863). -/
theorem regInvFourier_tendsto_pointForce_decay (d : ℕ)
    {H : EuclideanSpace ℝ (Fin d) → ℂ}
    (hH : ∀ {c : ℝ}, 0 < c → ∀ k, H (c • k) = (c : ℂ)⁻¹ * H k)
    {r : EuclideanSpace ℝ (Fin d)} (hr : r ≠ 0) {L : ℂ}
    (hL : Tendsto (fun ε ↦ regInvFourier d H ε (‖r‖⁻¹ • r)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε ↦ regInvFourier d H ε r) (𝓝[>] 0)
      (𝓝 (((‖r‖ ^ (-((d : ℤ) - 1)) : ℝ) : ℂ) * L)) := by
  have hR2 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
  have hHom : ∀ {c : ℝ}, 0 < c → ∀ k, H (c • k) = (c : ℂ) ^ (-1 : ℤ) * H k := by
    intro c hc k; simpa [zpow_neg_one] using hH hc k
  have hrew : (fun ε ↦ regInvFourier d H ε r) = fun ε ↦
      ((‖r‖ ^ (-((d : ℤ) - 1)) : ℝ) : ℂ) *
        regInvFourier d H (ε / ‖r‖ ^ 2) (‖r‖⁻¹ • r) := by
    ext ε
    have hs := regInvFourier_homogeneous_scaling d (-1) hHom ε hr
    rwa [show -(d : ℤ) - (-1 : ℤ) = -((d : ℤ) - 1) by ring] at hs
  rw [hrew]
  exact (hL.comp (tendsto_div_sq_nhdsGT_zero hR2)).const_mul _

/-- Replacing `exp(i ⟨k, r⟩)` with `exp(-i ⟨k, r⟩)` in `regInvFourier` evaluates the transform
at `-r` (relating Eq. 361 to Eq. 746). -/
theorem regInvFourier_neg_phase (d : ℕ) (H : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    ((2 * Real.pi) ^ d : ℂ)⁻¹ *
        ∫ k : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H k =
      regInvFourier d H ε (-r) := by
  rw [regInvFourier_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  simp only [inner_neg_right, Complex.ofReal_neg]
  ring_nf

/-- Spatial inversion `r ↦ -r` in `regInvFourier` corresponds to wavevector inversion
`k ↦ -k` in the kernel `H`. -/
theorem regInvFourier_neg_r (d : ℕ) (H : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    regInvFourier d H ε (-r) = regInvFourier d (fun k ↦ H (-k)) ε r := by
  simp only [regInvFourier_def]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  simp only [inner_neg_left, inner_neg_right, neg_neg, norm_neg]

/-- For an odd Fourier kernel `H (-k) = -H k` (such as the point-force stress kernels
`𝒮^μ_{αβ}`), using `exp(-i ⟨k, r⟩)` (Eq. 361) negates `regInvFourier` relative to
`exp(i ⟨k, r⟩)` (Eq. 746). -/
theorem regInvFourier_odd_neg_phase (d : ℕ) {H : EuclideanSpace ℝ (Fin d) → ℂ}
    (hodd : ∀ k, H (-k) = -H k) (ε : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    ((2 * Real.pi) ^ d : ℂ)⁻¹ *
        ∫ k : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H k =
      -regInvFourier d H ε r := by
  rw [regInvFourier_neg_phase, regInvFourier_neg_r]
  simp only [hodd, regInvFourier_def, mul_neg, integral_neg]

/-- For an even Fourier kernel `H (-k) = H k` (such as the size-disorder stress kernels
`S_{αβ}`), `exp(-i ⟨k, r⟩)` and `exp(i ⟨k, r⟩)` produce identical regularized inverse Fourier
transforms. -/
theorem regInvFourier_even_neg_phase (d : ℕ) {H : EuclideanSpace ℝ (Fin d) → ℂ}
    (heven : ∀ k, H (-k) = H k) (ε : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    ((2 * Real.pi) ^ d : ℂ)⁻¹ *
        ∫ k : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) * H k =
      regInvFourier d H ε r := by
  rw [regInvFourier_neg_phase, regInvFourier_neg_r]
  simp only [heven]

/-! ### 3. 2D Fubini, Schwinger Parameterization, and Size-Disorder Green's Functions -/

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` in Cartesian coordinates. -/
theorem euclidean2_norm_sq (k : EuclideanSpace ℝ (Fin 2)) :
    ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Inner product on `EuclideanSpace ℝ (Fin 2)` against `!₂[x, y]`. -/
theorem euclidean2_inner_vec (k : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    inner ℝ k !₂[x, y] = k 0 * x + k 1 * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

private def e2Homeo : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun k := (k 0, k 1)
  invFun p := !₂[p.1, p.2]
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) =
        (WithLp.toLp 2) ∘ Homeomorph.finTwoArrow.symm := by
      ext p i; fin_cases i <;> rfl
    rw [h]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      Homeomorph.finTwoArrow.symm.continuous

private lemma e2Homeo_measurePreserving : MeasurePreserving e2Homeo volume volume := by
  have h : (e2Homeo : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ) ∘ WithLp.ofLp := by
    ext k <;> rfl
  rw [h]
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (PiLp.volume_preserving_ofLp (ι := Fin 2))

/-- Integrability equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
theorem integrable_euclidean2_iff {E : Type*} [NormedAddCommGroup E] (f : ℝ × ℝ → E) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦ f (k 0, k 1)) ↔ Integrable f :=
  e2Homeo_measurePreserving.integrable_comp_emb e2Homeo.measurableEmbedding

/-- Integral equality between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
theorem integral_euclidean2_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    ∫ k : EuclideanSpace ℝ (Fin 2), f (k 0, k 1) = ∫ p : ℝ × ℝ, f p :=
  e2Homeo_measurePreserving.integral_comp' (f := e2Homeo.toMeasurableEquiv) f

/-- Product integrability on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_euclidean2_mul {L : Type*} [NormedRing L] {f g : ℝ → L}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦ f (k 0) * g (k 1)) :=
  (integrable_euclidean2_iff (fun p : ℝ × ℝ ↦ f p.1 * g p.2)).mpr (hf.mul_prod hg)

/-- Fubini factorization for separated functions on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_euclidean2_mul {L : Type*} [RCLike L] (f g : ℝ → L) :
    ∫ k : EuclideanSpace ℝ (Fin 2), f (k 0) * g (k 1) = (∫ x : ℝ, f x) * (∫ y : ℝ, g y) := by
  have hp : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod ℝ ℝ
  rw [integral_euclidean2_eq (fun p : ℝ × ℝ ↦ f p.1 * g p.2), hp]
  exact integral_prod_mul (α := ℝ) (β := ℝ) (μ := volume) (ν := volume) f g

/-- Integrability of `exp(-ε ‖k‖²)` on `ℝ²` for `ε > 0`. -/
theorem integrable_exp_neg_mul_normSq_2d {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-ε * ‖k‖ ^ 2)) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-ε * x ^ 2)) := by
    simpa using integrable_abs_pow_mul_exp_neg_mul_sq 0 hε
  have hfun : (fun k : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-ε * ‖k‖ ^ 2)) =
      fun k ↦ Real.exp (-ε * k 0 ^ 2) * Real.exp (-ε * k 1 ^ 2) := by
    ext k; rw [euclidean2_norm_sq, show -ε * (k 0 ^ 2 + k 1 ^ 2) =
      -ε * k 0 ^ 2 + -ε * k 1 ^ 2 by ring,
      Real.exp_add]
  rw [hfun]
  exact integrable_euclidean2_mul h1 h1

/-- Integrability of `‖k‖⁻¹ * exp(-ε ‖k‖²)` on `ℝ²` for `ε > 0`. -/
theorem integrable_inv_norm_mul_exp_2d {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦ ‖k‖⁻¹ * Real.exp (-ε * ‖k‖ ^ 2)) := by
  have hg_Ioi : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * x ^ 2))
      (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hε (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).congr_fun
      (fun x hx ↦ by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
  have hg : Integrable (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * x ^ 2)) := by
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_, hg_Ioi⟩
    have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by ext x; simp
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding, hpre]
    exact hg_Ioi.congr_fun (fun x _ ↦ by simp only [Function.comp_apply, abs_neg, neg_sq])
      measurableSet_Ioi
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      (Real.sqrt 2)⁻¹ * ((|p.1| ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * p.1 ^ 2)) *
        (|p.2| ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * p.2 ^ 2)))) := (hg.mul_prod hg).const_mul _
  rw [show (fun k : EuclideanSpace ℝ (Fin 2) ↦ ‖k‖⁻¹ * Real.exp (-ε * ‖k‖ ^ 2)) =
      fun k ↦ (Real.sqrt (k 0 ^ 2 + k 1 ^ 2))⁻¹ * Real.exp (-ε * (k 0 ^ 2 + k 1 ^ 2)) by
    ext k; rw [← Real.sqrt_sq (norm_nonneg k), euclidean2_norm_sq, Real.sq_sqrt (by positivity)]]
  rw [integrable_euclidean2_iff (fun p : ℝ × ℝ ↦
      (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ * Real.exp (-ε * (p.1 ^ 2 + p.2 ^ 2)))]
  refine hprod.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne (volume : Measure ℝ) 0),
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne (volume : Measure ℝ) 0)] with p hp1 hp2
  have ha1 : 0 < |p.1| := abs_pos.mpr hp1
  have ha2 : 0 < |p.2| := abs_pos.mpr hp2
  have ham : 2 * |p.1| * |p.2| ≤ p.1 ^ 2 + p.2 ^ 2 := by
    nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - |p.2|)]
  have hinv : (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ ≤ (Real.sqrt (2 * |p.1| * |p.2|))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ham)
  have hrpow : (Real.sqrt (2 * |p.1| * |p.2|))⁻¹ =
      (Real.sqrt 2)⁻¹ * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_neg ha1.le, Real.rpow_neg ha2.le]; ring
  rw [Real.norm_of_nonneg (by positivity),
    show -ε * (p.1 ^ 2 + p.2 ^ 2) = -ε * p.1 ^ 2 + -ε * p.2 ^ 2 by ring, Real.exp_add]
  calc
    (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))⁻¹ * (Real.exp (-ε * p.1 ^ 2) * Real.exp (-ε * p.2 ^ 2))
        ≤ (Real.sqrt (2 * |p.1| * |p.2|))⁻¹ *
            (Real.exp (-ε * p.1 ^ 2) * Real.exp (-ε * p.2 ^ 2)) := by gcongr
    _ = (Real.sqrt 2)⁻¹ * ((|p.1| ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * p.1 ^ 2)) *
          (|p.2| ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * p.2 ^ 2))) := by rw [hrpow]; ring

/-- Schwinger identity `u⁻¹ = ∫ s in Ioi 0, exp(-s * u)` for `u > 0`. -/
theorem inv_eq_integral_exp_neg {u : ℝ} (hu : 0 < u) :
    u⁻¹ = ∫ s : ℝ in Set.Ioi 0, Real.exp (-s * u) := by
  have h : (fun s : ℝ ↦ Real.exp (-s * u)) = fun s ↦ Real.exp (-(u * s)) := by ext s; ring_nf
  rw [h, integral_comp_mul_left_Ioi (fun x ↦ Real.exp (-x)) 0 hu, mul_zero,
    integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one]

/-- Second-order Schwinger identity `(u ^ 2)⁻¹ = ∫ s in Ioi 0, s * exp(-s * u)` for `u > 0`. -/
theorem inv_sq_eq_integral_mul_exp_neg {u : ℝ} (hu : 0 < u) :
    (u ^ 2)⁻¹ = ∫ s : ℝ in Set.Ioi 0, s * Real.exp (-s * u) := by
  have hunit : ∫ x : ℝ in Set.Ioi 0, x * Real.exp (-x) = 1 := by
    let g : ℝ → ℝ := fun x ↦ -(x + 1) * Real.exp (-x)
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (x * Real.exp (-x)) x := fun x _ ↦
      (((hasDerivAt_id x).add_const (1 : ℝ)).neg.mul
        (by simpa using (hasDerivAt_id x).neg.exp)).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)
    have htend : Tendsto g atTop (𝓝 0) := by
      have hrew : g = fun x : ℝ ↦ -(x ^ 1 * Real.exp (-x)) - Real.exp (-x) := by
        ext x; dsimp only [g]; ring
      rw [hrew, show (0 : ℝ) = -0 - 0 by ring]
      exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg.sub
        tendsto_exp_neg_atTop_nhds_zero
    simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop) hderiv
      (fun x hx ↦ mul_nonneg hx.le (Real.exp_pos (-x)).le) htend
  have h : (fun s : ℝ ↦ s * Real.exp (-s * u)) =
      fun s ↦ u⁻¹ * ((u * s) * Real.exp (-(u * s))) := by ext s; field_simp [hu.ne']
  rw [h, integral_const_mul, integral_comp_mul_left_Ioi (fun x ↦ x * Real.exp (-x)) 0 hu,
    mul_zero, hunit, smul_eq_mul, mul_one]
  ring

/-- Shifting an improper integral from `Set.Ioi 0` to `Set.Ioi ε`. -/
theorem integral_Ioi_shift_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (ε : ℝ) :
    ∫ s : ℝ in Set.Ioi 0, g (s + ε) = ∫ t : ℝ in Set.Ioi ε, g t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hind : (fun s : ℝ ↦ (Set.Ioi 0).indicator (fun r ↦ g (r + ε)) s) =
      fun s ↦ (Set.Ioi ε).indicator g (s + ε) := by
    ext s
    by_cases hs : 0 < s
    · simp [hs, show ε < s + ε by linarith]
    · simp [hs, show ¬ (ε < s + ε) by linarith]
  rw [hind, integral_add_right_eq_self]

private lemma integrableOn_exp_neg_mul_Ioi {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-v * s)) (Set.Ioi 0) := by
  have h1 : ∫ s : ℝ in Set.Ioi 0, v * Real.exp (-v * s) = 1 := by
    rw [integral_const_mul, show (fun s : ℝ ↦ Real.exp (-v * s)) =
      fun s ↦ Real.exp (-s * v) by ext s; ring_nf, ← inv_eq_integral_exp_neg hv,
      mul_inv_cancel₀ hv.ne']
  exact ((integrable_of_integral_eq_one h1).const_mul v⁻¹).congr
    (Filter.Eventually.of_forall fun s ↦ by field_simp [hv.ne'])

private lemma integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) (hm : m ≤ 1) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s : ℝ ↦ s ^ m * Real.exp (-s * u)) (Set.Ioi 0) := by
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · exact (integrableOn_exp_neg_mul_Ioi hu).congr_fun
      (fun s _ ↦ by dsimp only; rw [pow_zero, one_mul]; ring_nf) measurableSet_Ioi
  · have hu2 : 0 < u / 2 := by positivity
    refine ((integrableOn_exp_neg_mul_Ioi hu2).const_mul (2 / u)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hle : (u / 2) * s ≤ Real.exp ((u / 2) * s) := by
      linarith [Real.add_one_le_exp ((u / 2) * s)]
    have hexp3 : Real.exp ((u / 2) * s) *
        (Real.exp (-(u / 2) * s) * Real.exp (-(u / 2) * s)) = Real.exp (-(u / 2) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp : s * Real.exp (-s * u) ≤ (2 / u) * Real.exp (-(u / 2) * s) := by
      calc
        s * Real.exp (-s * u)
            = ((2 / u) * ((u / 2) * s)) *
                (Real.exp (-(u / 2) * s) * Real.exp (-(u / 2) * s)) := by
                rw [← Real.exp_add]; field_simp [hu.ne']; ring_nf
        _ ≤ ((2 / u) * Real.exp ((u / 2) * s)) *
              (Real.exp (-(u / 2) * s) * Real.exp (-(u / 2) * s)) := by gcongr
        _ = (2 / u) * Real.exp (-(u / 2) * s) := by rw [mul_assoc (2 / u), hexp3]
    simpa [Real.norm_of_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)] using hexp

/-- Master 2D Schwinger-Fubini identity for monomial kernels `k₀^a k₁^b / ‖k‖^(2(m+1))`
with `m ≤ 1` (`m = 0` for `1 / ‖k‖²`, `m = 1` for `1 / ‖k‖⁴`) and `a + b = m + 2`. -/
theorem regInvFourier_2d_monomial_div_normPow (m a b : ℕ) (hm : m ≤ 1) (hab : a + b = m + 2)
    {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    regInvFourier 2
      (fun k : EuclideanSpace ℝ (Fin 2) ↦
        ((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b) / ((‖k‖ : ℂ) ^ (2 * (m + 1))))
      ε !₂[x, y] =
      ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
        ∫ t : ℝ in Set.Ioi ε,
          ((t - ε : ℝ) : ℂ) ^ m *
            (∫ u : ℝ, (u : ℂ) ^ a *
              Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) - (t : ℂ) * (u : ℂ) ^ 2)) *
            (∫ v : ℝ, (v : ℂ) ^ b *
              Complex.exp (Complex.I * (v : ℂ) * (y : ℂ) - (t : ℂ) * (v : ℂ) ^ 2)) := by
  let μs : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  let μk : Measure (EuclideanSpace ℝ (Fin 2)) := volume
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun s k ↦
    ((s : ℂ) ^ m) *
      (((k 0 : ℂ) ^ a *
          Complex.exp (Complex.I * (k 0 : ℂ) * (x : ℂ) - ((s + ε : ℝ) : ℂ) * (k 0 : ℂ) ^ 2)) *
       ((k 1 : ℂ) ^ b *
          Complex.exp (Complex.I * (k 1 : ℂ) * (y : ℂ) - ((s + ε : ℝ) : ℂ) * (k 1 : ℂ) ^ 2)))
  have hF_eq : ∀ s : ℝ, ∀ k : EuclideanSpace ℝ (Fin 2),
      F s k =
        Complex.exp (Complex.I * (inner ℝ k !₂[x, y] : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) *
          ((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b) *
          ((s ^ m * Real.exp (-s * ‖k‖ ^ 2) : ℝ) : ℂ) := by
    intro s k
    have hexp :
        Complex.exp (Complex.I * (k 0 : ℂ) * (x : ℂ) - ((s + ε : ℝ) : ℂ) * (k 0 : ℂ) ^ 2) *
          Complex.exp (Complex.I * (k 1 : ℂ) * (y : ℂ) - ((s + ε : ℝ) : ℂ) * (k 1 : ℂ) ^ 2) =
        Complex.exp (Complex.I * ((k 0 : ℂ) * (x : ℂ) + (k 1 : ℂ) * (y : ℂ)) -
          (ε : ℂ) * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2)) *
          ((Real.exp (-s * (k 0 ^ 2 + k 1 ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h1 : F s k = ((s : ℂ) ^ m) * ((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b) *
        (Complex.exp (Complex.I * (k 0 : ℂ) * (x : ℂ) - ((s + ε : ℝ) : ℂ) * (k 0 : ℂ) ^ 2) *
         Complex.exp (Complex.I * (k 1 : ℂ) * (y : ℂ) - ((s + ε : ℝ) : ℂ) * (k 1 : ℂ) ^ 2)) := by
      dsimp only [F]; ring
    have hnorm2 : ((‖k‖ : ℂ) ^ 2) = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, euclidean2_norm_sq]; push_cast; rfl
    rw [h1, hexp, euclidean2_inner_vec]
    push_cast
    rw [hnorm2]
    ring
  have h_ae_k : ∀ᵐ k : EuclideanSpace ℝ (Fin 2) ∂μk, k ≠ 0 := Measure.ae_ne μk 0
  have h_inner_s : ∀ᵐ k : EuclideanSpace ℝ (Fin 2) ∂μk,
      Integrable (fun s ↦ F s k) μs ∧
        ∫ s, ‖F s k‖ ∂μs =
          |k 0| ^ a * |k 1| ^ b * ((‖k‖ ^ 2) ^ (m + 1))⁻¹ * Real.exp (-ε * ‖k‖ ^ 2) := by
    filter_upwards [h_ae_k] with k hk
    have hu : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
    have hnorm : ∀ s : ℝ, ‖F s k‖ =
        (|k 0| ^ a * |k 1| ^ b * Real.exp (-ε * ‖k‖ ^ 2)) *
          (|s| ^ m * Real.exp (-s * ‖k‖ ^ 2)) := by
      intro s
      rw [hF_eq s k, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hre : (Complex.I * (inner ℝ k !₂[x, y] : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)).re =
          -ε * ‖k‖ ^ 2 := by
        simp [Complex.mul_re, ← Complex.ofReal_pow]
      rw [hre]; ring
    have hint_real : Integrable (fun s : ℝ ↦ s ^ m * Real.exp (-s * ‖k‖ ^ 2)) μs :=
      integrableOn_pow_mul_exp_neg_Ioi m hm hu
    refine ⟨?_, ?_⟩
    · refine (hint_real.const_mul (|k 0| ^ a * |k 1| ^ b * Real.exp (-ε * ‖k‖ ^ 2))).mono'
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [hnorm s, abs_of_pos hs]
    · have hint_eq : ∫ s, ‖F s k‖ ∂μs =
          (|k 0| ^ a * |k 1| ^ b * Real.exp (-ε * ‖k‖ ^ 2)) *
            ∫ s, s ^ m * Real.exp (-s * ‖k‖ ^ 2) ∂μs := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        rw [hnorm s, abs_of_pos hs]
      have hsch : ∫ s, s ^ m * Real.exp (-s * ‖k‖ ^ 2) ∂μs = ((‖k‖ ^ 2) ^ (m + 1))⁻¹ := by
        obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
        · simpa [μs] using (inv_eq_integral_exp_neg hu).symm
        · simpa [μs] using (inv_sq_eq_integral_mul_exp_neg hu).symm
      rw [hint_eq, hsch]; ring
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp [Function.uncurry, F]; fun_prop
  have h_bound_k : Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦ ∫ s, ‖F s k‖ ∂μs) μk := by
    have hdom : Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
        ‖k‖ ^ (-(m : ℝ)) * Real.exp (-ε * ‖k‖ ^ 2)) μk := by
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · simpa using integrable_exp_neg_mul_normSq_2d hε
      · simpa [Real.rpow_neg_one] using integrable_inv_norm_mul_exp_2d hε
    have hasm : AEStronglyMeasurable (fun k : EuclideanSpace ℝ (Fin 2) ↦ ∫ s, ‖F s k‖ ∂μs) μk :=
      (Measurable.aestronglyMeasurable (by fun_prop)).congr
        (h_inner_s.mono fun k hk ↦ hk.2.symm)
    refine hdom.mono' hasm ?_
    filter_upwards [h_inner_s, h_ae_k] with k hk_in hk0
    have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk0
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hk_in.2]
    have hk0_le : |k 0| ≤ ‖k‖ := PiLp.norm_apply_le k 0
    have hk1_le : |k 1| ≤ ‖k‖ := PiLp.norm_apply_le k 1
    have hpow_le : |k 0| ^ a * |k 1| ^ b ≤ ‖k‖ ^ (m + 2) := by
      calc |k 0| ^ a * |k 1| ^ b ≤ ‖k‖ ^ a * ‖k‖ ^ b := by gcongr
        _ = ‖k‖ ^ (a + b) := (pow_add ‖k‖ a b).symm
        _ = ‖k‖ ^ (m + 2) := by rw [hab]
    have hratio : |k 0| ^ a * |k 1| ^ b * ((‖k‖ ^ 2) ^ (m + 1))⁻¹ ≤ ‖k‖ ^ (-(m : ℝ)) := by
      calc |k 0| ^ a * |k 1| ^ b * ((‖k‖ ^ 2) ^ (m + 1))⁻¹
          ≤ ‖k‖ ^ (m + 2) * ((‖k‖ ^ 2) ^ (m + 1))⁻¹ := by gcongr
        _ = ‖k‖ ^ (-(m : ℝ)) := by
              rw [← Real.rpow_natCast ‖k‖ (m + 2), ← pow_mul,
                ← Real.rpow_natCast ‖k‖ (2 * (m + 1)), ← Real.rpow_neg hkn.le,
                ← Real.rpow_add hkn]
              congr 1; push_cast; ring
    exact mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le
  have hF_prod : Integrable (Function.uncurry F) (μs.prod μk) :=
    (integrable_prod_iff' hF_meas.aestronglyMeasurable).mpr
      ⟨h_inner_s.mono fun k hk ↦ hk.1, h_bound_k⟩
  have h_lhs_eq : ∫ k : EuclideanSpace ℝ (Fin 2),
      Complex.exp (Complex.I * (inner ℝ k !₂[x, y] : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) *
        (((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b) / ((‖k‖ : ℂ) ^ (2 * (m + 1)))) =
      ∫ k : EuclideanSpace ℝ (Fin 2), ∫ s, F s k ∂μs := by
    refine integral_congr_ae ?_
    filter_upwards [h_ae_k] with k hk
    have hu : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
    have hsch_c : (((‖k‖ : ℂ) ^ (2 * (m + 1))))⁻¹ =
        ∫ s, ((s ^ m * Real.exp (-s * ‖k‖ ^ 2) : ℝ) : ℂ) ∂μs := by
      have hsch_r : ((‖k‖ ^ 2) ^ (m + 1))⁻¹ = ∫ s, s ^ m * Real.exp (-s * ‖k‖ ^ 2) ∂μs := by
        obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
        · simpa [μs] using inv_eq_integral_exp_neg hu
        · simpa [μs] using inv_sq_eq_integral_mul_exp_neg hu
      have hof : ∫ s, ((s ^ m * Real.exp (-s * ‖k‖ ^ 2) : ℝ) : ℂ) ∂μs =
          ((∫ s, s ^ m * Real.exp (-s * ‖k‖ ^ 2) ∂μs : ℝ) : ℂ) := integral_ofReal
      rw [hof, ← hsch_r]; push_cast; ring
    calc
      Complex.exp (Complex.I * (inner ℝ k !₂[x, y] : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) *
          (((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b) / ((‖k‖ : ℂ) ^ (2 * (m + 1))))
          = (Complex.exp (Complex.I * (inner ℝ k !₂[x, y] : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) *
              ((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b)) *
              ∫ s, ((s ^ m * Real.exp (-s * ‖k‖ ^ 2) : ℝ) : ℂ) ∂μs := by
                rw [← hsch_c]; ring
      _ = ∫ s, (Complex.exp (Complex.I * (inner ℝ k !₂[x, y] : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) *
              ((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b)) *
              ((s ^ m * Real.exp (-s * ‖k‖ ^ 2) : ℝ) : ℂ) ∂μs :=
            (integral_const_mul _ _).symm
      _ = ∫ s, F s k ∂μs :=
            integral_congr_ae (Filter.Eventually.of_forall fun s ↦ (hF_eq s k).symm)
  rw [regInvFourier_def, h_lhs_eq, ← integral_integral_swap hF_prod]
  congr 1
  have h_s_eq : ∫ s, (∫ k : EuclideanSpace ℝ (Fin 2), F s k) ∂μs =
      ∫ s, ((s : ℂ) ^ m) *
        (∫ u : ℝ, (u : ℂ) ^ a *
          Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) - ((s + ε : ℝ) : ℂ) * (u : ℂ) ^ 2)) *
        (∫ v : ℝ, (v : ℂ) ^ b *
          Complex.exp (Complex.I * (v : ℂ) * (y : ℂ) - ((s + ε : ℝ) : ℂ) * (v : ℂ) ^ 2)) ∂μs := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have hk_eq : ∫ k : EuclideanSpace ℝ (Fin 2), F s k =
        ((s : ℂ) ^ m) *
          ((∫ u : ℝ, (u : ℂ) ^ a *
              Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) - ((s + ε : ℝ) : ℂ) * (u : ℂ) ^ 2)) *
           (∫ v : ℝ, (v : ℂ) ^ b *
              Complex.exp (Complex.I * (v : ℂ) * (y : ℂ) - ((s + ε : ℝ) : ℂ) * (v : ℂ) ^ 2))) := by
      rw [← integral_euclidean2_mul, ← integral_const_mul]
    rw [mul_assoc, hk_eq]
  rw [h_s_eq]
  simpa [μs] using integral_Ioi_shift_add (fun t : ℝ ↦
    ((t - ε : ℝ) : ℂ) ^ m *
      (∫ u : ℝ, (u : ℂ) ^ a *
        Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) - (t : ℂ) * (u : ℂ) ^ 2)) *
      (∫ v : ℝ, (v : ℂ) ^ b *
        Complex.exp (Complex.I * (v : ℂ) * (y : ℂ) - (t : ℂ) * (v : ℂ) ^ 2))) ε

private lemma hasDerivAt_neg_div (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ -c / s) (c / t ^ 2) t :=
  ((hasDerivAt_inv ht).const_mul (-c)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)

/-- Exact improper integral `∫ t in Ioi ε, t^(-2) * exp(-c / t) = c⁻¹ * (1 - exp(-c / ε))`
for `c > 0`, `ε > 0`. -/
theorem integral_Ioi_inv_sq_mul_exp {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-c / t) =
      c⁻¹ * (1 - Real.exp (-c / ε)) := by
  let g : ℝ → ℝ := fun t ↦ c⁻¹ * Real.exp (-c / t)
  have hc_at : ContinuousAt g ε := by fun_prop (disch := exact hε.ne')
  have hderiv : ∀ t ∈ Set.Ioi ε, HasDerivAt g (t ^ (-2 : ℤ) * Real.exp (-c / t)) t := by
    intro t (ht : ε < t)
    have ht0 : t ≠ 0 := (lt_trans hε ht).ne'
    refine ((hasDerivAt_neg_div c ht0).exp.const_mul c⁻¹).congr_deriv ?_
    rw [show t ^ (-2 : ℤ) = (t ^ 2)⁻¹ from rfl]; field_simp [hc.ne', ht0]
  have hnonneg : ∀ t ∈ Set.Ioi ε, 0 ≤ t ^ (-2 : ℤ) * Real.exp (-c / t) := fun t ht ↦
    mul_nonneg (zpow_nonneg (lt_trans hε ht).le _) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 c⁻¹) := by
    have h0 : Tendsto (fun t : ℝ ↦ -c / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [g] using (Real.continuous_exp.continuousAt.tendsto.comp h0).const_mul c⁻¹
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hc_at.continuousWithinAt hderiv hnonneg htend
  dsimp only [g] at hint; linarith

/-- Limit of `∫ t in Ioi ε, t^(-2) * exp(-c / t)` as `ε → 0⁺` is `c⁻¹` for `c > 0`. -/
theorem tendsto_integral_Ioi_inv_sq_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-c / t))
      (𝓝[>] 0) (𝓝 c⁻¹) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ -c / ε) (𝓝[>] 0) atBot := by
    rw [show (fun ε : ℝ ↦ -c / ε) = fun ε ↦ (-c) * ε⁻¹ by ext ε; ring]
    exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_inv_nhdsGT_zero
  have hexp : Tendsto (fun ε : ℝ ↦ c⁻¹ * (1 - Real.exp (-c / ε))) (𝓝[>] 0)
      (𝓝 (c⁻¹ * (1 - 0))) :=
    (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hdiv)).const_mul c⁻¹
  rw [sub_zero, mul_one] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (integral_Ioi_inv_sq_mul_exp hc hε).symm

/-- Exact improper integral
`∫ t in Ioi ε, t^(-3) * exp(-c / t) = c^(-2) - c⁻¹ * (ε⁻¹ + c⁻¹) * exp(-c / ε)`
for `c > 0`, `ε > 0`. -/
theorem integral_Ioi_inv_cube_mul_exp {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t) =
      c ^ (-2 : ℤ) - c⁻¹ * (ε⁻¹ + c⁻¹) * Real.exp (-c / ε) := by
  let g : ℝ → ℝ := fun t ↦ c⁻¹ * (t⁻¹ + c⁻¹) * Real.exp (-c / t)
  have hc_at : ContinuousAt g ε := by fun_prop (disch := exact hε.ne')
  have hderiv : ∀ t ∈ Set.Ioi ε, HasDerivAt g (t ^ (-3 : ℤ) * Real.exp (-c / t)) t := by
    intro t (ht : ε < t)
    have ht0 : t ≠ 0 := (lt_trans hε ht).ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ c⁻¹ * (s⁻¹ + c⁻¹)) (c⁻¹ * (-((t ^ 2)⁻¹))) t :=
      ((hasDerivAt_inv ht0).add_const c⁻¹).const_mul c⁻¹
    refine (h1.mul (hasDerivAt_neg_div c ht0).exp).congr_deriv ?_
    rw [show t ^ (-3 : ℤ) = (t ^ 3)⁻¹ from rfl]; field_simp [hc.ne', ht0]; ring
  have hnonneg : ∀ t ∈ Set.Ioi ε, 0 ≤ t ^ (-3 : ℤ) * Real.exp (-c / t) := fun t ht ↦
    mul_nonneg (zpow_nonneg (lt_trans hε ht).le _) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 (c ^ (-2 : ℤ))) := by
    have hdiv : Tendsto (fun t : ℝ ↦ -c / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim : Tendsto g atTop (𝓝 (c⁻¹ * (0 + c⁻¹) * Real.exp 0)) :=
      ((tendsto_inv_atTop_zero.add_const c⁻¹).const_mul c⁻¹).mul
        (Real.continuous_exp.continuousAt.tendsto.comp hdiv)
    rw [show c⁻¹ * (0 + c⁻¹) * Real.exp 0 = c ^ (-2 : ℤ) by
      rw [Real.exp_zero, show c ^ (-2 : ℤ) = (c ^ 2)⁻¹ from rfl]; ring] at hlim
    exact hlim
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hc_at.continuousWithinAt hderiv hnonneg htend
  dsimp only [g] at hint; linarith

/-- Limit of `∫ t in Ioi ε, t^(-3) * exp(-c / t)` as `ε → 0⁺` is `c^(-2)` for `c > 0`. -/
theorem tendsto_integral_Ioi_inv_cube_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t))
      (𝓝[>] 0) (𝓝 (c ^ (-2 : ℤ))) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ c / ε) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  have h1 : Tendsto (fun ε : ℝ ↦ (c / ε) * Real.exp (-(c / ε))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdiv
  have h2 : Tendsto (fun ε : ℝ ↦ Real.exp (-(c / ε))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  have hlim : Tendsto (fun ε : ℝ ↦ c ^ (-2 : ℤ) -
      (c ^ (-2 : ℤ) * ((c / ε) * Real.exp (-(c / ε))) +
       c ^ (-2 : ℤ) * Real.exp (-(c / ε)))) (𝓝[>] 0) (𝓝 (c ^ (-2 : ℤ))) := by
    simpa using tendsto_const_nhds.sub
      ((h1.const_mul (c ^ (-2 : ℤ))).add (h2.const_mul (c ^ (-2 : ℤ))))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_Ioi_inv_cube_mul_exp hc hε, show c ^ (-2 : ℤ) = (c ^ 2)⁻¹ from rfl,
    show -c / ε = -(c / ε) by ring]
  field_simp [hc.ne']

/-- Limit of `ε * ∫ t in Ioi ε, t^(-3) * exp(-c / t)` as `ε → 0⁺` is `0` for `c > 0`. -/
theorem tendsto_mul_integral_Ioi_inv_cube_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε * ∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t))
      (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using hid.mul (tendsto_integral_Ioi_inv_cube_mul_exp hc)

/-- Exact improper integral `∫ t in Ioi ε, t^(-4) * exp(-c / t)` for `c > 0`, `ε > 0`. -/
theorem integral_Ioi_inv_fourth_mul_exp {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∫ t : ℝ in Set.Ioi ε, t ^ (-4 : ℤ) * Real.exp (-c / t) =
      2 * c ^ (-3 : ℤ) -
        c⁻¹ * (ε ^ (-2 : ℤ) + 2 * c⁻¹ * ε⁻¹ + 2 * c ^ (-2 : ℤ)) * Real.exp (-c / ε) := by
  let g : ℝ → ℝ := fun t ↦
    c⁻¹ * (t ^ (-2 : ℤ) + 2 * c⁻¹ * t⁻¹ + 2 * c ^ (-2 : ℤ)) * Real.exp (-c / t)
  have hc_at : ContinuousAt g ε :=
    (((continuousAt_id.zpow₀ (-2) (Or.inl hε.ne')).add
      ((continuousAt_id.inv₀ hε.ne').const_mul _)).add_const _ |>.const_mul _).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hε.ne'))
  have hderiv : ∀ t ∈ Set.Ioi ε, HasDerivAt g (t ^ (-4 : ℤ) * Real.exp (-c / t)) t := by
    intro t (ht : ε < t)
    have ht0 : t ≠ 0 := (lt_trans hε ht).ne'
    have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ (-2 : ℤ)) ((-2 : ℤ) * t ^ (-3 : ℤ)) t :=
      hasDerivAt_zpow (-2) t (Or.inl ht0)
    have h1 : HasDerivAt (fun s : ℝ ↦ c⁻¹ * (s ^ (-2 : ℤ) + 2 * c⁻¹ * s⁻¹ + 2 * c ^ (-2 : ℤ)))
        (c⁻¹ * ((-2 : ℤ) * t ^ (-3 : ℤ) + 2 * c⁻¹ * (-((t ^ 2)⁻¹)))) t :=
      ((hpow2.add ((hasDerivAt_inv ht0).const_mul (2 * c⁻¹))).add_const
        (2 * c ^ (-2 : ℤ))).const_mul c⁻¹
    refine (h1.mul (hasDerivAt_neg_div c ht0).exp).congr_deriv ?_
    rw [show t ^ (-4 : ℤ) = (t ^ 4)⁻¹ from rfl,
      show t ^ (-3 : ℤ) = (t ^ 3)⁻¹ from rfl,
      show t ^ (-2 : ℤ) = (t ^ 2)⁻¹ from rfl]
    field_simp [hc.ne', ht0]; ring
  have hnonneg : ∀ t ∈ Set.Ioi ε, 0 ≤ t ^ (-4 : ℤ) * Real.exp (-c / t) := fun t ht ↦
    mul_nonneg (zpow_nonneg (lt_trans hε ht).le _) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 (2 * c ^ (-3 : ℤ))) := by
    have hp2 : Tendsto (fun t : ℝ ↦ t ^ (-2 : ℤ)) atTop (𝓝 0) := by
      simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    have hdiv : Tendsto (fun t : ℝ ↦ -c / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim : Tendsto g atTop
        (𝓝 (c⁻¹ * (0 + 2 * c⁻¹ * 0 + 2 * c ^ (-2 : ℤ)) * Real.exp 0)) :=
      (((hp2.add (tendsto_inv_atTop_zero.const_mul (2 * c⁻¹))).add_const
        (2 * c ^ (-2 : ℤ))).const_mul c⁻¹).mul
        (Real.continuous_exp.continuousAt.tendsto.comp hdiv)
    rw [show c⁻¹ * (0 + 2 * c⁻¹ * 0 + 2 * c ^ (-2 : ℤ)) * Real.exp 0 = 2 * c ^ (-3 : ℤ) by
      rw [Real.exp_zero, show c ^ (-3 : ℤ) = (c ^ 3)⁻¹ from rfl,
        show c ^ (-2 : ℤ) = (c ^ 2)⁻¹ from rfl]
      ring] at hlim
    exact hlim
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hc_at.continuousWithinAt hderiv hnonneg htend
  dsimp only [g] at hint; linarith

/-- Limit of `ε * ∫ t in Ioi ε, t^(-4) * exp(-c / t)` as `ε → 0⁺` is `0` for `c > 0`. -/
theorem tendsto_mul_integral_Ioi_inv_fourth_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε * ∫ t : ℝ in Set.Ioi ε, t ^ (-4 : ℤ) * Real.exp (-c / t))
      (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ c / ε) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  have h1 : Tendsto (fun ε : ℝ ↦ (c / ε) * Real.exp (-(c / ε))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdiv
  have h2 : Tendsto (fun ε : ℝ ↦ Real.exp (-(c / ε))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * c ^ (-3 : ℤ) * ε -
      (c ^ (-2 : ℤ) * ((c / ε) * Real.exp (-(c / ε))) +
       2 * c ^ (-2 : ℤ) * Real.exp (-(c / ε)) +
       2 * c ^ (-3 : ℤ) * (ε * Real.exp (-(c / ε))))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.const_mul (2 * c ^ (-3 : ℤ))).sub
      (((h1.const_mul (c ^ (-2 : ℤ))).add (h2.const_mul (2 * c ^ (-2 : ℤ)))).add
        ((hid.mul h2).const_mul (2 * c ^ (-3 : ℤ))))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_Ioi_inv_fourth_mul_exp hc hε,
    show c ^ (-3 : ℤ) = (c ^ 3)⁻¹ from rfl,
    show c ^ (-2 : ℤ) = (c ^ 2)⁻¹ from rfl,
    show ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ from rfl,
    show -c / ε = -(c / ε) by ring]
  field_simp [hc.ne', hε.ne']

private lemma integrableOn_inv_pow_mul_exp_Ioi (m : ℕ) (hm : 2 ≤ m) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(m : ℤ)) * Real.exp (-c / t)) (Set.Ioi ε) := by
  have ha : (-(m : ℝ)) < -1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  refine (integrableOn_Ioi_rpow_of_lt ha hε).mono'
    (by fun_prop (disch := intro t ht; exact (lt_trans hε ht).ne')) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ε < t)
  have ht0 : 0 < t := lt_trans hε ht
  have hexp : Real.exp (-c / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht0.le)
  rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg ht0.le _) (Real.exp_pos _).le),
    ← Real.rpow_intCast t (-(m : ℤ)), Int.cast_neg, Int.cast_natCast]
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hexp

private lemma regInvFourier_2d_deg2_formula (a b : ℕ) (hab : a + b = 2)
    {ε : ℝ} (hε : 0 < ε) (x y : ℝ) (hxy : 0 < x ^ 2 + y ^ 2) :
    regInvFourier 2
      (fun k : EuclideanSpace ℝ (Fin 2) ↦
        ((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b) / (‖k‖ ^ 2 : ℂ))
      ε !₂[x, y] =
      (((16 * Real.pi)⁻¹ *
        ((if a = 2 ∨ b = 2 then (2 : ℝ) else 0) *
           (∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-((x ^ 2 + y ^ 2) / 4) / t)) -
         (if a = 2 then x ^ 2 else if b = 2 then y ^ 2 else x * y) *
           (∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-((x ^ 2 +
             y ^ 2) / 4) / t))) : ℝ) : ℂ) := by
  have hm := regInvFourier_2d_monomial_div_normPow 0 a b (by omega) hab hε x y
  simp only [pow_zero, one_mul, Nat.zero_add, Nat.mul_one] at hm
  rw [hm]
  set c : ℝ := (x ^ 2 + y ^ 2) / 4
  have hc : 0 < c := by positivity
  have hi2 : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℤ) * Real.exp (-c / t)) (Set.Ioi ε) :=
    integrableOn_inv_pow_mul_exp_Ioi 2 (by omega) hc hε
  have hi3 : IntegrableOn (fun t : ℝ ↦ t ^ (-3 : ℤ) * Real.exp (-c / t)) (Set.Ioi ε) :=
    integrableOn_inv_pow_mul_exp_Ioi 3 (by omega) hc hε
  set k0 : ℝ := if a = 2 ∨ b = 2 then 2 else 0
  set k1 : ℝ := if a = 2 then x ^ 2 else if b = 2 then y ^ 2 else x * y
  have h1d : ∀ t ∈ Set.Ioi ε,
      (∫ u : ℝ, (u : ℂ) ^ a *
          Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) - (t : ℂ) * (u : ℂ) ^ 2)) *
        (∫ v : ℝ, (v : ℂ) ^ b *
          Complex.exp (Complex.I * (v : ℂ) * (y : ℂ) - (t : ℂ) * (v : ℂ) ^ 2)) =
      ((Real.pi / 4 : ℝ) : ℂ) *
        (((k0 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) -
          k1 * (t ^ (-3 : ℤ) * Real.exp (-c / t))) : ℝ) : ℂ) := by
    intro t (ht : ε < t)
    have ht_pos : 0 < t := lt_trans hε ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hsqrt_mul : (Real.sqrt (Real.pi / t) : ℂ) * (Real.sqrt (Real.pi / t) : ℂ) =
        (Real.pi : ℂ) / (t : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos Real.pi_pos ht_pos).le,
        Complex.ofReal_div]
    have hexp_mul : Complex.exp (-((x : ℂ) ^ 2) / (4 * (t : ℂ))) *
        Complex.exp (-((y : ℂ) ^ 2) / (4 * (t : ℂ))) = ((Real.exp (-c / t) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]
      congr 1; dsimp only [c]; push_cast; field_simp [ht0]; ring
    have hfactor : ∀ (p q : ℂ),
        (p * (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((x : ℂ) ^ 2) / (4 * (t : ℂ)))) *
          (q * (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp (-((y : ℂ) ^ 2) / (4 * (t : ℂ)))) =
        (Real.pi : ℂ) * (p * q / (t : ℂ)) * ((Real.exp (-c / t) : ℝ) : ℂ) := by
      intro p q
      calc
        _ = (p * q) * ((Real.sqrt (Real.pi / t) : ℂ) * (Real.sqrt (Real.pi / t) : ℂ)) *
              (Complex.exp (-((x : ℂ) ^ 2) / (4 * (t : ℂ))) *
                Complex.exp (-((y : ℂ) ^ 2) / (4 * (t : ℂ)))) := by ring
        _ = (Real.pi : ℂ) * (p * q / (t : ℂ)) * ((Real.exp (-c / t) : ℝ) : ℂ) := by
              rw [hsqrt_mul, hexp_mul]; ring
    have hz2 : ((t ^ (-2 : ℤ) : ℝ) : ℂ) = ((t : ℂ) ^ 2)⁻¹ := by
      rw [show t ^ (-2 : ℤ) = (t ^ 2)⁻¹ from rfl]; push_cast; rfl
    have hz3 : ((t ^ (-3 : ℤ) : ℝ) : ℂ) = ((t : ℂ) ^ 3)⁻¹ := by
      rw [show t ^ (-3 : ℤ) = (t ^ 3)⁻¹ from rfl]; push_cast; rfl
    rcases (by omega : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [integral_pow_cexp_two ht_pos x, integral_pow_cexp_zero ht_pos y]
      have h1 := hfactor ((2 * (t : ℂ) - (x : ℂ) ^ 2) / (4 * (t : ℂ) ^ 2)) 1
      simp only [one_mul] at h1
      rw [h1]; dsimp only [k0, k1]
      simp only [true_or, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat, Complex.ofReal_div, hz2, hz3]
      field_simp [ht0]
    · rw [integral_pow_cexp_zero ht_pos x, integral_pow_cexp_two ht_pos y]
      have h1 := hfactor 1 ((2 * (t : ℂ) - (y : ℂ) ^ 2) / (4 * (t : ℂ) ^ 2))
      simp only [one_mul] at h1
      rw [h1]; dsimp only [k0, k1]
      simp only [or_true, OfNat.zero_ne_ofNat, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_div, hz2, hz3]
      field_simp [ht0]
    · rw [integral_pow_cexp_one ht_pos x, integral_pow_cexp_one ht_pos y,
        hfactor (Complex.I * ((x : ℂ) / (2 * (t : ℂ)))) (Complex.I * ((y : ℂ) / (2 * (t : ℂ))))]
      dsimp only [k0, k1]
      simp only [OfNat.one_ne_ofNat, or_self, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_ofNat, hz2, hz3]
      calc
        (Real.pi : ℂ) * ((Complex.I * ((x : ℂ) / (2 * (t : ℂ)))) *
            (Complex.I * ((y : ℂ) / (2 * (t : ℂ)))) / (t : ℂ)) * ((Real.exp (-c / t) : ℝ) : ℂ)
            = (Real.pi : ℂ) * ((Complex.I * Complex.I) * ((x : ℂ) * (y : ℂ) / (4 * (t : ℂ) ^ 3))) *
                ((Real.exp (-c / t) : ℝ) : ℂ) := by field_simp [ht0]; ring
        _ = ((Real.pi : ℂ) / 4) * (0 * (((t : ℂ) ^ 2)⁻¹ * ((Real.exp (-c / t) : ℝ) : ℂ)) -
              (x : ℂ) * (y : ℂ) * (((t : ℂ) ^ 3)⁻¹ * ((Real.exp (-c / t) : ℝ) : ℂ))) := by
              rw [Complex.I_mul_I]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1d, integral_const_mul]
  have hof : ∫ t : ℝ in Set.Ioi ε, (((k0 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) -
      k1 * (t ^ (-3 : ℤ) * Real.exp (-c / t))) : ℝ) : ℂ) =
      ((∫ t : ℝ in Set.Ioi ε, (k0 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) -
        k1 * (t ^ (-3 : ℤ) * Real.exp (-c / t))) : ℝ) : ℂ) := integral_ofReal
  have hint_split : ∫ t : ℝ in Set.Ioi ε,
      (k0 * (t ^ (-2 : ℤ) * Real.exp (-c / t)) - k1 * (t ^ (-3 : ℤ) * Real.exp (-c / t))) =
      k0 * (∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-c / t)) -
        k1 * (∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t)) := by
    rw [integral_sub (hi2.const_mul k0) (hi3.const_mul k1), integral_const_mul, integral_const_mul]
  dsimp only [c] at hof hint_split
  rw [hof, hint_split]
  generalize ∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-((x ^ 2 + y ^ 2) / 4) / t) = J2
  generalize ∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-((x ^ 2 + y ^ 2) / 4) / t) = J3
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]; ring

private lemma tendsto_2d_deg2_monomial (a b : ℕ) (hab : a + b = 2) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2
          (fun k : EuclideanSpace ℝ (Fin 2) ↦
            ((k 0 : ℂ) ^ a * (k 1 : ℂ) ^ b) / (‖k‖ ^ 2 : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 ((((if a = 2 ∨ b = 2 then (2 : ℝ) else 0) * (R ^ 2 / 4)⁻¹ -
          (if a = 2 then (R * Real.cos θ) ^ 2
           else if b = 2 then (R * Real.sin θ) ^ 2
           else (R * Real.cos θ) * (R * Real.sin θ)) *
          ((R ^ 2 / 4) ^ (-2 : ℤ))) / (16 * Real.pi) : ℝ) : ℂ)) := by
  set x := R * Real.cos θ
  set y := R * Real.sin θ
  have hR2 : x ^ 2 + y ^ 2 = R ^ 2 := by
    dsimp only [x, y]; linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ
  have hxy : 0 < x ^ 2 + y ^ 2 := by rw [hR2]; positivity
  set c : ℝ := R ^ 2 / 4
  have hc : 0 < c := by positivity
  set k0 : ℝ := if a = 2 ∨ b = 2 then 2 else 0
  set q : ℝ := if a = 2 then x ^ 2 else if b = 2 then y ^ 2 else x * y
  have hreal : Tendsto (fun ε : ℝ ↦
      (16 * Real.pi)⁻¹ *
        (k0 * (∫ t : ℝ in Set.Ioi ε, t ^ (-2 : ℤ) * Real.exp (-c / t)) -
         q * (∫ t : ℝ in Set.Ioi ε, t ^ (-3 : ℤ) * Real.exp (-c / t))))
      (𝓝[>] 0)
      (𝓝 ((k0 * c⁻¹ - q * c ^ (-2 : ℤ)) / (16 * Real.pi))) := by
    simpa [div_eq_inv_mul] using
      (((tendsto_integral_Ioi_inv_sq_mul_exp hc).const_mul k0).sub
        ((tendsto_integral_Ioi_inv_cube_mul_exp hc).const_mul q)).const_mul (16 * Real.pi)⁻¹
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Function.comp_apply]
  rw [regInvFourier_2d_deg2_formula a b hab hε x y hxy]
  dsimp only [c, k0, q]; rw [hR2]

/-- Exact `ε → 0⁺` limit of `regInvFourier 2 (k ↦ k_x² / ‖k‖²)` in polar coordinates. -/
theorem regInvFourier_2d_kxSq_div_normSq {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2 (fun k : EuclideanSpace ℝ (Fin 2) ↦ ((k 0 ^ 2 / ‖k‖ ^ 2 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (((-Real.cos (2 * θ) / (2 * Real.pi * R ^ 2) : ℝ) : ℂ))) := by
  have h := tendsto_2d_deg2_monomial 2 0 (by omega) hR θ
  simp only [true_or, ↓reduceIte] at h
  have htrig : -Real.cos (2 * θ) = 1 - 2 * Real.cos θ ^ 2 := by rw [Real.cos_two_mul]; ring
  have hlim : (((2 * (R ^ 2 / 4)⁻¹ - (R * Real.cos θ) ^ 2 *
      (R ^ 2 / 4) ^ (-2 : ℤ)) / (16 * Real.pi) : ℝ) : ℂ) =
      (((-Real.cos (2 * θ) / (2 * Real.pi * R ^ 2) : ℝ) : ℂ)) := by
    congr 1
    rw [htrig, show (R ^ 2 / 4) ^ (-2 : ℤ) = ((R ^ 2 / 4) ^ 2)⁻¹ from rfl]
    field_simp [hR.ne', Real.pi_ne_zero]; ring
  rw [hlim] at h
  refine h.congr (fun ε ↦ ?_)
  congr 1; ext k; push_cast; ring

/-- Exact `ε → 0⁺` limit of `regInvFourier 2 (k ↦ k_y² / ‖k‖²)` in polar coordinates. -/
theorem regInvFourier_2d_kySq_div_normSq {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2 (fun k : EuclideanSpace ℝ (Fin 2) ↦ ((k 1 ^ 2 / ‖k‖ ^ 2 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (((Real.cos (2 * θ) / (2 * Real.pi * R ^ 2) : ℝ) : ℂ))) := by
  have h := tendsto_2d_deg2_monomial 0 2 (by omega) hR θ
  simp only [or_true, OfNat.zero_ne_ofNat, ↓reduceIte] at h
  have htrig : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination 2 * Real.cos_sq_add_sin_sq θ
  have hlim : (((2 * (R ^ 2 / 4)⁻¹ - (R * Real.sin θ) ^ 2 *
      (R ^ 2 / 4) ^ (-2 : ℤ)) / (16 * Real.pi) : ℝ) : ℂ) =
      (((Real.cos (2 * θ) / (2 * Real.pi * R ^ 2) : ℝ) : ℂ)) := by
    congr 1
    rw [htrig, show (R ^ 2 / 4) ^ (-2 : ℤ) = ((R ^ 2 / 4) ^ 2)⁻¹ from rfl]
    field_simp [hR.ne', Real.pi_ne_zero]; ring
  rw [hlim] at h
  refine h.congr (fun ε ↦ ?_)
  congr 1; ext k; push_cast; ring

/-- Exact `ε → 0⁺` limit of `regInvFourier 2 (k ↦ k_x k_y / ‖k‖²)` in polar coordinates. -/
theorem regInvFourier_2d_kxky_div_normSq {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2 (fun k : EuclideanSpace ℝ (Fin 2) ↦ ((k 0 * k 1 / ‖k‖ ^ 2 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (((-Real.sin (2 * θ) / (2 * Real.pi * R ^ 2) : ℝ) : ℂ))) := by
  have h := tendsto_2d_deg2_monomial 1 1 (by omega) hR θ
  simp only [OfNat.one_ne_ofNat, or_self, ↓reduceIte] at h
  have hlim : (((0 * (R ^ 2 / 4)⁻¹ - R * Real.cos θ * (R * Real.sin θ) *
      (R ^ 2 / 4) ^ (-2 : ℤ)) / (16 * Real.pi) : ℝ) : ℂ) =
      (((-Real.sin (2 * θ) / (2 * Real.pi * R ^ 2) : ℝ) : ℂ)) := by
    congr 1
    rw [show (R ^ 2 / 4) ^ (-2 : ℤ) = ((R ^ 2 / 4) ^ 2)⁻¹ from rfl, Real.sin_two_mul]
    field_simp [hR.ne', Real.pi_ne_zero]; ring
  rw [hlim] at h
  refine h.congr (fun ε ↦ ?_)
  congr 1; ext k; push_cast; ring

private lemma integrable_coord_sq_div_normSq {ε : ℝ} (hε : 0 < ε) (c : ℝ) (j : Fin 2)
    (r : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)) *
        ((c : ℂ) * ((k j ^ 2 / ‖k‖ ^ 2 : ℝ) : ℂ))) := by
  refine ((integrable_exp_neg_mul_normSq_2d hε).const_mul |c|).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with k
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k j)), abs_of_nonneg (sq_nonneg ‖k‖)]
  have hre : (Complex.I * (inner ℝ k r : ℂ) - (ε : ℂ) * (‖k‖ ^ 2 : ℂ)).re = -ε * ‖k‖ ^ 2 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, ← Complex.ofReal_pow]
    ring
  rw [hre]
  have hkj : k j ^ 2 ≤ ‖k‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k j)
  have hdiv : |c| * (k j ^ 2 / ‖k‖ ^ 2) ≤ |c| := by
    by_cases hk : ‖k‖ ^ 2 = 0
    · simp [hk]
    · rw [← mul_div_assoc, div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hk))]
      exact mul_le_mul_of_nonneg_left hkj (abs_nonneg c)
  calc
    Real.exp (-ε * ‖k‖ ^ 2) * (|c| * (k j ^ 2 / ‖k‖ ^ 2))
        = (|c| * (k j ^ 2 / ‖k‖ ^ 2)) * Real.exp (-ε * ‖k‖ ^ 2) := mul_comm _ _
    _ ≤ |c| * Real.exp (-ε * ‖k‖ ^ 2) := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le

private lemma tendsto_2d_S_diag (c₁ c₂ L : ℝ) (j₁ j₂ : Fin 2)
    {r : EuclideanSpace ℝ (Fin 2)}
    (h₁ : Tendsto (fun ε ↦ regInvFourier 2 (fun k ↦ ((k j₁ ^ 2 / ‖k‖ ^ 2 : ℝ) : ℂ)) ε r)
      (𝓝[>] 0) (𝓝 (L : ℂ)))
    (h₂ : Tendsto (fun ε ↦ regInvFourier 2 (fun k ↦ ((k j₂ ^ 2 / ‖k‖ ^ 2 : ℝ) : ℂ)) ε r)
      (𝓝[>] 0) (𝓝 ((-L : ℝ) : ℂ))) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2
          (fun k : EuclideanSpace ℝ (Fin 2) ↦
            (((c₁ * k j₁ ^ 2 + c₂ * k j₂ ^ 2) / ‖k‖ ^ 2 : ℝ) : ℂ)) ε r)
      (𝓝[>] 0) (𝓝 (((c₁ - c₂) * L : ℝ) : ℂ)) := by
  have hlim := (h₁.const_mul (c₁ : ℂ)).add (h₂.const_mul (c₂ : ℂ))
  have hsum : (c₁ : ℂ) * (L : ℂ) + (c₂ : ℂ) * ((-L : ℝ) : ℂ) = (((c₁ - c₂) * L : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsum] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← regInvFourier_const_mul, ← regInvFourier_const_mul,
    ← regInvFourier_add 2 (integrable_coord_sq_div_normSq hε c₁ j₁ r)
      (integrable_coord_sq_div_normSq hε c₂ j₂ r)]
  congr 1; ext k; push_cast; ring

/-- Exact 2D real-space particle-size stress Green's function `S_{xx}(r)` (Eq. 601).
Carries `+1 / (2π)` overall normalization relative to Eq. (601). -/
theorem regInvFourier_2d_Sxx_asympt (R₀ K a₀ : ℝ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2
          (fun k : EuclideanSpace ℝ (Fin 2) ↦
            ((triangularC R₀ K a₀ *
                ((R₀ / a₀ - 1) * k 1 ^ 2 + (2 - R₀ / a₀) * k 0 ^ 2) / ‖k‖ ^ 2 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (((triangularC R₀ K a₀ / (2 * Real.pi)) *
        (2 * R₀ / a₀ - 3) * Real.cos (2 * θ) / R ^ 2 : ℝ) : ℂ)) := by
  have h := tendsto_2d_S_diag (triangularC R₀ K a₀ * (R₀ / a₀ - 1))
    (triangularC R₀ K a₀ * (2 - R₀ / a₀)) (Real.cos (2 * θ) / (2 * Real.pi * R ^ 2)) 1 0
    (regInvFourier_2d_kySq_div_normSq hR θ)
    (by simpa only [neg_div] using regInvFourier_2d_kxSq_div_normSq hR θ)
  rw [show (((triangularC R₀ K a₀ * (R₀ / a₀ - 1) - triangularC R₀ K a₀ * (2 - R₀ / a₀)) *
      (Real.cos (2 * θ) / (2 * Real.pi * R ^ 2)) : ℝ) : ℂ) =
      (((triangularC R₀ K a₀ / (2 * Real.pi)) *
        (2 * R₀ / a₀ - 3) * Real.cos (2 * θ) / R ^ 2 : ℝ) : ℂ) by congr 1; ring] at h
  refine h.congr (fun ε ↦ ?_)
  congr 1; ext k; push_cast; ring

/-- Exact 2D real-space particle-size stress Green's function `S_{yy}(r) = -S_{xx}(r)`
(Eq. 601). -/
theorem regInvFourier_2d_Syy_asympt (R₀ K a₀ : ℝ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2
          (fun k : EuclideanSpace ℝ (Fin 2) ↦
            ((triangularC R₀ K a₀ *
                ((R₀ / a₀ - 1) * k 0 ^ 2 + (2 - R₀ / a₀) * k 1 ^ 2) / ‖k‖ ^ 2 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 ((-((triangularC R₀ K a₀ / (2 * Real.pi)) *
        (2 * R₀ / a₀ - 3) * Real.cos (2 * θ) / R ^ 2) : ℝ) : ℂ)) := by
  have h := tendsto_2d_S_diag (triangularC R₀ K a₀ * (R₀ / a₀ - 1))
    (triangularC R₀ K a₀ * (2 - R₀ / a₀)) (-Real.cos (2 * θ) / (2 * Real.pi * R ^ 2)) 0 1
    (regInvFourier_2d_kxSq_div_normSq hR θ)
    (by simpa [neg_div] using regInvFourier_2d_kySq_div_normSq hR θ)
  rw [show (((triangularC R₀ K a₀ * (R₀ / a₀ - 1) - triangularC R₀ K a₀ * (2 - R₀ / a₀)) *
      (-Real.cos (2 * θ) / (2 * Real.pi * R ^ 2)) : ℝ) : ℂ) =
      ((-((triangularC R₀ K a₀ / (2 * Real.pi)) *
        (2 * R₀ / a₀ - 3) * Real.cos (2 * θ) / R ^ 2) : ℝ) : ℂ) by congr 1; ring] at h
  refine h.congr (fun ε ↦ ?_)
  congr 1; ext k; push_cast; ring

/-- Exact 2D real-space particle-size shear stress Green's function `S_{xy}(r)` (Eq. 602).
Carries `+1 / (2π)` overall normalization relative to Eq. (602). -/
theorem regInvFourier_2d_Sxy_asympt (R₀ K a₀ : ℝ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        regInvFourier 2
          (fun k : EuclideanSpace ℝ (Fin 2) ↦
            ((triangularC R₀ K a₀ * ((3 - 2 * R₀ / a₀) * (k 0 * k 1)) / ‖k‖ ^ 2 : ℝ) : ℂ))
          ε !₂[R * Real.cos θ, R * Real.sin θ])
      (𝓝[>] 0)
      (𝓝 (((triangularC R₀ K a₀ / (2 * Real.pi)) *
        (2 * R₀ / a₀ - 3) * Real.sin (2 * θ) / R ^ 2 : ℝ) : ℂ)) := by
  set c₃ : ℝ := triangularC R₀ K a₀ * (3 - 2 * R₀ / a₀)
  have hlim := (regInvFourier_2d_kxky_div_normSq hR θ).const_mul (c₃ : ℂ)
  have hprod : (c₃ : ℂ) * ((-Real.sin (2 * θ) / (2 * Real.pi * R ^ 2) : ℝ) : ℂ) =
      (((triangularC R₀ K a₀ / (2 * Real.pi)) *
        (2 * R₀ / a₀ - 3) * Real.sin (2 * θ) / R ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; dsimp only [c₃]; ring
  rw [hprod] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [← regInvFourier_const_mul]
  congr 1; ext k; dsimp only [c₃]; push_cast; ring

/-- Errata witness for Eqs. (601)–(602): at `(R₀ = 2, K = 1, a₀ = 1, R = 1)`, the true
regularized inverse Fourier limits of `S_{xx}(1, 0)` and `S_{xy}(cos(π/4), sin(π/4))` equal
`2 / π > 0`, whereas the literal formulas printed in Eqs. (601)–(602) evaluate to `-2 < 0`
(opposite overall sign and missing `1 / π` Fourier normalization). Since both Fourier kernels
are even, `regInvFourier_even_neg_phase` shows this discrepancy is independent of the
`exp(±i k · r)` convention. -/
theorem errata_2d_realspace_size_eq601_602 :
    let R₀ : ℝ := 2
    let K : ℝ := 1
    let a₀ : ℝ := 1
    let R : ℝ := 1
    let cxx := ((triangularC R₀ K a₀ / (2 * Real.pi)) *
      (2 * R₀ / a₀ - 3) * Real.cos (2 * 0) / R ^ 2 : ℝ)
    let paper601 := -(triangularC R₀ K a₀ / 2) * (2 * R₀ / a₀ - 3) * Real.cos (2 * 0) / R ^ 2
    let cxy := ((triangularC R₀ K a₀ / (2 * Real.pi)) *
      (2 * R₀ / a₀ - 3) * Real.sin (2 * (Real.pi / 4)) / R ^ 2 : ℝ)
    let paper602 := -(triangularC R₀ K a₀ / 2) *
      (2 * R₀ / a₀ - 3) * Real.sin (2 * (Real.pi / 4)) / R ^ 2
    Tendsto
        (fun ε : ℝ ↦
          regInvFourier 2
            (fun k : EuclideanSpace ℝ (Fin 2) ↦
              ((triangularC R₀ K a₀ *
                  ((R₀ / a₀ - 1) * k 1 ^ 2 + (2 - R₀ / a₀) * k 0 ^ 2) / ‖k‖ ^ 2 : ℝ) : ℂ))
            ε !₂[R * Real.cos 0, R * Real.sin 0])
        (𝓝[>] 0) (𝓝 (cxx : ℂ)) ∧
      cxx = 2 / Real.pi ∧ paper601 = -2 ∧ 0 < cxx ∧ paper601 < 0 ∧ cxx ≠ paper601 ∧
      Tendsto
        (fun ε : ℝ ↦
          regInvFourier 2
            (fun k : EuclideanSpace ℝ (Fin 2) ↦
              ((triangularC R₀ K a₀ * ((3 - 2 * R₀ / a₀) * (k 0 * k 1)) / ‖k‖ ^ 2 : ℝ) : ℂ))
            ε !₂[R * Real.cos (Real.pi / 4), R * Real.sin (Real.pi / 4)])
        (𝓝[>] 0) (𝓝 (cxy : ℂ)) ∧
      cxy = 2 / Real.pi ∧ paper602 = -2 ∧ 0 < cxy ∧ paper602 < 0 ∧ cxy ≠ paper602 := by
  dsimp only
  have hc211 : triangularC 2 1 1 = 4 := by
    simpa using triangularC_at_two_a0 (one_ne_zero : (1 : ℝ) ≠ 0) 1
  have hpos : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
  have hcxx : ((triangularC 2 1 1 / (2 * Real.pi)) *
      (2 * (2 : ℝ) / 1 - 3) * Real.cos (2 * 0) / (1 : ℝ) ^ 2) = 2 / Real.pi := by
    rw [hc211]; simp; ring
  have hp1 : -(triangularC 2 1 1 / 2) *
      (2 * (2 : ℝ) / 1 - 3) * Real.cos (2 * 0) / (1 : ℝ) ^ 2 = -2 := by
    rw [hc211]; simp; norm_num
  have hcxy : ((triangularC 2 1 1 / (2 * Real.pi)) *
      (2 * (2 : ℝ) / 1 - 3) * Real.sin (2 * (Real.pi / 4)) / (1 : ℝ) ^ 2) = 2 / Real.pi := by
    rw [hc211, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
  have hp2 : -(triangularC 2 1 1 / 2) *
      (2 * (2 : ℝ) / 1 - 3) * Real.sin (2 * (Real.pi / 4)) / (1 : ℝ) ^ 2 = -2 := by
    rw [hc211, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  refine ⟨regInvFourier_2d_Sxx_asympt 2 1 1 zero_lt_one 0, hcxx, hp1, by linarith, by linarith,
    by linarith, regInvFourier_2d_Sxy_asympt 2 1 1 zero_lt_one (Real.pi / 4), hcxy, hp2,
    by linarith, by linarith, by linarith⟩

end Papers.arxiv_2312_09555

end
