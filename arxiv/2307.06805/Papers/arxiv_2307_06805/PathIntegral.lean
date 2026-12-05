module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankar A. Deka, Sriram S. K. S. Narayanan, Umesh Vaidya,
"Path-Integral Formula for Computing Koopman Eigenfunctions",
arXiv:2307.06805, https://arxiv.org/abs/2307.06805.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_06805.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2307_06805.SharpDecay

/-!
# Path-Integral Formula and Convergence Theorems for Principal Koopman Eigenfunctions

This module formalizes the main path-integral theorems of Deka, Narayanan, and Vaidya
(arXiv:2307.06805, Section III-A) for computing the principal eigenfunctions of the Koopman
operator:

1. **Finite-horizon characteristics formula**
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_characteristics_formula`, Theorem 1): any `C¹`
   solution `h` of the first-order linear PDE `(Dh(x))(f(x)) - lam * h(x) + w(f_n(x)) = 0`
   satisfies `h(x) = exp(-lam * t) * h(s_t(x)) + ∫ τ in 0..t, exp(-lam * τ) * w(f_n(s_τ(x)))` for
   all `t ≥ 0` (with integrating factor `exp(-lam * τ)` inside the integral, matching the final line
   of the paper's proof of Theorem 1).
2. **Asymptotic vanishing of the boundary term**
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_exp_neg_mul_zero_of_isPurelyNonlinear`,
   Theorem 2): for a `C²` system with Hurwitz-stable linearization `A` whose eigenvalues have
   maximal real part `lam_max.re < 0`, if `-lam.re + 2 * lam_max.re < 0` and `h` is `C²` and purely
   nonlinear (`h 0 = 0` and `Dh(0) = 0`), then `lim_{t → ∞} exp(-lam * t) * h(s_t(x)) = 0` for
   every `x` in the domain of attraction `𝒟`.
3. **Forward path-integral formula for stable equilibria**
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.integrableOn_forwardPathIntegrand`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasFDerivAt_forwardPathIntegral_zero`,
   `KoopmanPathIntegral.isKoopmanEigenfunction_forwardPathIntegral_of_hurwitz`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_forwardPathIntegral_of_hurwitz`, Theorem 3):
   under the hypotheses of Theorem 2, the improper path integral
   `∫ t in Ici 0, exp(-lam * t) * w(f_n(s_t(x)))` is Bochner-integrable on `[0, ∞)` for every
   `x ∈ 𝒟`, the resulting function `forwardPathIntegral f A s lam w` vanishes at `0` with Fréchet
   derivative `w` at `0`, satisfies semigroup flow-equivariance on `𝒟` with eigenvalue `lam`, and
   agrees on `𝒟` with every `C²` purely nonlinear principal eigenfunction `w + h`.
4. **Backward path-integral formula for anti-stable equilibria**
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.integrableOn_backwardPathIntegrand`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasFDerivAt_backwardPathIntegral_zero`,
   `KoopmanPathIntegral.isKoopmanEigenfunction_backwardPathIntegral_of_antiStable`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_backwardPathIntegral_of_antiStable`,
   Corollary 1): by time reversal, when `A` is anti-stable with minimal-real-part eigenvalue
   `lam_min` satisfying `lam.re - 2 * lam_min.re < 0`, the backward path integral
   `w(x) - ∫ t in Ici 0, exp(lam * t) * w(f_n(s_{-t}(x)))` is Bochner-integrable, vanishes at `0`
   with Fréchet derivative `w` at `0`, satisfies two-sided flow-equivariance on `𝒟̄`, and agrees
   with any `C²` purely nonlinear principal eigenfunction `w + h`.
5. **Path-integral formula at saddle equilibria**
   (`Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_forwardPathIntegral_of_eventuallyBounded`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_forwardPathIntegral_of_saddle`, Theorem 4):
   when `lam.re > 0` and `h(s_t(x))` is eventually bounded on `X₁ ⊆ X`, `φ(x)` equals
   `w(x) + ∫ t in Ici 0, exp(-lam * t) * w(f_n(s_t(x)))`.

## Main declarations

- `Papers.arxiv_2307_06805.KoopmanPathIntegral.forwardPathIntegrand`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.forwardPathIntegral`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.backwardPathIntegrand`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.backwardPathIntegral`.
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_characteristics_formula` (Theorem 1).
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_exp_neg_mul_zero_of_isPurelyNonlinear`
  (Theorem 2).
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.integrableOn_forwardPathIntegrand`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasFDerivAt_forwardPathIntegral_zero`,
  `KoopmanPathIntegral.isKoopmanEigenfunction_forwardPathIntegral_of_hurwitz`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_forwardPathIntegral_of_hurwitz` (Theorem 3).
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.integrableOn_backwardPathIntegrand`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasFDerivAt_backwardPathIntegral_zero`,
  `KoopmanPathIntegral.isKoopmanEigenfunction_backwardPathIntegral_of_antiStable`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_backwardPathIntegral_of_antiStable` (Corollary 1).
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_forwardPathIntegral_of_eventuallyBounded`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_forwardPathIntegral_of_saddle` (Theorem 4).

## Source correspondence

Corresponds to Section III-A of Deka, Narayanan, and Vaidya (arXiv:2307.06805v1):
- Theorem 1 (Equation (10)):
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_characteristics_formula`.
- Theorem 2 (Equations (12)–(13)):
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_exp_neg_mul_zero_of_isPurelyNonlinear`.
- Theorem 3 (Equation (15)):
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.integrableOn_forwardPathIntegrand`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasFDerivAt_forwardPathIntegral_zero`,
  `KoopmanPathIntegral.isKoopmanEigenfunction_forwardPathIntegral_of_hurwitz`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_forwardPathIntegral_of_hurwitz`.
- Corollary 1 (Equations (16)–(17)):
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.integrableOn_backwardPathIntegrand`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasFDerivAt_backwardPathIntegral_zero`,
  `KoopmanPathIntegral.isKoopmanEigenfunction_backwardPathIntegral_of_antiStable`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_backwardPathIntegral_of_antiStable`.
- Theorem 4 (Equations (18)–(19)):
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_forwardPathIntegral_of_eventuallyBounded`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_forwardPathIntegral_of_saddle`.
See `README.md#formalization-notes` and `Papers/arxiv_2307_06805/Counterexamples.lean` for
documentation and counterexamples of the statement repairs relative to the preprint.
-/

@[expose] public section

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped ContDiff

namespace Papers.arxiv_2307_06805.KoopmanPathIntegral

/-! ### 1. Path-Integral Definitions -/

section PathIntegralDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The forward path-integral integrand
`τ ↦ exp(-lam * τ) * w(f_n(s_τ(x)))` for the nonlinear part of a principal Koopman eigenfunction. -/
noncomputable def forwardPathIntegrand (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) (τ : ℝ) : ℂ :=
  Complex.exp (-lam * (τ : ℂ)) * w (nonlinearPart f A (s τ x))

/-- Definitional expansion of `KoopmanPathIntegral.forwardPathIntegrand`. -/
lemma forwardPathIntegrand_def (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) (τ : ℝ) :
    forwardPathIntegrand f A s lam w x τ =
      Complex.exp (-lam * (τ : ℂ)) * w (nonlinearPart f A (s τ x)) := rfl

/-- Pointwise evaluation of `KoopmanPathIntegral.forwardPathIntegrand`. -/
@[simp, grind =]
lemma forwardPathIntegrand_apply (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) (τ : ℝ) :
    forwardPathIntegrand f A s lam w x τ =
      Complex.exp (-lam * (τ : ℂ)) * w (nonlinearPart f A (s τ x)) := rfl

/-- The forward path-integral representation
`φ_λ(x) = w(x) + ∫ t in Ici 0, exp(-lam * t) * w(f_n(s_t(x)))`. -/
noncomputable def forwardPathIntegral (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) : ℂ :=
  w x + ∫ t in Ici (0 : ℝ), forwardPathIntegrand f A s lam w x t

/-- Definitional expansion of `KoopmanPathIntegral.forwardPathIntegral`. -/
lemma forwardPathIntegral_def (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) :
    forwardPathIntegral f A s lam w x =
      w x + ∫ t in Ici (0 : ℝ), forwardPathIntegrand f A s lam w x t := rfl

/-- The backward path-integral integrand
`τ ↦ exp(lam * τ) * w(f_n(s_{-τ}(x)))` for anti-stable systems. -/
noncomputable def backwardPathIntegrand (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) (τ : ℝ) : ℂ :=
  Complex.exp (lam * (τ : ℂ)) * w (nonlinearPart f A (s (-τ) x))

/-- Definitional expansion of `KoopmanPathIntegral.backwardPathIntegrand`. -/
lemma backwardPathIntegrand_def (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) (τ : ℝ) :
    backwardPathIntegrand f A s lam w x τ =
      Complex.exp (lam * (τ : ℂ)) * w (nonlinearPart f A (s (-τ) x)) := rfl

/-- Pointwise evaluation of `KoopmanPathIntegral.backwardPathIntegrand`. -/
@[simp, grind =]
lemma backwardPathIntegrand_apply (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) (τ : ℝ) :
    backwardPathIntegrand f A s lam w x τ =
      Complex.exp (lam * (τ : ℂ)) * w (nonlinearPart f A (s (-τ) x)) := rfl

/-- Under time reversal `(f, A, s, lam) ↦ (-f, -A, s_{-t}, -lam)`, the forward path integrand is
the negation of the backward path integrand. -/
lemma forwardPathIntegrand_reverse (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) (τ : ℝ) :
    forwardPathIntegrand (-f) (-A) (fun t y ↦ s (-t) y) (-lam) w x τ =
      -(backwardPathIntegrand f A s lam w x τ) := by
  have hnl : nonlinearPart (-f) (-A) (s (-τ) x) = -(nonlinearPart f A (s (-τ) x)) := by
    simp only [nonlinearPart_apply, Pi.neg_apply, neg_apply]; abel
  simp only [forwardPathIntegrand_apply, backwardPathIntegrand_apply, hnl, map_neg, neg_neg,
    mul_neg]

/-- The backward path-integral representation
`φ_λ(x) = w(x) - ∫ t in Ici 0, exp(lam * t) * w(f_n(s_{-t}(x)))` for anti-stable equilibria. -/
noncomputable def backwardPathIntegral (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) : ℂ :=
  w x - ∫ t in Ici (0 : ℝ), backwardPathIntegrand f A s lam w x t

/-- Definitional expansion of `KoopmanPathIntegral.backwardPathIntegral`. -/
lemma backwardPathIntegral_def (f : E → E) (A : E →L[ℝ] E) (s : ℝ → E → E) (lam : ℂ)
    (w : E →L[ℝ] ℂ) (x : E) :
    backwardPathIntegral f A s lam w x =
      w x - ∫ t in Ici (0 : ℝ), backwardPathIntegrand f A s lam w x t := rfl

/-- Exact identification of `backwardPathIntegral` with `forwardPathIntegral` of the time-reversed
system `(-f, -A, s_{-t}, -lam)`. -/
theorem backwardPathIntegral_eq_forwardPathIntegral_reverse (f : E → E) (A : E →L[ℝ] E)
    (s : ℝ → E → E) (lam : ℂ) (w : E →L[ℝ] ℂ) (x : E) :
    backwardPathIntegral f A s lam w x =
      forwardPathIntegral (-f) (-A) (fun t y ↦ s (-t) y) (-lam) w x := by
  simp only [backwardPathIntegral_def, forwardPathIntegral_def, forwardPathIntegrand_reverse,
    integral_neg, sub_eq_add_neg]

end PathIntegralDefs

/-! ### 2. Method of Characteristics Solution Formula -/

section Theorem1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isPrincipalPDE_of_genEigenfunction {f : E → E} {X : Set E} (hX : IsOpen X)
    {A : E →L[ℝ] E} {lam : ℂ} {w : E →L[ℝ] ℂ} (hw : IsLeftEigenvector A lam w)
    {h : E → ℂ} (hh : ContDiffOn ℝ 1 h X)
    (hφ : IsKoopmanGenEigenfunction f X lam (fun x ↦ w x + h x)) :
    IsPrincipalPDE f X A lam w h := by
  intro y hy
  have hgen_y := hφ.2 y hy
  have hh_diff : DifferentiableAt ℝ h y :=
    (hh.differentiableOn one_ne_zero).differentiableAt (hX.mem_nhds hy)
  have hfd : fderiv ℝ (fun z ↦ w z + h z) y = w + fderiv ℝ h y :=
    (w.hasFDerivAt.add hh_diff.hasFDerivAt).fderiv
  rw [koopmanGenerator_apply, hfd, add_apply] at hgen_y
  have hnl : w (nonlinearPart f A y) = w (f y) - lam * w y := by
    rw [nonlinearPart_apply, map_sub, hw y]
  rw [hnl]
  linear_combination hgen_y

private lemma hasDerivAt_cexp_neg_mul (lam : ℂ) (τ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (-lam * (u : ℂ)))
      (-lam * Complex.exp (-lam * (τ : ℂ))) τ := by
  have h0 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun u : ℝ ↦ -lam * (u : ℂ)) (-lam) τ := by
    simpa only [mul_one] using h0.const_mul (-lam)
  simpa only [mul_comm (Complex.exp (-lam * (τ : ℂ))) (-lam)] using h1.cexp

/-- **Method-of-characteristics formula for the principal eigenfunction PDE**:
let `s` be a forward flow of `x' = f(x)` on an open set `X` with `f` continuous on `X`, and let
`h : E → ℂ` be a `C¹` solution on `X` of the first-order linear PDE
`(Dh(x))(f(x)) - lam * h(x) + w(f_n(x)) = 0`. Then for every `x ∈ X` and `t ≥ 0`,
`h(x) = exp(-lam * t) * h(s_t(x)) + ∫ τ in 0..t, exp(-lam * τ) * w(f_n(s_τ(x)))`. -/
theorem eq_characteristics_formula {f : E → E} {X : Set E} (hX : IsOpen X)
    (hf_cont : ContinuousOn f X) {A : E →L[ℝ] E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {lam : ℂ} {w : E →L[ℝ] ℂ} {h : E → ℂ}
    (hh : ContDiffOn ℝ 1 h X) (hpde : IsPrincipalPDE f X A lam w h) {x : E} (hx : x ∈ X)
    {t : ℝ} (ht : 0 ≤ t) :
    h x = Complex.exp (-lam * (t : ℂ)) * h (s t x) +
      ∫ τ in (0 : ℝ)..t, forwardPathIntegrand f A s lam w x τ := by
  let g : ℝ → ℂ := fun τ ↦ Complex.exp (-lam * (τ : ℂ)) * h (s τ x)
  have hg_deriv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt g (-forwardPathIntegrand f A s lam w x τ) (Ici 0) τ := by
    intro τ hτ
    have hst : s τ x ∈ X := hs.mapsTo hx hτ
    have hh_diff : DifferentiableAt ℝ h (s τ x) :=
      (hh.differentiableOn one_ne_zero).differentiableAt (hX.mem_nhds hst)
    have hhs : HasDerivWithinAt (fun u ↦ h (s u x)) (fderiv ℝ h (s τ x) (f (s τ x))) (Ici 0) τ :=
      hh_diff.hasFDerivAt.comp_hasDerivWithinAt τ (hs.hasDerivWithinAt hx hτ)
    have hexp : HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (-lam * (u : ℂ)))
        (-lam * Complex.exp (-lam * (τ : ℂ))) (Ici 0) τ :=
      (hasDerivAt_cexp_neg_mul lam τ).hasDerivWithinAt
    refine (hexp.mul hhs).congr_deriv ?_
    have hp := hpde (s τ x) hst
    simp only [forwardPathIntegrand_apply]
    linear_combination Complex.exp (-lam * (τ : ℂ)) * hp
  have hint_neg : IntervalIntegrable (fun τ ↦ -forwardPathIntegrand f A s lam w x τ)
      volume 0 t := by
    have hcont : ContinuousOn (fun τ ↦ -forwardPathIntegrand f A s lam w x τ) (Icc 0 t) := by
      have hexp_c : Continuous (fun τ : ℝ ↦ Complex.exp (-lam * (τ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hnl_c : ContinuousOn (fun τ ↦ w (nonlinearPart f A (s τ x))) (Icc 0 t) := by
        have horb : ContinuousOn (fun τ ↦ s τ x) (Icc 0 t) :=
          (hs.continuousOn_orbit hx).mono Icc_subset_Ici_self
        have hnl_X : ContinuousOn (nonlinearPart f A) X :=
          hf_cont.sub A.continuous.continuousOn
        exact w.continuous.comp_continuousOn
          (hnl_X.comp horb fun τ hτ ↦ hs.mapsTo hx hτ.1)
      exact (hexp_c.continuousOn.mul hnl_c).neg
    exact hcont.intervalIntegrable_of_Icc ht
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (hh.continuousOn.comp ((hs.continuousOn_orbit hx).mono Icc_subset_Ici_self)
        fun τ hτ ↦ hs.mapsTo hx hτ.1)
  have hftc : ∫ τ in (0 : ℝ)..t, -forwardPathIntegrand f A s lam w x τ = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont
      (fun τ hτ ↦ (hg_deriv τ hτ.1.le).mono fun u (hu : τ < u) ↦ le_of_lt (hτ.1.trans hu))
      hint_neg
  rw [intervalIntegral.integral_neg] at hftc
  have hg0 : g 0 = h x := by simp [g, hs.map_zero hx]
  have hgt : g t = Complex.exp (-lam * (t : ℂ)) * h (s t x) := rfl
  rw [hg0, hgt] at hftc
  linear_combination hftc

/-- Passing from the finite-horizon characteristics identity to the improper path integral on
`[0, ∞)` whenever `lim_{t → ∞} exp(-lam * t) * h(s_t(x)) = 0` and the integrand is integrable on
`[0, ∞)`. -/
theorem eq_integral_Ici_of_characteristics {f : E → E} {X : Set E} (hX : IsOpen X)
    (hf_cont : ContinuousOn f X) {A : E →L[ℝ] E} {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {lam : ℂ} {w : E →L[ℝ] ℂ} {h : E → ℂ}
    (hh : ContDiffOn ℝ 1 h X) (hpde : IsPrincipalPDE f X A lam w h) {x : E} (hx : x ∈ X)
    (hlim : Tendsto (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) * h (s t x)) atTop (𝓝 0))
    (hint : IntegrableOn (forwardPathIntegrand f A s lam w x) (Ici 0) volume) :
    h x = ∫ τ in Ici (0 : ℝ), forwardPathIntegrand f A s lam w x τ := by
  have hint_Ioi : IntegrableOn (forwardPathIntegrand f A s lam w x) (Ioi 0) volume :=
    hint.mono_set Ioi_subset_Ici_self
  have htend_int : Tendsto (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, forwardPathIntegrand f A s lam w x τ)
      atTop (𝓝 (∫ τ in Ioi (0 : ℝ), forwardPathIntegrand f A s lam w x τ)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
  have htend_sum : Tendsto
      (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) * h (s t x) +
        ∫ τ in (0 : ℝ)..t, forwardPathIntegrand f A s lam w x τ)
      atTop (𝓝 (0 + ∫ τ in Ioi (0 : ℝ), forwardPathIntegrand f A s lam w x τ)) :=
    hlim.add htend_int
  have htend_const : Tendsto
      (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) * h (s t x) +
        ∫ τ in (0 : ℝ)..t, forwardPathIntegrand f A s lam w x τ)
      atTop (𝓝 (h x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact eq_characteristics_formula hX hf_cont hs hh hpde hx ht
  have heq := tendsto_nhds_unique htend_const htend_sum
  rw [zero_add] at heq
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact heq

end Theorem1

/-! ### 3. Hurwitz Asymptotic Vanishing and Forward Path Integral -/

section Theorem2And3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spectral-gap decay rate selection: under Hurwitz stability of `A`, maximal-real-part
eigenvalue `lam_max`, and `-lam.re + 2 * lam_max.re < 0`, we have `lam_max.re < 0` and there
exists a decay rate `γ ∈ (lam_max.re, 0)` satisfying `-lam.re + 2 * γ < 0`. -/
private lemma exists_hurwitz_gap_decay_rate {A : E →L[ℝ] E} (hA_hurwitz : A.IsHurwitzStable)
    {lam_max lam : ℂ} (hmax : IsMaxRealPartEigenvalue A lam_max)
    (hgap : -lam.re + 2 * lam_max.re < 0) :
    lam_max.re < 0 ∧ ∃ γ : ℝ, lam_max.re < γ ∧ γ < 0 ∧ -lam.re + 2 * γ < 0 := by
  have hμ_neg : lam_max.re < 0 :=
    ContinuousLinearMap.isHurwitzStable_iff.mp hA_hurwitz lam_max hmax.1
  let δ_gap : ℝ := -(-lam.re + 2 * lam_max.re)
  have hδ_gap : 0 < δ_gap := neg_pos.mpr hgap
  refine ⟨hμ_neg, lam_max.re + min (δ_gap / 4) (-lam_max.re / 2), ?_, ?_, ?_⟩
  · have : 0 < min (δ_gap / 4) (-lam_max.re / 2) := lt_min (by positivity) (by linarith)
    linarith
  · have hle : min (δ_gap / 4) (-lam_max.re / 2) ≤ -lam_max.re / 2 := min_le_right _ _
    linarith
  · have hle : min (δ_gap / 4) (-lam_max.re / 2) ≤ δ_gap / 4 := min_le_left _ _
    dsimp [δ_gap] at hle ⊢
    linarith

/-- Local quadratic bound for `y ↦ w (nonlinearPart f A y)` near the origin. -/
private lemma exists_quadratic_bound_w_nonlinearPart {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (w : E →L[ℝ] ℂ) :
    ContDiffOn ℝ 2 (fun y ↦ w (nonlinearPart f A y)) X ∧
      ∃ ε > (0 : ℝ), ∃ c_w > (0 : ℝ), closedBall (0 : E) ε ⊆ X ∧
        ∀ y : E, ‖y‖ ≤ ε → ‖w (nonlinearPart f A y)‖ ≤ c_w * ‖y‖ ^ 2 := by
  have hwnl_c2 : ContDiffOn ℝ 2 (fun y ↦ w (nonlinearPart f A y)) X :=
    w.contDiff.comp_contDiffOn (contDiffOn_nonlinearPart A hf)
  have hwnl_0 : w (nonlinearPart f A 0) = 0 := by simp [hf0]
  have hwnl_fd0 : HasFDerivAt (fun y ↦ w (nonlinearPart f A y)) (0 : E →L[ℝ] ℂ) 0 := by
    have hcomp := w.hasFDerivAt.comp (0 : E) (hasFDerivAt_nonlinearPart_zero hfA)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using hcomp
  exact ⟨hwnl_c2, exists_norm_le_const_mul_norm_sq_of_contDiffOn hX h0X hwnl_c2 hwnl_0 hwnl_fd0⟩

/-- **Asymptotic vanishing of `e^{-λ t} h_λ(s_t(x))` on the domain of attraction**:
let `x' = f(x)` be a `C²` system on an open neighborhood `X` of `0` with `f 0 = 0`,
`HasFDerivAt f A 0`, and `A` Hurwitz stable with maximal-real-part eigenvalue `lam_max`. If
`-lam.re + 2 * lam_max.re < 0` and `h : E → ℂ` is `C²` on `X` and purely nonlinear (`h 0 = 0` and
`HasFDerivAt h (0 : E →L[ℝ] ℂ) 0`), then `lim_{t → ∞} exp(-lam * t) * h(s_t(x)) = 0` for every
`x` in the domain of attraction `𝒟`. -/
theorem tendsto_exp_neg_mul_zero_of_isPurelyNonlinear {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (hA_hurwitz : A.IsHurwitzStable) {lam_max : ℂ}
    (hmax : IsMaxRealPartEigenvalue A lam_max) {lam : ℂ}
    (hgap : -lam.re + 2 * lam_max.re < 0) {s : ℝ → E → E} (hs : IsForwardFlowOf f X s)
    {h : E → ℂ} (hh : ContDiffOn ℝ 2 h X) (hh_nl : IsPurelyNonlinear h)
    {x : E} (hx : x ∈ domainOfAttraction s X) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) * h (s t x)) atTop (𝓝 0) := by
  obtain ⟨hμ_neg, γ, hμγ, _, h2γ⟩ := exists_hurwitz_gap_decay_rate hA_hurwitz hmax hgap
  obtain ⟨C₁, hC₁, hdec⟩ := exists_exp_decay_on_domainOfAttraction hX h0X hf.continuousOn hf0 hfA
    hmax.2 hμ_neg hs hx hμγ
  obtain ⟨ε, hε, c_h, hc_h, _, hquad⟩ :=
    exists_norm_le_const_mul_norm_sq_of_contDiffOn hX h0X hh hh_nl.1 hh_nl.2
  have hev_ball : ∀ᶠ t : ℝ in atTop, ‖s t x‖ ≤ ε := by
    have hnorm : Tendsto (fun t ↦ ‖s t x‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hx.2.norm
    exact (hnorm.eventually (Iio_mem_nhds hε)).mono fun _ ht ↦ ht.le
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (g := fun t : ℝ ↦ (c_h * C₁ ^ 2) * Real.exp ((-lam.re + 2 * γ) * t))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ), hev_ball] with t ht hst_ε
    rw [norm_mul, Complex.norm_exp]
    have hre : (-lam * (t : ℂ)).re = -lam.re * t := by simp
    rw [hre]
    have hh_le : ‖h (s t x)‖ ≤ c_h * (C₁ * Real.exp (γ * t)) ^ 2 :=
      (hquad (s t x) hst_ε).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdec t ht) 2) hc_h.le)
    calc Real.exp (-lam.re * t) * ‖h (s t x)‖
        ≤ Real.exp (-lam.re * t) * (c_h * (C₁ * Real.exp (γ * t)) ^ 2) :=
          mul_le_mul_of_nonneg_left hh_le (Real.exp_nonneg _)
      _ = (c_h * C₁ ^ 2) * (Real.exp (-lam.re * t) * Real.exp (γ * t) ^ 2) := by ring
      _ = (c_h * C₁ ^ 2) * Real.exp ((-lam.re + 2 * γ) * t) := by
          have hexp_eq : Real.exp (-lam.re * t) * Real.exp (γ * t) ^ 2 =
              Real.exp ((-lam.re + 2 * γ) * t) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          rw [hexp_eq]
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((-lam.re + 2 * γ) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h2γ)
    simpa only [mul_zero] using hexp.const_mul (c_h * C₁ ^ 2)

/-- **Bochner integrability of the forward path-integral integrand** on `[0, ∞)` under the
eigenvalue gap condition `-lam.re + 2 * lam_max.re < 0` for every `x` in the domain of attraction
`𝒟`. -/
theorem integrableOn_forwardPathIntegrand {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (hA_hurwitz : A.IsHurwitzStable) {lam_max : ℂ}
    (hmax : IsMaxRealPartEigenvalue A lam_max) {lam : ℂ}
    (hgap : -lam.re + 2 * lam_max.re < 0) (w : E →L[ℝ] ℂ) {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) {x : E} (hx : x ∈ domainOfAttraction s X) :
    IntegrableOn (forwardPathIntegrand f A s lam w x) (Ici 0) volume := by
  obtain ⟨hμ_neg, γ, hμγ, _, h2γ⟩ := exists_hurwitz_gap_decay_rate hA_hurwitz hmax hgap
  obtain ⟨C₁, hC₁, hdec⟩ := exists_exp_decay_on_domainOfAttraction hX h0X hf.continuousOn hf0 hfA
    hmax.2 hμ_neg hs hx hμγ
  obtain ⟨hwnl_c2, ε, hε, c_w, hc_w, _, hquad⟩ :=
    exists_quadratic_bound_w_nonlinearPart hX h0X hf hf0 hfA w
  have hev_ball : ∀ᶠ t : ℝ in atTop, ‖s t x‖ ≤ ε := by
    have hnorm : Tendsto (fun t ↦ ‖s t x‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hx.2.norm
    exact (hnorm.eventually (Iio_mem_nhds hε)).mono fun _ ht ↦ ht.le
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_ball
  let T : ℝ := max 0 T₀
  have hT0 : 0 ≤ T := le_max_left _ _
  have hcont_Ici : ContinuousOn (forwardPathIntegrand f A s lam w x) (Ici 0) := by
    have hexp_c : Continuous (fun τ : ℝ ↦ Complex.exp (-lam * (τ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hnl_c : ContinuousOn (fun τ ↦ w (nonlinearPart f A (s τ x))) (Ici 0) :=
      hwnl_c2.continuousOn.comp (hs.continuousOn_orbit hx.1) fun τ hτ ↦ hs.mapsTo hx.1 hτ
    exact hexp_c.continuousOn.mul hnl_c
  have hint_left : IntegrableOn (forwardPathIntegrand f A s lam w x) (Icc 0 T) volume :=
    (hcont_Ici.mono Icc_subset_Ici_self).integrableOn_Icc
  have hint_right : IntegrableOn (forwardPathIntegrand f A s lam w x) (Ici T) volume := by
    have hdom_int : IntegrableOn
        (fun t : ℝ ↦ (c_w * C₁ ^ 2) * Real.exp ((-lam.re + 2 * γ) * t)) (Ici T) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact ((exp_neg_integrableOn_Ioi T (neg_pos.mpr h2γ)).congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi).const_mul (c_w * C₁ ^ 2)
    refine hdom_int.mono' ((hcont_Ici.mono (Ici_subset_Ici.mpr hT0)).aestronglyMeasurable
      measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : T ≤ t)
    have ht0 : 0 ≤ t := hT0.trans ht
    have hst_ε : ‖s t x‖ ≤ ε := hT₀ t ((le_max_right 0 T₀).trans ht)
    rw [forwardPathIntegrand_apply, norm_mul, Complex.norm_exp]
    have hre : (-lam * (t : ℂ)).re = -lam.re * t := by simp
    rw [hre]
    have hw_le : ‖w (nonlinearPart f A (s t x))‖ ≤ c_w * (C₁ * Real.exp (γ * t)) ^ 2 :=
      (hquad (s t x) hst_ε).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdec t ht0) 2) hc_w.le)
    calc Real.exp (-lam.re * t) * ‖w (nonlinearPart f A (s t x))‖
        ≤ Real.exp (-lam.re * t) * (c_w * (C₁ * Real.exp (γ * t)) ^ 2) :=
          mul_le_mul_of_nonneg_left hw_le (Real.exp_nonneg _)
      _ = (c_w * C₁ ^ 2) * (Real.exp (-lam.re * t) * Real.exp (γ * t) ^ 2) := by ring
      _ = (c_w * C₁ ^ 2) * Real.exp ((-lam.re + 2 * γ) * t) := by
          have hexp_eq : Real.exp (-lam.re * t) * Real.exp (γ * t) ^ 2 =
              Real.exp ((-lam.re + 2 * γ) * t) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          rw [hexp_eq]
  have hunion : Ici (0 : ℝ) = Icc 0 T ∪ Ici T := (Icc_union_Ici_eq_Ici hT0).symm
  rw [hunion]
  exact hint_left.union hint_right

/-- **Principal linear part at the origin**: under the Hurwitz and spectral-gap hypotheses
`-lam.re + 2 * lam_max.re < 0`, the forward path integral vanishes at `0` and has Fréchet
derivative `w` at `0` (so its nonlinear integral term is purely nonlinear at `0`, and the
constructed eigenfunction is nontrivial whenever `w ≠ 0`). -/
theorem hasFDerivAt_forwardPathIntegral_zero {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (hA_hurwitz : A.IsHurwitzStable) {lam_max : ℂ}
    (hmax : IsMaxRealPartEigenvalue A lam_max) {lam : ℂ}
    (hgap : -lam.re + 2 * lam_max.re < 0) (w : E →L[ℝ] ℂ) {s : ℝ → E → E}
    (hs : IsForwardFlowOf f X s) :
    forwardPathIntegral f A s lam w 0 = 0 ∧
      HasFDerivAt (forwardPathIntegral f A s lam w) w 0 := by
  obtain ⟨hμ_neg, γ, hμγ, hγ_neg, h2γ⟩ := exists_hurwitz_gap_decay_rate hA_hurwitz hmax hgap
  obtain ⟨δ, hδ, C, hC, hlocal⟩ := exists_ball_sharpExpDecay_of_hasFDerivAt hX h0X
    hf.continuousOn hf0 hfA hmax.2 hμ_neg hμγ
  obtain ⟨hwnl_c2, ε, hε, c_w, hc_w, hball_X, hquad⟩ :=
    exists_quadratic_bound_w_nonlinearPart hX h0X hf hf0 hfA w
  let r : ℝ := min δ (min ε (ε / C))
  have hr : 0 < r := lt_min hδ (lt_min hε (div_pos hε hC))
  have hs_dec_ball : ∀ x : E, ‖x‖ < r →
      x ∈ X ∧ ∀ t ≥ (0 : ℝ), ‖s t x‖ ≤ C * Real.exp (γ * t) * ‖x‖ := by
    intro x hxr
    have hx_ε : ‖x‖ ≤ ε := hxr.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hx_X : x ∈ X := hball_X (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx_ε)
    have hx_δ : ‖s 0 x‖ < δ := by
      rw [hs.map_zero hx_X]; exact hxr.trans_le (min_le_left _ _)
    have hdec := hlocal (fun t ↦ s t x) (hs.continuousOn_orbit hx_X)
      (fun t ht ↦ hs.hasDerivWithinAt hx_X ht) hx_δ
    refine ⟨hx_X, fun t ht ↦ ?_⟩
    simpa only [hs.map_zero hx_X] using hdec t ht
  have hfpi0 : forwardPathIntegral f A s lam w 0 = 0 := by
    have h0dec := (hs_dec_ball 0 (by simpa only [norm_zero] using hr)).2
    have hzero_int : ∫ t in Ici (0 : ℝ), forwardPathIntegrand f A s lam w 0 t = 0 := by
      have hcongr : ∫ t in Ici (0 : ℝ), forwardPathIntegrand f A s lam w 0 t =
          ∫ _ in Ici (0 : ℝ), (0 : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
        have hst0 : s t 0 = 0 := by
          have hle := h0dec t ht
          rw [norm_zero, mul_zero] at hle
          exact norm_le_zero_iff.mp hle
        simp only [forwardPathIntegrand_apply, hst0, nonlinearPart_apply, hf0, map_zero,
          sub_self, mul_zero]
      rw [hcongr, integral_zero]
    rw [forwardPathIntegral_def, map_zero, hzero_int, add_zero]
  refine ⟨hfpi0, ?_⟩
  let a : ℝ := -(-lam.re + 2 * γ)
  have ha : 0 < a := neg_pos.mpr h2γ
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact exp_neg_integrableOn_Ioi 0 ha
  let I_exp : ℝ := ∫ t in Ici (0 : ℝ), Real.exp (-a * t)
  have hI_nonneg : 0 ≤ I_exp := integral_nonneg fun _ ↦ Real.exp_nonneg _
  let K_c : ℝ := c_w * C ^ 2 * I_exp
  have hK_c : 0 ≤ K_c := mul_nonneg (mul_nonneg hc_w.le (sq_nonneg C)) hI_nonneg
  have hbound_ball : ∀ x : E, ‖x‖ < r →
      ‖∫ t in Ici (0 : ℝ), forwardPathIntegrand f A s lam w x t‖ ≤ K_c * ‖x‖ ^ 2 := by
    intro x hxr
    obtain ⟨hx_X, hdec⟩ := hs_dec_ball x hxr
    have hcont_x : ContinuousOn (forwardPathIntegrand f A s lam w x) (Ici 0) := by
      have hexp_c : Continuous (fun τ : ℝ ↦ Complex.exp (-lam * (τ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hnl_c : ContinuousOn (fun τ ↦ w (nonlinearPart f A (s τ x))) (Ici 0) :=
        hwnl_c2.continuousOn.comp (hs.continuousOn_orbit hx_X) fun τ hτ ↦ hs.mapsTo hx_X hτ
      exact hexp_c.continuousOn.mul hnl_c
    have hbound : ∀ t ∈ Ici (0 : ℝ),
        ‖forwardPathIntegrand f A s lam w x t‖ ≤
          (c_w * C ^ 2 * ‖x‖ ^ 2) * Real.exp (-a * t) := by
      intro t (ht : 0 ≤ t)
      have hst_ε : ‖s t x‖ ≤ ε := by
        calc ‖s t x‖ ≤ C * Real.exp (γ * t) * ‖x‖ := hdec t ht
          _ ≤ C * 1 * ‖x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hγ_neg.le ht)) hC.le)
                (norm_nonneg x)
          _ = C * ‖x‖ := by rw [mul_one]
          _ ≤ C * (ε / C) :=
              mul_le_mul_of_nonneg_left
                (hxr.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hC.le
          _ = ε := mul_div_cancel₀ ε hC.ne'
      rw [forwardPathIntegrand_apply, norm_mul, Complex.norm_exp]
      have hre : (-lam * (t : ℂ)).re = -lam.re * t := by simp
      rw [hre]
      have hw_le : ‖w (nonlinearPart f A (s t x))‖ ≤ c_w * (C * Real.exp (γ * t) * ‖x‖) ^ 2 :=
        (hquad (s t x) hst_ε).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdec t ht) 2) hc_w.le)
      calc Real.exp (-lam.re * t) * ‖w (nonlinearPart f A (s t x))‖
          ≤ Real.exp (-lam.re * t) * (c_w * (C * Real.exp (γ * t) * ‖x‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hw_le (Real.exp_nonneg _)
        _ = (c_w * C ^ 2 * ‖x‖ ^ 2) * (Real.exp (-lam.re * t) * Real.exp (γ * t) ^ 2) := by ring
        _ = (c_w * C ^ 2 * ‖x‖ ^ 2) * Real.exp (-a * t) := by
            have hexp_eq : Real.exp (-lam.re * t) * Real.exp (γ * t) ^ 2 = Real.exp (-a * t) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [a]; ring
            rw [hexp_eq]
    have hint_x : IntegrableOn (forwardPathIntegrand f A s lam w x) (Ici 0) volume :=
      (hint_exp.const_mul (c_w * C ^ 2 * ‖x‖ ^ 2)).mono'
        (hcont_x.aestronglyMeasurable measurableSet_Ici)
        (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht; exact hbound t ht)
    calc ‖∫ t in Ici (0 : ℝ), forwardPathIntegrand f A s lam w x t‖
        ≤ ∫ t in Ici (0 : ℝ), ‖forwardPathIntegrand f A s lam w x t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ici (0 : ℝ), (c_w * C ^ 2 * ‖x‖ ^ 2) * Real.exp (-a * t) :=
          integral_mono_ae hint_x.norm (hint_exp.const_mul _)
            (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht; exact hbound t ht)
      _ = (c_w * C ^ 2 * ‖x‖ ^ 2) * I_exp := integral_const_mul _ _
      _ = K_c * ‖x‖ ^ 2 := by dsimp [K_c]; ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let ρ : ℝ := min r (c / (K_c + 1))
  have hρ : 0 < ρ := lt_min hr (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hρ] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hxr : ‖x‖ < r := hx.trans_le (min_le_left _ _)
  have hxc : ‖x‖ < c / (K_c + 1) := hx.trans_le (min_le_right _ _)
  have hsub_eq :
      forwardPathIntegral f A s lam w (0 + x) - forwardPathIntegral f A s lam w 0 - w x =
        ∫ t in Ici (0 : ℝ), forwardPathIntegrand f A s lam w x t := by
    rw [zero_add, hfpi0, sub_zero, forwardPathIntegral_def, add_sub_cancel_left]
  rw [hsub_eq]
  have hK_le : K_c * ‖x‖ ≤ c := by
    have h1 : ‖x‖ * (K_c + 1) < c := (lt_div_iff₀ (by linarith : (0 : ℝ) < K_c + 1)).mp hxc
    nlinarith [norm_nonneg x]
  calc ‖∫ t in Ici (0 : ℝ), forwardPathIntegrand f A s lam w x t‖
      ≤ K_c * ‖x‖ ^ 2 := hbound_ball x hxr
    _ = (K_c * ‖x‖) * ‖x‖ := by ring
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg x)

/-- **Constructive Koopman eigenfunction property of the forward path integral**:
under the Hurwitz and spectral-gap hypotheses `-lam.re + 2 * lam_max.re < 0`, for any left
eigenvector `w` of `A` with eigenvalue `lam`, the path-integral formula
`φ_λ(x) = w(x) + ∫ t in Ici 0, exp(-lam * t) * w(f_n(s_t(x)))` unconditionally satisfies
semigroup flow-equivariance (`IsKoopmanEigenfunction`) on the domain of attraction `𝒟` with
eigenvalue `lam` (without assuming existence of `h_λ` a priori). -/
theorem isKoopmanEigenfunction_forwardPathIntegral_of_hurwitz {f : E → E} {X : Set E}
    (hX : IsOpen X) (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (hA_hurwitz : A.IsHurwitzStable) {lam_max : ℂ}
    (hmax : IsMaxRealPartEigenvalue A lam_max) {lam : ℂ}
    (hgap : -lam.re + 2 * lam_max.re < 0) {w : E →L[ℝ] ℂ}
    (hw : IsLeftEigenvector A lam w) {s : ℝ → E → E} (hs : IsForwardFlowOf f X s) :
    IsKoopmanEigenfunction s (domainOfAttraction s X) lam (forwardPathIntegral f A s lam w) := by
  intro x hx t ht
  have hint_x : IntegrableOn (forwardPathIntegrand f A s lam w x) (Ici 0) volume :=
    integrableOn_forwardPathIntegrand hX h0X hf hf0 hfA hA_hurwitz hmax hgap w hs hx
  -- Step 1: FTC on `[0, t]` for `u(τ) = e^{-λ τ} w(s_τ(x))` gives
  -- `∫_0^t e^{-λ τ} w(f_n(s_τ(x))) dτ = e^{-λ t} w(s_t(x)) - w(x)`.
  let u : ℝ → ℂ := fun τ ↦ Complex.exp (-lam * (τ : ℂ)) * w (s τ x)
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (w.continuous.comp_continuousOn ((hs.continuousOn_orbit hx.1).mono Icc_subset_Ici_self))
  have hu_deriv : ∀ τ ∈ Ioo (0 : ℝ) t,
      HasDerivWithinAt u (forwardPathIntegrand f A s lam w x τ) (Ioi τ) τ := by
    intro τ hτ
    have hws : HasDerivWithinAt (fun r ↦ w (s r x)) (w (f (s τ x))) (Ici 0) τ :=
      w.hasFDerivAt.comp_hasDerivWithinAt τ (hs.hasDerivWithinAt hx.1 hτ.1.le)
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Complex.exp (-lam * (r : ℂ)))
        (-lam * Complex.exp (-lam * (τ : ℂ))) (Ici 0) τ :=
      (hasDerivAt_cexp_neg_mul lam τ).hasDerivWithinAt
    have hsub : Ioi τ ⊆ Ici (0 : ℝ) := fun r (hr : τ < r) ↦ le_of_lt (hτ.1.trans hr)
    have hmul := (hexp.mul hws).mono hsub
    refine hmul.congr_deriv ?_
    rw [forwardPathIntegrand_apply, nonlinearPart_apply, map_sub, hw (s τ x)]
    ring
  have hint_0t : IntervalIntegrable (forwardPathIntegrand f A s lam w x) volume 0 t := by
    have hsub : uIcc (0 : ℝ) t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
    exact (hint_x.mono_set hsub).intervalIntegrable
  have hftc : ∫ τ in (0 : ℝ)..t, forwardPathIntegrand f A s lam w x τ =
      Complex.exp (-lam * (t : ℂ)) * w (s t x) - w x := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hu_cont hu_deriv hint_0t
    have hu0 : u 0 = w x := by simp [u, hs.map_zero hx.1]
    rw [hu0] at h1
    exact h1
  -- Step 2: Shift `∫_0^T` by `t` and pass to the limit `T → ∞`.
  have hst_doa : s t x ∈ domainOfAttraction s X := by
    refine ⟨hs.mapsTo hx.1 ht, ?_⟩
    have hshift : Tendsto (fun r : ℝ ↦ s (r + t) x) atTop (𝓝 0) :=
      hx.2.comp (tendsto_id.atTop_add tendsto_const_nhds)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact hs.map_add hx.1 hr ht
  have hint_st : IntegrableOn (forwardPathIntegrand f A s lam w (s t x)) (Ici 0) volume :=
    integrableOn_forwardPathIntegrand hX h0X hf hf0 hfA hA_hurwitz hmax hgap w hs hst_doa
  have hlim_x : Tendsto (fun T : ℝ ↦ ∫ τ in (0 : ℝ)..(T + t), forwardPathIntegrand f A s lam w x τ)
      atTop (𝓝 (∫ τ in Ici (0 : ℝ), forwardPathIntegrand f A s lam w x τ)) := by
    have hbase := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (hint_x.mono_set Ioi_subset_Ici_self) tendsto_id
    rw [← MeasureTheory.integral_Ici_eq_integral_Ioi] at hbase
    exact hbase.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim_st : Tendsto
      (fun T : ℝ ↦ ∫ r in (0 : ℝ)..T, forwardPathIntegrand f A s lam w (s t x) r)
      atTop (𝓝 (∫ r in Ici (0 : ℝ), forwardPathIntegrand f A s lam w (s t x) r)) := by
    have hbase := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (hint_st.mono_set Ioi_subset_Ici_self) tendsto_id
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi] at hbase
  have hsplit_T : ∀ᶠ T : ℝ in atTop,
      (∫ τ in (0 : ℝ)..(T + t), forwardPathIntegrand f A s lam w x τ) =
        (Complex.exp (-lam * (t : ℂ)) * w (s t x) - w x) +
          Complex.exp (-lam * (t : ℂ)) *
            ∫ r in (0 : ℝ)..T, forwardPathIntegrand f A s lam w (s t x) r := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hint_tT : IntervalIntegrable (forwardPathIntegrand f A s lam w x) volume t (T + t) := by
      have hsub : uIcc t (T + t) ⊆ Ici 0 := by
        rw [uIcc_of_le (by linarith)]
        exact fun r hr ↦ ht.trans hr.1
      exact (hint_x.mono_set hsub).intervalIntegrable
    have hadj := (intervalIntegral.integral_add_adjacent_intervals hint_0t hint_tT).symm
    have hshift : ∫ τ in t..(T + t), forwardPathIntegrand f A s lam w x τ =
        Complex.exp (-lam * (t : ℂ)) *
          ∫ r in (0 : ℝ)..T, forwardPathIntegrand f A s lam w (s t x) r := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (a := (0 : ℝ)) (b := T) (f := forwardPathIntegrand f A s lam w x) t
      rw [zero_add] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hT] at hr
      simp only [forwardPathIntegrand_apply]
      rw [hs.map_add hx.1 hr.1 ht, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    rw [hadj, hftc, hshift]
  have hlim_rhs : Tendsto
      (fun T : ℝ ↦ (Complex.exp (-lam * (t : ℂ)) * w (s t x) - w x) +
        Complex.exp (-lam * (t : ℂ)) *
          ∫ r in (0 : ℝ)..T, forwardPathIntegrand f A s lam w (s t x) r)
      atTop (𝓝 ((Complex.exp (-lam * (t : ℂ)) * w (s t x) - w x) +
        Complex.exp (-lam * (t : ℂ)) *
          ∫ r in Ici (0 : ℝ), forwardPathIntegrand f A s lam w (s t x) r)) :=
    tendsto_const_nhds.add (hlim_st.const_mul _)
  have hint_eq : (∫ τ in Ici (0 : ℝ), forwardPathIntegrand f A s lam w x τ) =
      (Complex.exp (-lam * (t : ℂ)) * w (s t x) - w x) +
        Complex.exp (-lam * (t : ℂ)) *
          ∫ r in Ici (0 : ℝ), forwardPathIntegrand f A s lam w (s t x) r :=
    tendsto_nhds_unique hlim_x (hlim_rhs.congr' (hsplit_T.mono fun _ h ↦ h.symm))
  have hcomb : forwardPathIntegral f A s lam w x =
      Complex.exp (-lam * (t : ℂ)) * forwardPathIntegral f A s lam w (s t x) := by
    rw [forwardPathIntegral_def, forwardPathIntegral_def, hint_eq]
    ring
  calc forwardPathIntegral f A s lam w (s t x)
      = Complex.exp (lam * (t : ℂ)) *
          (Complex.exp (-lam * (t : ℂ)) * forwardPathIntegral f A s lam w (s t x)) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have hz : lam * (t : ℂ) + -lam * (t : ℂ) = 0 := by ring
        rw [hz, Complex.exp_zero, one_mul]
    _ = Complex.exp (lam * (t : ℂ)) * forwardPathIntegral f A s lam w x := by rw [← hcomb]

/-- **Uniqueness/representation for principal Koopman eigenfunctions at a Hurwitz equilibrium**:
consider a `C²` dynamical system `x' = f(x)` on an open domain `X ∋ 0` with `f 0 = 0`,
`HasFDerivAt f A 0`, and `A` Hurwitz stable with maximal-real-part eigenvalue `lam_max`. Let `lam`
satisfy `-lam.re + 2 * lam_max.re < 0`, let `w` satisfy `IsLeftEigenvector A lam w`, and let
`φ(x) = w(x) + h(x)` be a principal Koopman eigenfunction on `X` whose remainder `h` is `C²` on `X`
and purely nonlinear (`h 0 = 0`, `HasFDerivAt h (0 : E →L[ℝ] ℂ) 0`). Then for every `x` in the
domain of attraction `𝒟`,
`φ(x) = w(x) + ∫ t in Ici 0, exp(-lam * t) * w(f_n(s_t(x)))`. -/
theorem eq_forwardPathIntegral_of_hurwitz {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (hA_hurwitz : A.IsHurwitzStable) {lam_max : ℂ}
    (hmax : IsMaxRealPartEigenvalue A lam_max) {lam : ℂ}
    (hgap : -lam.re + 2 * lam_max.re < 0) {w : E →L[ℝ] ℂ}
    (hw : IsLeftEigenvector A lam w) {s : ℝ → E → E} (hs : IsForwardFlowOf f X s)
    {h : E → ℂ} (hh : ContDiffOn ℝ 2 h X) (hh_nl : IsPurelyNonlinear h)
    (hφ : IsKoopmanGenEigenfunction f X lam (fun x ↦ w x + h x))
    {x : E} (hx : x ∈ domainOfAttraction s X) :
    w x + h x = forwardPathIntegral f A s lam w x := by
  have hh_c1 : ContDiffOn ℝ 1 h X := hh.of_le (by norm_num)
  have hpde : IsPrincipalPDE f X A lam w h :=
    isPrincipalPDE_of_genEigenfunction hX hw hh_c1 hφ
  have hlim := tendsto_exp_neg_mul_zero_of_isPurelyNonlinear hX h0X hf hf0 hfA hA_hurwitz hmax hgap
    hs hh hh_nl hx
  have hint := integrableOn_forwardPathIntegrand hX h0X hf hf0 hfA hA_hurwitz hmax hgap w hs hx
  have hhx := eq_integral_Ici_of_characteristics hX hf.continuousOn hs hh_c1 hpde hx.1 hlim hint
  rw [forwardPathIntegral_def, hhx]

end Theorem2And3

/-! ### 4. Anti-Stable Backward Path-Integral Formula -/

section CorollaryUnstable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Time-reversal spectral helper: anti-stability, minimal real-part eigenvalue `lam_min`, and
`lam.re - 2 * lam_min.re < 0` for `A` translate directly into Hurwitz stability, maximal real-part
eigenvalue `-lam_min`, and `-(-lam).re + 2 * (-lam_min).re < 0` for `-A`. -/
private lemma antiStable_reverse_spectral_hyp {A : E →L[ℝ] E} (hA_anti : IsAntiStable A)
    {lam_min lam : ℂ} (hmin : IsMinRealPartEigenvalue A lam_min)
    (hgap : lam.re - 2 * lam_min.re < 0) :
    (-A).IsHurwitzStable ∧ IsMaxRealPartEigenvalue (-A) (-lam_min) ∧
      -(-lam).re + 2 * (-lam_min).re < 0 :=
  ⟨(isAntiStable_iff_neg_isHurwitzStable A).mp hA_anti,
    (isMinRealPartEigenvalue_iff_neg_isMaxRealPartEigenvalue A lam_min).mp hmin,
    by simp only [Complex.neg_re]; linarith⟩

/-- **Bochner integrability of the backward path-integral integrand** on `[0, ∞)` for an
anti-stable linearization `A` with minimal-real-part eigenvalue `lam_min` satisfying
`lam.re - 2 * lam_min.re < 0`, for every `x` in the backward domain of attraction `𝒟̄`. -/
theorem integrableOn_backwardPathIntegrand {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (hA_anti : IsAntiStable A) {lam_min : ℂ}
    (hmin : IsMinRealPartEigenvalue A lam_min) {lam : ℂ}
    (hgap : lam.re - 2 * lam_min.re < 0) (w : E →L[ℝ] ℂ) {s : ℝ → E → E}
    (hs : IsFlowOf f X s) {x : E} (hx : x ∈ backwardDomainOfAttraction s X) :
    IntegrableOn (backwardPathIntegrand f A s lam w x) (Ici 0) volume := by
  obtain ⟨hneg_hurwitz, hneg_max, hneg_gap⟩ := antiStable_reverse_spectral_hyp hA_anti hmin hgap
  have hint_rev := integrableOn_forwardPathIntegrand hX h0X hf.neg (by simp [hf0]) hfA.neg
    hneg_hurwitz hneg_max hneg_gap w hs.reverse.isForwardFlowOf hx
  have heq : backwardPathIntegrand f A s lam w x =
      -(forwardPathIntegrand (-f) (-A) (fun t y ↦ s (-t) y) (-lam) w x) := by
    ext τ
    rw [Pi.neg_apply, forwardPathIntegrand_reverse, neg_neg]
  rw [heq]
  exact hint_rev.neg

/-- **Principal linear part at the origin for anti-stable equilibria**: under the anti-stability
and spectral-gap hypotheses `lam.re - 2 * lam_min.re < 0`, the backward path integral vanishes at
`0` and has Fréchet derivative `w` at `0` (so it is nontrivial whenever `w ≠ 0`). -/
theorem hasFDerivAt_backwardPathIntegral_zero {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (hA_anti : IsAntiStable A) {lam_min : ℂ}
    (hmin : IsMinRealPartEigenvalue A lam_min) {lam : ℂ}
    (hgap : lam.re - 2 * lam_min.re < 0) (w : E →L[ℝ] ℂ) {s : ℝ → E → E}
    (hs : IsFlowOf f X s) :
    backwardPathIntegral f A s lam w 0 = 0 ∧
      HasFDerivAt (backwardPathIntegral f A s lam w) w 0 := by
  have heq : backwardPathIntegral f A s lam w =
      forwardPathIntegral (-f) (-A) (fun t y ↦ s (-t) y) (-lam) w :=
    funext fun x ↦ backwardPathIntegral_eq_forwardPathIntegral_reverse f A s lam w x
  rw [heq]
  obtain ⟨hneg_hurwitz, hneg_max, hneg_gap⟩ := antiStable_reverse_spectral_hyp hA_anti hmin hgap
  exact hasFDerivAt_forwardPathIntegral_zero hX h0X hf.neg (by simp [hf0]) hfA.neg
    hneg_hurwitz hneg_max hneg_gap w hs.reverse.isForwardFlowOf

/-- **Constructive two-sided Koopman eigenfunction property of the backward path integral**:
under the anti-stability and spectral-gap hypotheses `lam.re - 2 * lam_min.re < 0`, for any left
eigenvector `w` of `A` with eigenvalue `lam`, the backward path integral
`φ_λ(x) = w(x) - ∫ t in Ici 0, exp(lam * t) * w(f_n(s_{-t}(x)))` unconditionally satisfies
`φ_λ(s_t(x)) = exp(lam * t) * φ_λ(x)` for all `x ∈ 𝒟̄` and all `t : ℝ` (and in particular satisfies
semigroup flow-equivariance `IsKoopmanEigenfunction s (backwardDomainOfAttraction s X) lam`). -/
theorem isKoopmanEigenfunction_backwardPathIntegral_of_antiStable {f : E → E} {X : Set E}
    (hX : IsOpen X) (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (hA_anti : IsAntiStable A) {lam_min : ℂ}
    (hmin : IsMinRealPartEigenvalue A lam_min) {lam : ℂ}
    (hgap : lam.re - 2 * lam_min.re < 0) {w : E →L[ℝ] ℂ}
    (hw : IsLeftEigenvector A lam w) {s : ℝ → E → E} (hs : IsFlowOf f X s) :
    (∀ x ∈ backwardDomainOfAttraction s X, ∀ t : ℝ,
      backwardPathIntegral f A s lam w (s t x) =
        Complex.exp (lam * (t : ℂ)) * backwardPathIntegral f A s lam w x) ∧
    IsKoopmanEigenfunction s (backwardDomainOfAttraction s X) lam
      (backwardPathIntegral f A s lam w) := by
  obtain ⟨hneg_hurwitz, hneg_max, hneg_gap⟩ := antiStable_reverse_spectral_hyp hA_anti hmin hgap
  have hrev := isKoopmanEigenfunction_forwardPathIntegral_of_hurwitz hX h0X hf.neg (by simp [hf0])
    hfA.neg hneg_hurwitz hneg_max hneg_gap hw.neg hs.reverse.isForwardFlowOf
  have hneg_time : ∀ x ∈ backwardDomainOfAttraction s X, ∀ u ≥ (0 : ℝ),
      backwardPathIntegral f A s lam w (s (-u) x) =
        Complex.exp (-lam * (u : ℂ)) * backwardPathIntegral f A s lam w x := fun x hx u hu ↦ by
    rw [backwardPathIntegral_eq_forwardPathIntegral_reverse,
      backwardPathIntegral_eq_forwardPathIntegral_reverse]
    exact hrev x hx u hu
  have htwo : ∀ x ∈ backwardDomainOfAttraction s X, ∀ t : ℝ,
      backwardPathIntegral f A s lam w (s t x) =
        Complex.exp (lam * (t : ℂ)) * backwardPathIntegral f A s lam w x := by
    intro x hx t
    rcases le_total 0 t with ht | ht
    · have hst_mem : s t x ∈ backwardDomainOfAttraction s X := by
        refine ⟨hs.mapsTo hx.1 t, ?_⟩
        have hshift : Tendsto (fun τ : ℝ ↦ s (-(τ - t)) x) atTop (𝓝 0) :=
          hx.2.comp (tendsto_id.atTop_add tendsto_const_nhds)
        refine hshift.congr fun τ ↦ ?_
        rw [← hs.map_add hx.1 (-τ) t]; congr 1; ring
      have h1 := hneg_time (s t x) hst_mem t ht
      have hback : s (-t) (s t x) = x := by
        rw [← hs.map_add hx.1 (-t) t, neg_add_cancel, hs.map_zero hx.1]
      rw [hback] at h1
      calc backwardPathIntegral f A s lam w (s t x)
          = Complex.exp (lam * (t : ℂ)) *
              (Complex.exp (-lam * (t : ℂ)) * backwardPathIntegral f A s lam w (s t x)) := by
            rw [← mul_assoc, ← Complex.exp_add]
            have hz : lam * (t : ℂ) + -lam * (t : ℂ) = 0 := by ring
            rw [hz, Complex.exp_zero, one_mul]
        _ = Complex.exp (lam * (t : ℂ)) * backwardPathIntegral f A s lam w x := by rw [← h1]
    · have h1 := hneg_time x hx (-t) (neg_nonneg.mpr ht)
      rw [neg_neg] at h1
      simpa only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using h1
  exact ⟨htwo, fun x hx t _ ↦ htwo x hx t⟩

/-- **Backward path-integral representation for principal Koopman eigenfunctions at an anti-stable
equilibrium**: let `x' = f(x)` be a `C²` system on an open domain `X ∋ 0` with two-sided flow `s`,
`f 0 = 0`, `HasFDerivAt f A 0`, and `A` anti-stable with minimal-real-part eigenvalue `lam_min`
satisfying `lam.re - 2 * lam_min.re < 0`. For any left eigenvector `w` of `A` with eigenvalue `lam`
and any principal Koopman eigenfunction `φ(x) = w(x) + h(x)` whose remainder `h` is `C²` on `X`
and purely nonlinear, every `x ∈ backwardDomainOfAttraction s X` satisfies
`φ(x) = w(x) - ∫ t in Ici 0, exp(lam * t) * w(f_n(s_{-t}(x)))`. -/
theorem eq_backwardPathIntegral_of_antiStable {f : E → E} {X : Set E} (hX : IsOpen X)
    (h0X : 0 ∈ X) (hf : ContDiffOn ℝ 2 f X) {A : E →L[ℝ] E} (hf0 : f 0 = 0)
    (hfA : HasFDerivAt f A 0) (hA_anti : IsAntiStable A) {lam_min : ℂ}
    (hmin : IsMinRealPartEigenvalue A lam_min) {lam : ℂ}
    (hgap : lam.re - 2 * lam_min.re < 0) {w : E →L[ℝ] ℂ}
    (hw : IsLeftEigenvector A lam w) {s : ℝ → E → E} (hs : IsFlowOf f X s)
    {h : E → ℂ} (hh : ContDiffOn ℝ 2 h X) (hh_nl : IsPurelyNonlinear h)
    (hφ : IsKoopmanGenEigenfunction f X lam (fun x ↦ w x + h x))
    {x : E} (hx : x ∈ backwardDomainOfAttraction s X) :
    w x + h x = backwardPathIntegral f A s lam w x := by
  rw [backwardPathIntegral_eq_forwardPathIntegral_reverse]
  obtain ⟨hneg_hurwitz, hneg_max, hneg_gap⟩ := antiStable_reverse_spectral_hyp hA_anti hmin hgap
  exact eq_forwardPathIntegral_of_hurwitz hX h0X hf.neg (by simp [hf0]) hfA.neg hneg_hurwitz
    hneg_max hneg_gap hw.neg hs.reverse.isForwardFlowOf hh hh_nl hφ.neg hx

end CorollaryUnstable

/-! ### 5. Saddle-Point Path-Integral Formula -/

section Theorem4Saddle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Path-integral formula for unstable principal eigenfunctions at a saddle equilibrium**:
let `s` be a forward flow of `x' = f(x)` on an open set `X` with `f` continuous on `X`, `lam`
with `0 < lam.re`, `w` a left eigenvector of `A` with eigenvalue `lam`, and `φ(x) = w(x) + h(x)` a
Koopman generator eigenfunction on `X` with `h` `C¹` on `X`. Suppose that for `x ∈ X₁ ⊆ X`,
`t ↦ h(s_t(x))` is eventually bounded (`∃ M, ∀ᶠ t in atTop, ‖h(s_t(x))‖ ≤ M`). Then:
1. `lim_{t → ∞} exp(-lam * t) * h(s_t(x)) = 0`;
2. `lim_{T → ∞} (w(x) + ∫ τ in 0..T, exp(-lam * τ) * w(f_n(s_τ(x)))) = w(x) + h(x)`. -/
theorem tendsto_forwardPathIntegral_of_eventuallyBounded {f : E → E} {X : Set E} (hX : IsOpen X)
    (hf_cont : ContinuousOn f X) {A : E →L[ℝ] E} {lam : ℂ} (hlam : 0 < lam.re) {w : E →L[ℝ] ℂ}
    (hw : IsLeftEigenvector A lam w) {s : ℝ → E → E} (hs : IsForwardFlowOf f X s)
    {h : E → ℂ} (hh : ContDiffOn ℝ 1 h X)
    (hφ : IsKoopmanGenEigenfunction f X lam (fun x ↦ w x + h x))
    {X₁ : Set E} (hX₁ : X₁ ⊆ X) {x : E} (hx : x ∈ X₁)
    (hbdd : ∃ M : ℝ, ∀ᶠ t : ℝ in atTop, ‖h (s t x)‖ ≤ M) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) * h (s t x)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ ↦ w x + ∫ τ in (0 : ℝ)..T, forwardPathIntegrand f A s lam w x τ)
        atTop (𝓝 (w x + h x)) := by
  have hpde : IsPrincipalPDE f X A lam w h :=
    isPrincipalPDE_of_genEigenfunction hX hw hh hφ
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := max M 0
  have hlim : Tendsto (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) * h (s t x)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun t : ℝ ↦ M' * Real.exp (-lam.re * t))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [hM] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (-lam * (t : ℂ)).re = -lam.re * t := by simp
      rw [hre, mul_comm]
      exact mul_le_mul_of_nonneg_right (ht.trans (le_max_left M 0)) (Real.exp_nonneg _)
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam.re * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
      simpa only [mul_zero] using hexp.const_mul M'
  refine ⟨hlim, ?_⟩
  have hchar : ∀ᶠ T : ℝ in atTop,
      w x + ∫ τ in (0 : ℝ)..T, forwardPathIntegrand f A s lam w x τ =
        (w x + h x) - Complex.exp (-lam * (T : ℂ)) * h (s T x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have h1 := eq_characteristics_formula hX hf_cont hs hh hpde (hX₁ hx) hT
    linear_combination -h1
  refine Tendsto.congr' (hchar.mono fun T hT ↦ hT.symm) ?_
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim

/-- Bochner-integral form of the saddle-point path-integral formula: under eventual boundedness of
`h(s_t(x))` and Bochner integrability of the forward path integrand on `[0, ∞)`,
`w x + h x = forwardPathIntegral f A s lam w x`. -/
theorem eq_forwardPathIntegral_of_saddle {f : E → E} {X : Set E} (hX : IsOpen X)
    (hf_cont : ContinuousOn f X) {A : E →L[ℝ] E} {lam : ℂ} (hlam : 0 < lam.re) {w : E →L[ℝ] ℂ}
    (hw : IsLeftEigenvector A lam w) {s : ℝ → E → E} (hs : IsForwardFlowOf f X s)
    {h : E → ℂ} (hh : ContDiffOn ℝ 1 h X)
    (hφ : IsKoopmanGenEigenfunction f X lam (fun x ↦ w x + h x))
    {X₁ : Set E} (hX₁ : X₁ ⊆ X) {x : E} (hx : x ∈ X₁)
    (hbdd : ∃ M : ℝ, ∀ᶠ t : ℝ in atTop, ‖h (s t x)‖ ≤ M)
    (hint : IntegrableOn (forwardPathIntegrand f A s lam w x) (Ici 0) volume) :
    w x + h x = forwardPathIntegral f A s lam w x := by
  have hpde : IsPrincipalPDE f X A lam w h :=
    isPrincipalPDE_of_genEigenfunction hX hw hh hφ
  obtain ⟨hlim, _⟩ := tendsto_forwardPathIntegral_of_eventuallyBounded hX hf_cont hlam hw hs hh hφ
    hX₁ hx hbdd
  have hhx := eq_integral_Ici_of_characteristics hX hf_cont hs hh hpde (hX₁ hx) hlim hint
  rw [forwardPathIntegral_def, hhx]

end Theorem4Saddle

end Papers.arxiv_2307_06805.KoopmanPathIntegral
