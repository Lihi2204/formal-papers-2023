module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Gluth, Thomas Guhr, Alfred Hucht,
   "Random Matrices and the Free Energy of Ising-Like Models with Disorder", arXiv:2312.13231
   (v1), https://arxiv.org/abs/2312.13231, DOI: https://doi.org/10.21468/SciPostPhys.17.4.122.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Characteristic Function of Skew-Circulant Gaussian Disorder

Formalization of Sections 2.4 and 3 of Nils Gluth, Thomas Guhr, and Alfred Hucht,
*Random Matrices and the Free Energy of Ising-Like Models with Disorder* (`arXiv:2312.13231v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Olver's regularized confluent hypergeometric function (`olverM`)** (Section 2.4,
   Eqs. (27)–(30), (47), (49)): power-series representation, Gamma bridge to Kummer's function
   `Complex.kummerM`, special values `b = 1, 2`, `a = 0`, and `(a, b) = (1, 1)`, entireness,
   Kummer's confluent differential equation, Kummer's first transformation, and Schwarz reflection.
2. **Angular Bessel integral and radial Laplace–Bessel integral** (Section 3, Eqs. (40)–(46)):
   phase-independent circle integral of the shifted 2D Gaussian density in terms of
   `Real.besselI 0` and `Complex.besselJ 0`, and term-by-term Laplace–Gamma integration of
   `u ^ (I * k) * exp (-u) * I₀(2 √(z u))` yielding `Γ(I k + 1) 𝐌(I k + 1, 1, z)`.
3. **Characteristic function of skew-circulant Gaussian disorder** (Section 3, Eqs. (33)–(50),
   Eq. (89)): closed-form single-mode `modeCharFun` and `M`-mode `skewCirculantCharFun`,
   equivalence of the two Kummer-transformed representations, derivation from the `(M / 2)`-fold
   complex Gaussian eigenvalue integral for any unit-circle eigenvalues of `Q`, normalization at
   `k = 0`, and Hermitian conjugation symmetry under `k ↦ -k`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Papers.arxiv_2312_13231

/-! ### 1. Olver's Regularized Confluent Hypergeometric Function (Section 2.4) -/

/-- Olver's regularized confluent hypergeometric function
`𝐌(a, b, z) = ∑' n, (a)_n / (Γ(b + n) n!) * z ^ n`. -/
def olverM (a b z : ℂ) : ℂ :=
  Complex.regularizedHGFun {a} {b} z

/-- Unfolding identity for `olverM`. -/
theorem olverM_def (a b z : ℂ) :
    olverM a b z = Complex.regularizedHGFun {a} {b} z :=
  rfl

/-- Power-series representation of Olver's regularized confluent hypergeometric function. -/
theorem hasSum_olverM (a b z : ℂ) :
    HasSum
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / ((n ! : ℂ) * Complex.Gamma (b + n)) * z ^ n)
      (olverM a b z) := by
  refine (hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).congr_fun fun n ↦ ?_
  simp [regularizedHGFunCoeff]

/-- Origin evaluation `olverM a b 0 = (Complex.Gamma b)⁻¹`. -/
@[simp]
theorem olverM_zero_right (a b : ℂ) : olverM a b 0 = (Complex.Gamma b)⁻¹ := by
  rw [olverM_def, regularizedHGFun_zero]
  simp [regularizedHGFunCoeff]

/-- Gamma bridge `Complex.kummerM a b z = Complex.Gamma b * olverM a b z` whenever `b + n ≠ 0`
for all `n : ℕ`. -/
theorem kummerM_eq_gamma_mul_olverM (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    Complex.kummerM a b z = Complex.Gamma b * olverM a b z :=
  Complex.kummerM_eq_Gamma_mul_regularizedHGFun a hb z

/-- At `b = 1`, Olver's regularized function coincides with Kummer's function. -/
theorem olverM_one_eq_kummerM (a z : ℂ) : olverM a 1 z = Complex.kummerM a 1 z := by
  have hb : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h
    simp only [add_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [kummerM_eq_gamma_mul_olverM a hb z, Complex.Gamma_one, one_mul]

/-- At `b = 2`, Olver's regularized function coincides with Kummer's function. -/
theorem olverM_two_eq_kummerM (a z : ℂ) : olverM a 2 z = Complex.kummerM a 2 z := by
  have hb : ∀ n : ℕ, (2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h
    simp only [add_re, re_ofNat, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero,
      Complex.Gamma_one, mul_one]
  rw [kummerM_eq_gamma_mul_olverM a hb z, hG2, one_mul]

/-- Zero first-parameter evaluation `olverM 0 b z = (Complex.Gamma b)⁻¹`. -/
@[simp]
theorem olverM_zero_left (b z : ℂ) : olverM 0 b z = (Complex.Gamma b)⁻¹ := by
  refine (hasSum_olverM 0 b z).unique ?_
  convert hasSum_single 0 (fun n hn ↦ ?_) using 1
  · simp
  · simp [ascPochhammer_ne_zero_eval_zero ℂ hn]

/-- Diagonal unit-parameter evaluation `olverM 1 1 z = Complex.exp z`. -/
@[simp]
theorem olverM_one_one (z : ℂ) : olverM 1 1 z = Complex.exp z := by
  have hb : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h
    simp only [add_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [olverM_one_eq_kummerM, Complex.kummerM_self hb]

/-- `olverM a b` is entire on `ℂ` for all `a, b : ℂ`. -/
theorem analyticOnNhd_olverM (a b : ℂ) : AnalyticOnNhd ℂ (olverM a b) Set.univ :=
  Complex.analyticOnNhd_regularizedHGFun_singleton a b

/-- Derivative of `olverM a b` in `HasDerivAt` form. -/
theorem hasDerivAt_olverM (a b z : ℂ) :
    HasDerivAt (olverM a b) (a * olverM (a + 1) (b + 1) z) z :=
  Complex.hasDerivAt_regularizedHGFun_singleton a b z

/-- Derivative formula `deriv (olverM a b) z = a * olverM (a + 1) (b + 1) z`. -/
theorem deriv_olverM (a b z : ℂ) :
    deriv (olverM a b) z = a * olverM (a + 1) (b + 1) z :=
  Complex.deriv_regularizedHGFun_singleton a b z

/-- Kummer's confluent differential equation for `olverM`:
`z * w''(z) + (b - z) * w'(z) - a * w(z) = 0`. -/
theorem olverM_ode (a b z : ℂ) :
    z * deriv (deriv (olverM a b)) z + (b - z) * deriv (olverM a b) z - a * olverM a b z = 0 :=
  Complex.regularizedHGFun_singleton_ode a b z

/-- Kummer's first transformation for general parameters:
`olverM a b z = Complex.exp z * olverM (b - a) b (-z)`. -/
theorem olverM_kummer_transform_general (a b z : ℂ) :
    olverM a b z = Complex.exp z * olverM (b - a) b (-z) :=
  Complex.regularizedHGFun_singleton_kummer_transform a b z

/-- Kummer's first transformation at `a = I * k + 1`, `b = 1`:
`olverM (I * k + 1) 1 z = Complex.exp z * olverM (-I * k) 1 (-z)`. -/
theorem olverM_kummer_transform (k : ℝ) (z : ℂ) :
    olverM (Complex.I * k + 1) 1 z = Complex.exp z * olverM (-Complex.I * k) 1 (-z) := by
  rw [olverM_kummer_transform_general]
  congr 2
  ring

private lemma conj_ascPochhammer_eval (a : ℂ) (n : ℕ) :
    starRingEnd ℂ ((ascPochhammer ℂ n).eval a) =
      (ascPochhammer ℂ n).eval (starRingEnd ℂ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval, map_mul, map_add, map_natCast, ih]

/-- Schwarz reflection symmetry for `olverM`. -/
theorem olverM_conj (a b z : ℂ) :
    starRingEnd ℂ (olverM a b z) =
      olverM (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ z) := by
  have hmap := (hasSum_olverM a b z).map (starRingEnd ℂ) Complex.continuous_conj
  refine hmap.unique ?_
  refine (hasSum_olverM (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ z)).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, map_mul, map_div₀, map_natCast, map_pow, map_add,
    conj_ascPochhammer_eval, ← Complex.Gamma_conj]

/-! ### 2. Angular Bessel Integral and Radial Laplace–Bessel Integral (Section 3) -/

/-- Squared modulus of the difference between `r * exp (I * θ)` and `exp (I * θQ)`. -/
theorem normSq_mul_cexp_sub_cexp (r θ θQ : ℝ) :
    Complex.normSq (r * Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * θQ)) =
      r ^ 2 + 1 - 2 * r * Real.cos (θ - θQ) := by
  have hre : (r * Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * θQ)).re =
      r * Real.cos θ - Real.cos θQ := by
    rw [sub_re, mul_re, ofReal_re, ofReal_im, mul_comm Complex.I, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im, mul_comm Complex.I, exp_ofReal_mul_I_re]
    ring
  have him : (r * Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * θQ)).im =
      r * Real.sin θ - Real.sin θQ := by
    rw [sub_im, mul_im, ofReal_re, ofReal_im, mul_comm Complex.I, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im, mul_comm Complex.I, exp_ofReal_mul_I_im]
    ring
  rw [Complex.normSq_apply, hre, him, Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq θ
  have h2 := Real.cos_sq_add_sin_sq θQ
  linear_combination r ^ 2 * h1 + h2

/-- Analytic bridge `(Real.besselI 0 x : ℂ) = Complex.besselJ 0 (-Complex.I * (x : ℂ))`. -/
theorem ofReal_besselI_zero_eq_besselJ (x : ℝ) :
    (Real.besselI 0 x : ℂ) = Complex.besselJ 0 (-Complex.I * (x : ℂ)) := by
  have h0 : (Real.besselI 0 x : ℂ) = Complex.besselI 0 (x : ℂ) := by
    simpa using Real.ofReal_besselI_intCast 0 x
  rw [h0, ← Complex.besselI_zero_neg (x : ℂ), Complex.besselI_zero_eq_besselJ_zero]
  congr 1
  ring

/-- Angular Gaussian integral over `(-π, π)` yielding the modified Bessel function `Real.besselI 0`,
independent of the target phase `θQ`. -/
theorem angular_gaussian_integral_eq_besselI (r σ θQ : ℝ) (hσ : σ ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-((Complex.normSq (r * Complex.exp (Complex.I * θ) -
          Complex.exp (Complex.I * θQ))) / (2 * σ ^ 2))) =
      2 * Real.pi * Real.exp (-(r ^ 2 + 1) / (2 * σ ^ 2)) * Real.besselI 0 (r / σ ^ 2) := by
  have hσ2 : 2 * σ ^ 2 ≠ 0 := by positivity
  have hexp_eq : ∀ θ : ℝ,
      Real.exp (-((Complex.normSq (r * Complex.exp (Complex.I * θ) -
        Complex.exp (Complex.I * θQ))) / (2 * σ ^ 2))) =
      Real.exp (-(r ^ 2 + 1) / (2 * σ ^ 2)) *
        Real.exp ((r / σ ^ 2) * Real.cos (θ - θQ)) := by
    intro θ
    rw [normSq_mul_cexp_sub_cexp, ← Real.exp_add]
    congr 1
    field_simp [hσ2]
    ring
  simp_rw [hexp_eq]
  rw [intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun ψ ↦ Real.exp ((r / σ ^ 2) * Real.cos ψ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun ψ ↦ by
    dsimp [g]
    rw [Real.cos_add_two_pi]
  have hshift : ∫ θ in (-Real.pi)..Real.pi, g (θ - θQ) = ∫ ψ in (-Real.pi)..Real.pi, g ψ := by
    have h1 := hg_per.intervalIntegral_add_eq (-Real.pi) (-Real.pi - θQ)
    have h2 : (-Real.pi : ℝ) + 2 * Real.pi = Real.pi := by ring
    have h3 : (-Real.pi - θQ : ℝ) + 2 * Real.pi = Real.pi - θQ := by ring
    rw [h2, h3] at h1
    rw [h1, ← intervalIntegral.integral_comp_sub_right g θQ]
  have hbessel := Real.integral_exp_mul_cos_mul_cos (r / σ ^ 2) 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hbessel
  change Real.exp (-(r ^ 2 + 1) / (2 * σ ^ 2)) * ∫ θ in (-Real.pi)..Real.pi, g (θ - θQ) = _
  rw [hshift, hbessel]
  ring

/-- Complex form of the angular Gaussian integral for any unit-circle eigenvalue `w₀` (`‖w₀‖ = 1`),
expressed via `Complex.besselJ 0`. -/
theorem angular_gaussian_integral_unit_eq_besselJ (r σ : ℝ) (hσ : σ ≠ 0) {w₀ : ℂ}
    (hw₀ : ‖w₀‖ = 1) :
    ((∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-((Complex.normSq (r * Complex.exp (Complex.I * θ) - w₀)) /
          (2 * σ ^ 2)))) : ℂ) =
      2 * Real.pi * Complex.exp (-(r ^ 2 + 1) / (2 * σ ^ 2) : ℝ) *
        Complex.besselJ 0 (-Complex.I * (r / σ ^ 2 : ℂ)) := by
  have hw₀_eq : w₀ = Complex.exp (Complex.I * Complex.arg w₀) := by
    have h := Complex.norm_mul_exp_arg_mul_I w₀
    rw [hw₀, ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  rw [hw₀_eq, intervalIntegral.integral_ofReal,
    angular_gaussian_integral_eq_besselI r σ (Complex.arg w₀) hσ, Complex.ofReal_mul,
    ofReal_besselI_zero_eq_besselJ]
  push_cast
  ring

private lemma ascPochhammer_mul_Gamma_eq {s : ℂ} (hs : ∀ j : ℕ, s + j ≠ 0) (j : ℕ) :
    Complex.Gamma s * (ascPochhammer ℂ j).eval s = Complex.Gamma (s + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one (s + j) (hs j)]
    ring

private lemma integrableOn_exp_neg_half_Ioi :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 / 2) * u)) (Ioi (0 : ℝ)) := by
  have h := Real.GammaIntegral_convergent (s := 1) zero_lt_one
  have hsub := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ ↦ Real.exp (-u) * u ^ ((1 : ℝ) - 1)) 0 (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    (by simpa using h)
  refine hsub.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [neg_mul]

/-- Radial Laplace–Bessel integral identity: for `k : ℝ` and `0 < z`,
`∫ u in Ioi 0, u ^ (I * k) * exp (-u) * I₀(2 √(z u)) = Γ(I k + 1) 𝐌(I k + 1, 1, z)`. -/
theorem radial_laplace_besselI_integral (k : ℝ) {z : ℝ} (hz : 0 < z) :
    ∫ u in Set.Ioi (0 : ℝ),
        (u : ℂ) ^ (Complex.I * k) * Complex.exp (-u) *
          (Real.besselI 0 (2 * Real.sqrt (z * u)) : ℂ) =
      Complex.Gamma (Complex.I * k + 1) * olverM (Complex.I * k + 1) 1 z := by
  let F : ℕ → ℝ → ℂ := fun j u ↦
    ((z : ℂ) ^ j / ((j ! : ℂ) * (j ! : ℂ))) *
      (Complex.exp (-u) * (u : ℂ) ^ ((Complex.I * k + (j : ℂ) + 1) - 1))
  let bound : ℕ → ℝ → ℝ := fun j u ↦
    (z ^ j / ((j ! : ℝ) * (j ! : ℝ))) * (Real.exp (-u) * u ^ j)
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) (volume.restrict (Ioi (0 : ℝ))) := by
    intro j
    refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.mul ((Continuous.continuousAt (by fun_prop)).mul ?_)
    exact ((hasDerivAt_id (u : ℂ)).cpow_const (ofReal_mem_slitPlane.2 hu)).continuousAt.comp
      continuous_ofReal.continuousAt
  have h_bound : ∀ j : ℕ, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖F j u‖ ≤ bound j u := by
    intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hre : (((Complex.I * k + (j : ℂ) + 1) - 1).re) = (j : ℝ) := by simp
    dsimp only [F, bound]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz.le,
      norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_exp,
      Complex.norm_cpow_eq_rpow_re_of_pos hu, hre, Real.rpow_natCast]
    simp
  have h_bessel_series : ∀ u : ℝ, 0 < u →
      HasSum (fun j : ℕ ↦ bound j u) (Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt (z * u))) := by
    intro u hu
    have h0 : HasSum
        (fun j : ℕ ↦ Real.exp (-u) * (((2 * Real.sqrt (z * u)) / 2) ^ (2 * j + 0) /
          ((j ! : ℝ) * ((j + 0)! : ℝ))))
        (Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt (z * u))) := by
      simpa using (Real.hasSum_besselI_natCast 0 (2 * Real.sqrt (z * u))).mul_left (Real.exp (-u))
    refine h0.congr_fun fun j ↦ ?_
    dsimp only [bound]
    have hsqrt : ((2 * Real.sqrt (z * u)) / 2) ^ (2 * j + 0) = z ^ j * u ^ j := by
      have hdiv : (2 * Real.sqrt (z * u)) / 2 = Real.sqrt (z * u) := by ring
      rw [hdiv, add_zero, pow_mul, Real.sq_sqrt (by positivity), mul_pow]
    rw [hsqrt, add_zero]
    ring
  have b_summable : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), Summable (fun j ↦ bound j u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact (h_bessel_series u hu).summable
  have b_integrable : Integrable (fun u ↦ ∑' j, bound j u) (volume.restrict (Ioi (0 : ℝ))) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (2 * z) * Real.exp (-(1 / 2) * u)) (Ioi 0) :=
      integrableOn_exp_neg_half_Ioi.const_mul (Real.exp (2 * z))
    refine hdom.mono' ?_ ?_
    · have hbI : Continuous (Real.besselI 0) := by
        simpa using Real.continuous_besselI_natCast 0
      have hcont : Continuous fun u : ℝ ↦ Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt (z * u)) :=
        (Real.continuous_exp.comp continuous_neg).mul
          (hbI.comp (continuous_const.mul (Real.continuous_sqrt.comp
            (continuous_const.mul continuous_id))))
      refine hcont.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact ((h_bessel_series u hu).tsum_eq).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [(h_bessel_series u hu).tsum_eq, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.besselI_zero_left_pos _).le)]
      have hI0 := Real.abs_besselI_zero_le_exp_abs (2 * Real.sqrt (z * u))
      rw [abs_of_pos (Real.besselI_zero_left_pos _), abs_of_nonneg (by positivity)] at hI0
      have hamgm : 2 * Real.sqrt (z * u) ≤ u / 2 + 2 * z := by
        have hsq : 0 ≤ (Real.sqrt u - 2 * Real.sqrt z) ^ 2 := sq_nonneg _
        have hmul : Real.sqrt (z * u) = Real.sqrt z * Real.sqrt u := Real.sqrt_mul hz.le u
        have h1 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
        have h2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
        nlinarith
      calc Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt (z * u))
          ≤ Real.exp (-u) * Real.exp (u / 2 + 2 * z) := by
            gcongr
            exact hI0.trans (Real.exp_le_exp.mpr hamgm)
        _ = Real.exp (2 * z) * Real.exp (-(1 / 2) * u) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
  have h_lim : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      HasSum (fun j ↦ F j u)
        ((u : ℂ) ^ (Complex.I * k) * Complex.exp (-u) *
          (Real.besselI 0 (2 * Real.sqrt (z * u)) : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hseries : HasSum (fun j : ℕ ↦ (u : ℂ) ^ (Complex.I * k) * ((bound j u : ℝ) : ℂ))
        ((u : ℂ) ^ (Complex.I * k) * Complex.exp (-u) *
          (Real.besselI 0 (2 * Real.sqrt (z * u)) : ℂ)) := by
      convert (Complex.hasSum_ofReal.mpr (h_bessel_series u hu)).mul_left
        ((u : ℂ) ^ (Complex.I * k)) using 1
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, mul_assoc]
    refine hseries.congr_fun fun j ↦ ?_
    dsimp only [F, bound]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_exp, Complex.ofReal_neg]
    have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    have hpow : (u : ℂ) ^ (Complex.I * k) * (u : ℂ) ^ j =
        (u : ℂ) ^ ((Complex.I * k + (j : ℂ) + 1) - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu_ne]
      congr 1
      ring
    calc ((z : ℂ) ^ j / ((j ! : ℂ) * (j ! : ℂ))) *
          (Complex.exp (-u) * (u : ℂ) ^ ((Complex.I * k + (j : ℂ) + 1) - 1))
        = ((z : ℂ) ^ j / ((j ! : ℂ) * (j ! : ℂ))) *
            (Complex.exp (-u) * ((u : ℂ) ^ (Complex.I * k) * (u : ℂ) ^ j)) := by rw [hpow]
      _ = (u : ℂ) ^ (Complex.I * k) *
            ((z : ℂ) ^ j / ((j ! : ℂ) * (j ! : ℂ)) * (Complex.exp (-u) * (u : ℂ) ^ j)) := by ring
  have hsum_int := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    b_summable b_integrable h_lim
  have htarget :=
    (hasSum_olverM (Complex.I * k + 1) 1 z).mul_left (Complex.Gamma (Complex.I * k + 1))
  refine hsum_int.unique (htarget.congr_fun fun j ↦ ?_)
  dsimp only [F]
  rw [integral_const_mul]
  have hs_re : 0 < (Complex.I * k + (j : ℂ) + 1).re := by
    simp only [add_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, natCast_re,
      one_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hgamma_int :
      ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-u) * (u : ℂ) ^ ((Complex.I * k + (j : ℂ) + 1) - 1) =
        Complex.Gamma (Complex.I * k + (j : ℂ) + 1) := by
    rw [Complex.Gamma_eq_integral hs_re]
    simp only [Complex.GammaIntegral, Complex.ofReal_exp, Complex.ofReal_neg]
  have hs_ne : ∀ m : ℕ, (Complex.I * k + 1) + m ≠ 0 := fun m h0 ↦ by
    have hre := congr_arg Complex.re h0
    simp only [add_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, one_re,
      natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpoch := ascPochhammer_mul_Gamma_eq hs_ne j
  have h1j : Complex.Gamma (1 + (j : ℂ)) = (j ! : ℂ) := by
    rw [add_comm, Complex.Gamma_nat_eq_factorial]
  rw [show (∫ a in Ioi (0 : ℝ),
        Complex.exp (-a) * (a : ℂ) ^ ((Complex.I * k + (j : ℂ) + 1) - 1)) =
      Complex.Gamma (Complex.I * k + (j : ℂ) + 1) from hgamma_int, h1j]
  rw [show (Complex.I * k + 1) + (j : ℂ) = Complex.I * k + (j : ℂ) + 1 by ring] at hpoch
  calc ((z : ℂ) ^ j / ((j ! : ℂ) * (j ! : ℂ))) * Complex.Gamma (Complex.I * k + (j : ℂ) + 1)
      = ((z : ℂ) ^ j / ((j ! : ℂ) * (j ! : ℂ))) *
          (Complex.Gamma (Complex.I * k + 1) * (ascPochhammer ℂ j).eval (Complex.I * k + 1)) := by
        rw [hpoch]
    _ = Complex.Gamma (Complex.I * k + 1) *
          ((ascPochhammer ℂ j).eval (Complex.I * k + 1) /
            ((j ! : ℂ) * (j ! : ℂ)) * (z : ℂ) ^ j) := by
        ring

/-! ### 3. Characteristic Function of Skew-Circulant Gaussian Disorder (Section 3) -/

/-- Single-mode characteristic function of skew-circulant Gaussian disorder (Eq. (50) factor):
`χ̃_S(k | σ) = (2 σ²) ^ (I k) * Γ(I k + 1) * 𝐌(-I k, 1, -1 / (2 σ²))`. -/
def modeCharFun (k σ : ℝ) : ℂ :=
  ((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) * Complex.Gamma (Complex.I * k + 1) *
    olverM (-Complex.I * k) 1 (-(1 / (2 * σ ^ 2 : ℝ) : ℝ))

/-- Characteristic function of `M`-dimensional skew-circulant Gaussian disorder (Eq. (50)):
`χ_S(k | σ) = ((2 σ²) ^ (I k) * Γ(I k + 1) * 𝐌(-I k, 1, -1 / (2 σ²))) ^ (M / 2)`. -/
def skewCirculantCharFun (M : ℕ) (k σ : ℝ) : ℂ :=
  (modeCharFun k σ) ^ (M / 2)

/-- Unfolding identity for `modeCharFun`. -/
theorem modeCharFun_def (k σ : ℝ) :
    modeCharFun k σ =
      ((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) * Complex.Gamma (Complex.I * k + 1) *
        olverM (-Complex.I * k) 1 (-(1 / (2 * σ ^ 2 : ℝ) : ℝ)) :=
  rfl

/-- Unfolding identity for `skewCirculantCharFun`. -/
theorem skewCirculantCharFun_def (M : ℕ) (k σ : ℝ) :
    skewCirculantCharFun M k σ = (modeCharFun k σ) ^ (M / 2) :=
  rfl

/-- Equivalence between the two single-mode characteristic function representations
(Eq. (46) vs Eq. (50)) via Kummer's first transformation. -/
theorem modeCharFun_eq_exp_mul_olverM (k σ : ℝ) :
    modeCharFun k σ =
      Complex.exp (-(1 / (2 * σ ^ 2 : ℝ) : ℝ)) * ((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) *
        Complex.Gamma (Complex.I * k + 1) *
        olverM (Complex.I * k + 1) 1 (1 / (2 * σ ^ 2 : ℝ) : ℝ) := by
  rw [modeCharFun_def, olverM_kummer_transform k (1 / (2 * σ ^ 2 : ℝ) : ℝ)]
  have hexp :
      Complex.exp (-(1 / (2 * σ ^ 2 : ℝ) : ℝ)) * Complex.exp (1 / (2 * σ ^ 2 : ℝ) : ℝ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination
    -(((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) * Complex.Gamma (Complex.I * k + 1) *
      olverM (-Complex.I * k) 1 (-(1 / (2 * σ ^ 2 : ℝ) : ℝ))) * hexp

/-- Equivalence between the two `M`-mode characteristic function representations
(Eq. (46) vs Eq. (50)). -/
theorem skewCirculantCharFun_eq_exp_mul_olverM (M : ℕ) (k σ : ℝ) :
    skewCirculantCharFun M k σ =
      (Complex.exp (-(1 / (2 * σ ^ 2 : ℝ) : ℝ)) * ((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) *
        Complex.Gamma (Complex.I * k + 1) *
        olverM (Complex.I * k + 1) 1 (1 / (2 * σ ^ 2 : ℝ) : ℝ)) ^ (M / 2) := by
  rw [skewCirculantCharFun_def, modeCharFun_eq_exp_mul_olverM]

private lemma integrable_ofReal_exp_neg_div_normSq {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun w : ℂ ↦ Real.exp (-Complex.normSq w / (2 * σ ^ 2))) := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(1 / (2 * σ ^ 2)) * p.1 ^ 2) * Real.exp (-(1 / (2 * σ ^ 2)) * p.2 ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)
  have hemb := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    (g := fun w : ℂ ↦ Real.exp (-Complex.normSq w / (2 * σ ^ 2)))
    measurableEquivRealProd.symm.measurableEmbedding
  rw [← hemb]
  refine hprod.congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply, measurableEquivRealProd_symm_apply]
  rw [← Real.exp_add, Complex.normSq_mk]
  congr 1
  ring

private lemma radial_substitution_integral (k : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ r in Ioi (0 : ℝ),
        (((σ ^ 2)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2))) *
          (r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselI 0 (r / σ ^ 2)) : ℝ) : ℂ) *
          ((r ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) =
      Complex.exp (-(1 / (2 * σ ^ 2 : ℝ) : ℝ)) * ((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) *
        ∫ u in Ioi (0 : ℝ),
          (u : ℂ) ^ (Complex.I * k) * Complex.exp (-u) *
            (Real.besselI 0 (2 * Real.sqrt ((1 / (2 * σ ^ 2)) * u)) : ℂ) := by
  let radMap : ℝ → ℝ := fun r ↦ r ^ 2 / (2 * σ ^ 2)
  have himg : radMap '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi, radMap]
    refine ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ by positivity, fun hu ↦ ?_⟩
    refine ⟨Real.sqrt (2 * σ ^ 2 * u), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hσ.ne']
  have hinj : InjOn radMap (Ioi (0 : ℝ)) := by
    intro r₁ (hr₁ : 0 < r₁) r₂ (hr₂ : 0 < r₂) h
    dsimp [radMap] at h
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by
      have h2σ : 2 * σ ^ 2 ≠ 0 := by positivity
      field_simp [h2σ] at h
      exact h
    nlinarith
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt radMap (r / σ ^ 2) (Ioi (0 : ℝ)) r := by
    intro r _
    refine (((hasDerivAt_id' r).pow 2).div_const (2 * σ ^ 2)).congr_deriv ?_ |>.hasDerivWithinAt
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    field_simp [hσ.ne']
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (-(1 / (2 * σ ^ 2 : ℝ) : ℝ)) * ((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) *
      ((u : ℂ) ^ (Complex.I * k) * Complex.exp (-u) *
        (Real.besselI 0 (2 * Real.sqrt ((1 / (2 * σ ^ 2)) * u)) : ℂ))
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hsub
  rw [← integral_const_mul]
  refine (setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_).trans hsub.symm
  dsimp only [g, radMap]
  rw [abs_of_pos (by positivity : 0 < r / σ ^ 2), Complex.real_smul]
  have hsqrt : 2 * Real.sqrt ((1 / (2 * σ ^ 2)) * (r ^ 2 / (2 * σ ^ 2))) = r / σ ^ 2 := by
    have hsq : (1 / (2 * σ ^ 2)) * (r ^ 2 / (2 * σ ^ 2)) = (r / (2 * σ ^ 2)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    field_simp [hσ.ne']
  have hcpow : ((r ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) =
      ((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) *
        ((r ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) ^ (Complex.I * k) := by
    rw [← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp [hσ.ne']
  rw [hsqrt, hcpow]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_inv, Complex.ofReal_neg, neg_div]
  ring

/-- Single-mode 2D complex Gaussian integral (Eqs. (36)–(46)): for `0 < σ` and any unit-circle
eigenvalue `w₀` (`‖w₀‖ = 1`),
`∫ w : ℂ, ((2 π σ²)⁻¹ exp(-|w|² / (2 σ²))) * |w₀ + w|^(2 I k) = modeCharFun k σ`. -/
theorem single_mode_complex_gaussian_integral (k : ℝ) {σ : ℝ} (hσ : 0 < σ) {w₀ : ℂ}
    (hw₀ : ‖w₀‖ = 1) :
    ∫ w : ℂ,
        (((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2)) : ℝ) : ℂ) *
          ((Complex.normSq (w₀ + w) : ℂ) ^ (Complex.I * k)) =
      modeCharFun k σ := by
  let f : ℂ → ℂ := fun w ↦
    (((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2)) : ℝ) : ℂ) *
      ((Complex.normSq (w₀ + w) : ℂ) ^ (Complex.I * k))
  let g : ℂ → ℂ := fun w ↦
    (((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq (w - w₀) / (2 * σ ^ 2)) : ℝ) : ℂ) *
      ((Complex.normSq w : ℂ) ^ (Complex.I * k))
  have htrans : ∫ w : ℂ, f w = ∫ w : ℂ, g w := by
    rw [← integral_sub_right_eq_self f w₀]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [f, g]
    have hw1 : w₀ + (w - w₀) = w := by ring
    rw [hw1]
  change ∫ w : ℂ, f w = modeCharFun k σ
  rw [htrans, ← Complex.integral_comp_polarCoord_symm g]
  have hg_int : Integrable g := by
    have hdom : Integrable (fun w : ℂ ↦
        (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq (w - w₀) / (2 * σ ^ 2))) :=
      ((integrable_ofReal_exp_neg_div_normSq hσ).comp_sub_right w₀).const_mul _
    refine hdom.mono' ?_ (Eventually.of_forall fun w ↦ ?_)
    · refine ((Continuous.aestronglyMeasurable (by fun_prop)).mul ?_)
      have hmeas : Measurable (fun w : ℂ ↦ (Complex.normSq w : ℂ) ^ (Complex.I * k)) :=
        (Complex.measurable_ofReal.comp Complex.continuous_normSq.measurable).pow_const
          (Complex.I * k)
      exact hmeas.aestronglyMeasurable
    · dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rcases eq_or_ne w 0 with rfl | hw
      · by_cases hk : Complex.I * (k : ℂ) = 0
        · simp [hk]
        · rw [Complex.normSq_zero, ofReal_zero, Complex.zero_cpow hk, norm_zero, mul_zero]
          positivity
      · have hnsq : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hnsq]
        simp
  have hpolar_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p))
        polarCoord.target := by
    rw [polarCoord_target]
    refine ⟨?_, ?_⟩
    · refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_)
        (measurableSet_Ioi.prod measurableSet_Ioo)
      refine ContinuousAt.continuousWithinAt ?_
      dsimp only [g]
      simp_rw [Complex.polarCoord_symm_apply]
      have hsymm_ne : (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) ≠ 0 := by
        intro h0
        have hnorm := congr_arg norm h0
        have hunit : ‖(Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I‖ = 1 := by
          rw [← Complex.exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le, hunit, mul_one,
          norm_zero] at hnorm
        exact absurd hnorm (ne_of_gt hp.1)
      have hnsq_mem :
          ((Complex.normSq ((p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)) : ℝ) : ℂ) ∈
            slitPlane :=
        ofReal_mem_slitPlane.2 (Complex.normSq_pos.mpr hsymm_ne)
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ q.1) p := continuous_fst.continuousAt
      have h2 : ContinuousAt (fun q : ℝ × ℝ ↦
          (((2 * Real.pi * σ ^ 2)⁻¹ *
            Real.exp (-Complex.normSq
              ((q.1 : ℂ) * (Real.cos q.2 + Real.sin q.2 * Complex.I) - w₀) /
              (2 * σ ^ 2)) : ℝ) : ℂ)) p := by
        refine Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp ?_))
        refine ContinuousAt.div_const (ContinuousAt.neg ?_) _
        exact Complex.continuous_normSq.continuousAt.comp (by fun_prop)
      have hcpow_cont :
          ContinuousAt (fun z : ℂ ↦ z ^ (Complex.I * k))
            ((Complex.normSq ((p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)) : ℝ) : ℂ) :=
        ((hasDerivAt_id _).cpow_const hnsq_mem).continuousAt
      have h3 : ContinuousAt (fun q : ℝ × ℝ ↦
          ((Complex.normSq
            ((q.1 : ℂ) * (Real.cos q.2 + Real.sin q.2 * Complex.I)) : ℂ) ^ (Complex.I * k))) p :=
        hcpow_cont.comp
          (f := fun q : ℝ × ℝ ↦
            ((Complex.normSq ((q.1 : ℂ) * (Real.cos q.2 + Real.sin q.2 * Complex.I)) : ℝ) : ℂ))
          (Complex.continuous_ofReal.continuousAt.comp
            (Complex.continuous_normSq.continuousAt.comp (by fun_prop)))
      exact h1.smul (h2.mul h3)
    · have hlint := Complex.lintegral_comp_polarCoord_symm (fun w : ℂ ↦ ‖(g w : ℂ)‖ₑ)
      rw [polarCoord_target] at hlint
      have hcongr :
          ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
              ‖(p.1 • g (Complex.polarCoord.symm p) : ℂ)‖ₑ =
            ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal p.1 • ‖(g (Complex.polarCoord.symm p) : ℂ)‖ₑ := by
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
        have hsmul : ‖p.1 • g (Complex.polarCoord.symm p)‖ =
            ‖p.1‖ * ‖g (Complex.polarCoord.symm p)‖ := norm_smul _ _
        rw [← ofReal_norm, hsmul, Real.norm_of_nonneg hp.1.le,
          ENNReal.ofReal_mul hp.1.le, ofReal_norm, smul_eq_mul]
      rw [HasFiniteIntegral, hcongr, hlint]
      exact hg_int.2
  rw [polarCoord_target] at hpolar_int
  rw [polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p)) hpolar_int]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ θ in Ioo (-Real.pi) Real.pi, r • g (Complex.polarCoord.symm (r, θ))) =
        (((σ ^ 2)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2))) *
          (r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselI 0 (r / σ ^ 2)) : ℝ) : ℂ) *
          ((r ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) := by
    intro r (hr : 0 < r)
    have hsymm_eq : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = r * Complex.exp (Complex.I * θ) := by
      intro θ
      rw [Complex.polarCoord_symm_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    have hnsq_r : ∀ θ : ℝ, Complex.normSq (Complex.polarCoord.symm (r, θ)) = r ^ 2 := by
      intro θ
      rw [hsymm_eq, Complex.normSq_mul, Complex.normSq_ofReal, mul_comm Complex.I,
        Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, sq]
    have hrew : (∫ θ in Ioo (-Real.pi) Real.pi, r • g (Complex.polarCoord.symm (r, θ))) =
        ((r * (2 * Real.pi * σ ^ 2)⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) *
          ((∫ θ in (-Real.pi)..Real.pi,
            Real.exp (-((Complex.normSq (r * Complex.exp (Complex.I * θ) - w₀)) /
              (2 * σ ^ 2)))) : ℂ) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hcongr_θ :
          (∫ θ in (-Real.pi)..Real.pi, r • g (Complex.polarCoord.symm (r, θ))) =
            ∫ θ in (-Real.pi)..Real.pi,
              ((r * (2 * Real.pi * σ ^ 2)⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) *
                (Real.exp (-((Complex.normSq (r * Complex.exp (Complex.I * θ) - w₀)) /
                  (2 * σ ^ 2))) : ℂ) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp only [g]
        rw [Complex.real_smul, hnsq_r, hsymm_eq]
        push_cast
        ring_nf
      rw [hcongr_θ, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hw₀_arg : w₀ = Complex.exp (Complex.I * Complex.arg w₀) := by
      have h := Complex.norm_mul_exp_arg_mul_I w₀
      rw [hw₀, ofReal_one, one_mul, mul_comm] at h
      exact h.symm
    rw [hrew, hw₀_arg, intervalIntegral.integral_ofReal,
      angular_gaussian_integral_eq_besselI r σ (Complex.arg w₀) hσ.ne']
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp_split :
        Complex.exp (-((r : ℂ) ^ 2 + 1) / (2 * (σ : ℂ) ^ 2)) =
          Complex.exp (-(1 / (2 * (σ : ℂ) ^ 2))) *
            Complex.exp (-(r : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) := by
      rw [← Complex.exp_add]
      congr 1
      ring_nf
    rw [hexp_split]
    field_simp [hpi, hσ.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, radial_substitution_integral k hσ,
    radial_laplace_besselI_integral k (by positivity : 0 < 1 / (2 * σ ^ 2)), ← mul_assoc,
    ← modeCharFun_eq_exp_mul_olverM]

/-- Full `(M / 2)`-mode complex Gaussian eigenvalue integral (Eqs. (36)–(50)): for any
unit-circle eigenvalues `eigQ : Fin (M / 2) → ℂ` (`∀ j, ‖eigQ j‖ = 1`) and `0 < σ`, integrating
the product Gaussian density against `∏ j, (Complex.normSq (eigQ j + eigS j) : ℂ) ^ (I * k)`
over `Fin (M / 2) → ℂ` yields `skewCirculantCharFun M k σ`. -/
theorem skewCirculant_complex_gaussian_integral (M : ℕ) (k : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (eigQ : Fin (M / 2) → ℂ) (heigQ : ∀ j, ‖eigQ j‖ = 1) :
    ∫ eigS : Fin (M / 2) → ℂ,
        (∏ j : Fin (M / 2),
          (((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq (eigS j) / (2 * σ ^ 2)) : ℝ) : ℂ)) *
          (∏ j : Fin (M / 2), (Complex.normSq (eigQ j + eigS j) : ℂ) ^ (Complex.I * k)) =
      skewCirculantCharFun M k σ := by
  have hprod :
      (fun eigS : Fin (M / 2) → ℂ ↦
        (∏ j : Fin (M / 2),
          (((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq (eigS j) / (2 * σ ^ 2)) : ℝ) : ℂ)) *
          (∏ j : Fin (M / 2), (Complex.normSq (eigQ j + eigS j) : ℂ) ^ (Complex.I * k))) =
      fun eigS : Fin (M / 2) → ℂ ↦
        ∏ j : Fin (M / 2),
          (((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq (eigS j) / (2 * σ ^ 2)) : ℝ) : ℂ) *
            ((Complex.normSq (eigQ j + eigS j) : ℂ) ^ (Complex.I * k)) := by
    ext eigS
    rw [← Finset.prod_mul_distrib]
  rw [hprod, volume_pi,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun j (w : ℂ) ↦
        (((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2)) : ℝ) : ℂ) *
          ((Complex.normSq (eigQ j + w) : ℂ) ^ (Complex.I * k)))]
  simp_rw [fun j ↦ single_mode_complex_gaussian_integral k hσ (heigQ j)]
  rw [Finset.prod_const, Finset.card_fin, skewCirculantCharFun_def]

/-- Normalization of the single-mode characteristic function at `k = 0`. -/
@[simp]
theorem modeCharFun_zero (σ : ℝ) : modeCharFun 0 σ = 1 := by
  simp [modeCharFun_def]

/-- Normalization of the `M`-mode characteristic function at `k = 0` (Eq. (48)). -/
@[simp]
theorem skewCirculantCharFun_zero (M : ℕ) (σ : ℝ) : skewCirculantCharFun M 0 σ = 1 := by
  simp [skewCirculantCharFun_def]

/-- Hermitian conjugation symmetry of the single-mode characteristic function under `k ↦ -k`. -/
theorem modeCharFun_neg (k σ : ℝ) :
    modeCharFun (-k) σ = starRingEnd ℂ (modeCharFun k σ) := by
  have hpow :
      starRingEnd ℂ (((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * k)) =
        ((2 * σ ^ 2 : ℝ) : ℂ) ^ (Complex.I * (-k : ℝ)) := by
    rcases eq_or_ne σ 0 with rfl | hσ
    · by_cases hk : k = 0 <;> simp [hk]
    · have hpos : 0 < 2 * σ ^ 2 := by positivity
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'),
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hpos.le, Complex.conj_ofReal]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
      ring
  have hgam :
      starRingEnd ℂ (Complex.Gamma (Complex.I * k + 1)) =
        Complex.Gamma (Complex.I * (-k : ℝ) + 1) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one, ofReal_neg]
    ring
  have holv :
      starRingEnd ℂ (olverM (-Complex.I * k) 1 (-(1 / (2 * σ ^ 2 : ℝ) : ℝ))) =
        olverM (-Complex.I * (-k : ℝ)) 1 (-(1 / (2 * σ ^ 2 : ℝ) : ℝ)) := by
    rw [olverM_conj]
    congr 1
    · simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
      ring
    · simp
    · rw [map_neg, Complex.conj_ofReal]
  rw [modeCharFun_def, modeCharFun_def, map_mul, map_mul, hpow, hgam, holv]

/-- Hermitian conjugation symmetry of the `M`-mode characteristic function under `k ↦ -k`
(Eq. (89)), ensuring the Fourier-transformed free-energy density is real. -/
theorem skewCirculantCharFun_neg (M : ℕ) (k σ : ℝ) :
    skewCirculantCharFun M (-k) σ = starRingEnd ℂ (skewCirculantCharFun M k σ) := by
  rw [skewCirculantCharFun_def, skewCirculantCharFun_def, modeCharFun_neg, map_pow]

end Papers.arxiv_2312_13231

end
