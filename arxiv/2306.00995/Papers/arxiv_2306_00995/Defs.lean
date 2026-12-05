module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Louis Krivine, "A note about
   Grothendieck's constant", arXiv:2306.00995, https://arxiv.org/abs/2306.00995v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Probability.Distributions.HermiteCovariance

import TauCeti.MeasureTheory.Function.Sign

/-!
# Definitions and Analytic Setup for Krivine's Note on Grothendieck's Constant

Core definitions and basic structural properties for Jean-Louis Krivine's note
*"A note about Grothendieck's constant"* (`arXiv:2306.00995v1`).

## Main declarations

* `unitStrip`: the vertical strip `{z : ℂ | |z.re| < 1}` where `1 - z ^ 2` has strictly positive
  real part.
* `arcsinStrip`: the principal complex arcsine on `unitStrip`, agreeing with `Real.arcsin` on
  `(-1, 1)` and satisfying `arcsinStrip (I * u) / I = Real.arsinh u` for all `u : ℝ`.
* `jointBivariateStdGaussian`: the joint law on
  `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` of `n` independent pairs `(Xᵢ, Yᵢ)` of
  standard Gaussian variables with correlation `t`.
* `phiReal`, `phiComplex`, `phiIDivI`: the correlation function `Φ_{F,G}(t)`, its integral
  representation on `unitStrip`, and its real evaluation `Φ_{F,G}(i)/i` at `z = i`.
* `hermiteTwo`, `krivineF`, `krivineG`, `krivineReducedIntegral`: Krivine's `n = 3` odd test
  functions and the resulting two-dimensional trigonometric-hyperbolic integral.

## Source correspondence

* `main.tex:58-76`:
  `jointBivariateStdGaussian`, `phiReal`, `phiComplex`, `phiIDivI`.
* `main.tex:87-107`:
  `hermiteTwo`, `krivineF`, `krivineG`, `krivineReducedIntegral`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Complex
open scoped InnerProductSpace

namespace Papers.arxiv_2306_00995

/-- The open vertical strip `{z : ℂ | |z.re| < 1}` in the complex plane. -/
@[expose] def unitStrip : Set ℂ := {z : ℂ | |z.re| < 1}

lemma mem_unitStrip_iff {z : ℂ} : z ∈ unitStrip ↔ |z.re| < 1 := Iff.rfl

/-- The strip `unitStrip` is open in `ℂ`. -/
lemma isOpen_unitStrip : IsOpen unitStrip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

/-- The strip `unitStrip` is convex and therefore preconnected. -/
lemma isPreconnected_unitStrip : IsPreconnected unitStrip := by
  have hconv : Convex ℝ unitStrip := by
    intro x hx y hy a b ha hb hab
    rw [mem_unitStrip_iff] at hx hy ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    calc
      |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
      _ = a * |x.re| + b * |y.re| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp only [zero_mul, zero_add] at hab ⊢
          subst hab
          simpa using hy
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · simp only [zero_mul, add_zero] at hab ⊢
            subst hab
            simpa using hx
          · exact add_lt_add (mul_lt_mul_of_pos_left hx ha') (mul_lt_mul_of_pos_left hy hb')
      _ = 1 := by linarith
  exact hconv.isPreconnected

/-- Every point `z ∈ unitStrip` satisfies `0 < (1 - z ^ 2).re`. -/
lemma one_sub_sq_re_pos_of_mem_unitStrip {z : ℂ} (hz : z ∈ unitStrip) :
    0 < (1 - z ^ 2).re := by
  rw [mem_unitStrip_iff, abs_lt] at hz
  simp only [sub_re, one_re, sq, mul_re]
  nlinarith [sq_nonneg z.im]

/-- Every point `z ∈ unitStrip` satisfies `1 - z ^ 2 ∈ Complex.slitPlane`. -/
lemma one_sub_sq_mem_slitPlane_of_mem_unitStrip {z : ℂ} (hz : z ∈ unitStrip) :
    1 - z ^ 2 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_sq_re_pos_of_mem_unitStrip hz))

/-- Principal complex arcsine on `unitStrip`, defined by
`arcsinStrip z = -I * log (I * z + exp ((1 / 2 : ℂ) * log (1 - z ^ 2)))`. -/
@[expose] def arcsinStrip (z : ℂ) : ℂ :=
  -Complex.I *
    Complex.log (Complex.I * z + Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - z ^ 2)))

lemma arcsinStrip_def (z : ℂ) :
    arcsinStrip z =
      -Complex.I *
        Complex.log (Complex.I * z + Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - z ^ 2))) := rfl

private lemma arcsinStrip_inner_re_pos {z : ℂ} (hz : z ∈ unitStrip) :
    0 < (Complex.I * z + Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - z ^ 2))).re := by
  set w : ℂ := 1 - z ^ 2
  have hw : 0 < w.re := one_sub_sq_re_pos_of_mem_unitStrip hz
  have hnorm_w : w ≠ 0 := fun h ↦ by simp [h] at hw
  set s : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log w)
  have hs_sq : s ^ 2 = w := by
    dsimp only [s]
    rw [← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log w) = Complex.log w := by push_cast; ring
    rw [hmul, Complex.exp_log hnorm_w]
  have hs_re_pos : 0 < s.re := by
    dsimp only [s]
    have hre : ((1 / 2 : ℂ) * Complex.log w).re = (1 / 2 : ℝ) * Real.log ‖w‖ := by
      simp [Complex.log_re]
    have him : ((1 / 2 : ℂ) * Complex.log w).im = (1 / 2 : ℝ) * Complex.arg w := by
      simp [Complex.log_im]
    rw [Complex.exp_re, hre, him]
    have harg1 : -(Real.pi / 2) < Complex.arg w :=
      Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hw)
    have harg2 : Complex.arg w < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hs_re_im : s.re ^ 2 - s.im ^ 2 = 1 - z.re ^ 2 + z.im ^ 2 ∧ s.re * s.im = -(z.re * z.im) := by
    have h1 := congrArg Complex.re hs_sq
    have h2 := congrArg Complex.im hs_sq
    simp only [w, sq, mul_re, mul_im, sub_re, sub_im, one_re, one_im] at h1 h2
    constructor <;> linarith
  have hz_re_lt : z.re ^ 2 < 1 := by
    rw [mem_unitStrip_iff, abs_lt] at hz
    nlinarith
  have hstrict : z.im ^ 2 < s.re ^ 2 := by
    by_cases hzim : z.im = 0
    · rw [hzim]; nlinarith
    · have h1 : (s.re ^ 2 - z.im ^ 2) * s.re ^ 2 =
          (1 - z.re ^ 2) * s.re ^ 2 + (z.re * z.im) ^ 2 := by
        calc
          (s.re ^ 2 - z.im ^ 2) * s.re ^ 2
              = (s.re ^ 2 - s.im ^ 2 - z.im ^ 2) * s.re ^ 2 + (s.re * s.im) ^ 2 := by ring
          _ = (1 - z.re ^ 2) * s.re ^ 2 + (z.re * z.im) ^ 2 := by
              rw [hs_re_im.1, hs_re_im.2]; ring
      have hrhs : 0 < (1 - z.re ^ 2) * s.re ^ 2 + (z.re * z.im) ^ 2 := by
        positivity
      nlinarith [sq_pos_of_ne_zero hs_re_pos.ne']
  have hzim_lt_sre : z.im < s.re := by
    nlinarith [sq_nonneg (s.re + z.im), sq_nonneg (s.re - z.im)]
  simp only [add_re, Complex.I_mul_re]
  linarith

/-- On `unitStrip`, `arcsinStrip` is complex-analytic (`AnalyticOnNhd ℂ`). -/
theorem analyticOnNhd_arcsinStrip : AnalyticOnNhd ℂ arcsinStrip unitStrip := by
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 - z ^ 2) unitStrip :=
    analyticOnNhd_const.sub (analyticOnNhd_id.pow 2)
  have hlog1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.log (1 - z ^ 2)) unitStrip :=
    fun z hz ↦ (h1 z hz).clog (one_sub_sq_mem_slitPlane_of_mem_unitStrip hz)
  have hexp : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - z ^ 2))) unitStrip :=
    fun z hz ↦ (analyticOnNhd_const.mul hlog1 z hz).cexp
  have hinner : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ Complex.I * z + Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - z ^ 2))) unitStrip :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add hexp
  have hlog2 : AnalyticOnNhd ℂ
      (fun z : ℂ ↦
        Complex.log (Complex.I * z + Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - z ^ 2))))
      unitStrip :=
    fun z hz ↦ (hinner z hz).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (arcsinStrip_inner_re_pos hz)))
  exact analyticOnNhd_const.mul hlog2

/-- For real `t ∈ (-1, 1)`, `arcsinStrip t` equals `Real.arcsin t`. -/
theorem arcsinStrip_ofReal {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    arcsinStrip (t : ℂ) = (Real.arcsin t : ℂ) := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hlog : Complex.log ((1 : ℂ) - (t : ℂ) ^ 2) = (Real.log (1 - t ^ 2) : ℂ) := by
    rw [h1, ← Complex.ofReal_log hpos.le]
  have hhalf : (1 / 2 : ℂ) * (Real.log (1 - t ^ 2) : ℂ) =
      (((1 / 2 : ℝ) * Real.log (1 - t ^ 2) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hexp : Complex.exp ((1 / 2 : ℂ) * Complex.log ((1 : ℂ) - (t : ℂ) ^ 2)) =
      (Real.sqrt (1 - t ^ 2) : ℂ) := by
    rw [hlog, hhalf, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]
  set θ : ℝ := Real.arcsin t
  have hθ1 : -(Real.pi / 2) < θ := by
    simpa only [Real.arcsin_neg_one] using Real.arcsin_lt_arcsin le_rfl ht1 ht2.le
  have hθ2 : θ < Real.pi / 2 := by
    simpa only [Real.arcsin_one] using Real.arcsin_lt_arcsin ht1.le ht2 le_rfl
  have hsin : Real.sin θ = t := Real.sin_arcsin ht1.le ht2.le
  have hcos : Real.cos θ = Real.sqrt (1 - t ^ 2) := Real.cos_arcsin t
  have heuler : Complex.I * (t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    ring
  rw [arcsinStrip_def, hexp, heuler, Complex.log_exp]
  · calc
      -Complex.I * ((θ : ℂ) * Complex.I) = -(Complex.I * Complex.I) * (θ : ℂ) := by ring
      _ = (θ : ℂ) := by simp
  · simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, zero_mul, add_zero]
    linarith [Real.pi_pos]
  · simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, zero_mul, add_zero]
    linarith [Real.pi_pos]

/-- Along the imaginary axis, `arcsinStrip (I * u) = I * Real.arsinh u` for every `u : ℝ`. -/
theorem arcsinStrip_I_mul_ofReal (u : ℝ) :
    arcsinStrip (Complex.I * (u : ℂ)) = Complex.I * (Real.arsinh u : ℂ) := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have h1 : (1 : ℂ) - (Complex.I * (u : ℂ)) ^ 2 = ((1 + u ^ 2 : ℝ) : ℂ) := by
    calc
      (1 : ℂ) - (Complex.I * (u : ℂ)) ^ 2 = 1 - (Complex.I ^ 2) * (u : ℂ) ^ 2 := by ring
      _ = ((1 + u ^ 2 : ℝ) : ℂ) := by simp [Complex.I_sq]
  have hlog : Complex.log ((1 : ℂ) - (Complex.I * (u : ℂ)) ^ 2) = (Real.log (1 + u ^ 2) : ℂ) := by
    rw [h1, ← Complex.ofReal_log hpos.le]
  have hhalf : (1 / 2 : ℂ) * (Real.log (1 + u ^ 2) : ℂ) =
      (((1 / 2 : ℝ) * Real.log (1 + u ^ 2) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hexp : Complex.exp ((1 / 2 : ℂ) * Complex.log ((1 : ℂ) - (Complex.I * (u : ℂ)) ^ 2)) =
      (Real.sqrt (1 + u ^ 2) : ℂ) := by
    rw [hlog, hhalf, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]
  have harg_pos : 0 < Real.sqrt (1 + u ^ 2) - u := by
    have hsq : u ^ 2 < Real.sqrt (1 + u ^ 2) ^ 2 := by
      rw [Real.sq_sqrt hpos.le]; linarith
    nlinarith [Real.sqrt_nonneg (1 + u ^ 2)]
  have hinner : Complex.I * (Complex.I * (u : ℂ)) + (Real.sqrt (1 + u ^ 2) : ℂ) =
      ((Real.sqrt (1 + u ^ 2) - u : ℝ) : ℂ) := by
    calc
      Complex.I * (Complex.I * (u : ℂ)) + (Real.sqrt (1 + u ^ 2) : ℂ)
          = (Complex.I ^ 2) * (u : ℂ) + (Real.sqrt (1 + u ^ 2) : ℂ) := by ring
      _ = ((Real.sqrt (1 + u ^ 2) - u : ℝ) : ℂ) := by simp [Complex.I_sq]; ring
  have hlog_arsinh : Real.log (Real.sqrt (1 + u ^ 2) - u) = -Real.arsinh u := by
    have hprod : (Real.sqrt (1 + u ^ 2) - u) * (u + Real.sqrt (1 + u ^ 2)) = 1 := by
      nlinarith [Real.sq_sqrt hpos.le]
    have hpos2 : 0 < u + Real.sqrt (1 + u ^ 2) := by
      have : 0 < (Real.sqrt (1 + u ^ 2) - u) * (u + Real.sqrt (1 + u ^ 2)) := by linarith
      exact (mul_pos_iff_of_pos_left harg_pos).mp this
    rw [Real.arsinh, eq_neg_iff_add_eq_zero, ← Real.log_mul harg_pos.ne' hpos2.ne', hprod,
      Real.log_one]
  rw [arcsinStrip_def, hexp, hinner, ← Complex.ofReal_log harg_pos.le, hlog_arsinh]
  simp [Complex.ofReal_neg]

/-- The joint law on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` of `n` independent
standard bivariate Gaussian pairs `(Xᵢ, Yᵢ)` with correlation `t`. -/
@[expose] def jointBivariateStdGaussian (n : ℕ) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.bivariateStdGaussian t).map
    (fun w : Fin n → ℝ × ℝ ↦
      (WithLp.toLp 2 (fun i ↦ (w i).1), WithLp.toLp 2 (fun i ↦ (w i).2)))

lemma jointBivariateStdGaussian_def (n : ℕ) (t : ℝ) :
    jointBivariateStdGaussian n t =
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.bivariateStdGaussian t).map
        (fun w : Fin n → ℝ × ℝ ↦
          (WithLp.toLp 2 (fun i ↦ (w i).1), WithLp.toLp 2 (fun i ↦ (w i).2))) := rfl

/-- The real Gaussian sign correlation `Φ_{F,G}(t) = 𝔼[sign(F(X)) sign(G(Y))]` for `n` i.i.d.
standard bivariate Gaussian pairs `(Xᵢ, Yᵢ)` with correlation `t`. -/
@[expose] def phiReal (n : ℕ) (F G : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
    Real.sign (F p.1) * Real.sign (G p.2) ∂(jointBivariateStdGaussian n t)

lemma phiReal_def (n : ℕ) (F G : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    phiReal n F G t =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        Real.sign (F p.1) * Real.sign (G p.2) ∂(jointBivariateStdGaussian n t) := rfl

/-- The complex Gaussian kernel integrand for `Φ_{F,G}(z)` on `unitStrip`. -/
@[expose] def phiKernel (n : ℕ) (F G : EuclideanSpace ℝ (Fin n) → ℝ) (z : ℂ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((Real.sign (F p.1) * Real.sign (G p.2) : ℝ) : ℂ) *
    Complex.exp
      (-(((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) - 2 * z * (⟪p.1, p.2⟫_ℝ : ℂ)) /
        (2 * (1 - z ^ 2)))

/-- The analytic continuation `Φ_{F,G}(z)` on `unitStrip = {z : ℂ | |z.re| < 1}` defined by
`(2π)⁻ⁿ (1 - z²)⁻ⁿ/² ∫ sign(F(x)) sign(G(y)) exp(-(‖x‖² + ‖y‖² - 2z⟪x, y⟫)/(2(1 - z²))) dx dy`. -/
@[expose] def phiComplex (n : ℕ) (F G : EuclideanSpace ℝ (Fin n) → ℝ) (z : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (-(n : ℤ))) *
    Complex.exp (-((n : ℂ) / 2) * Complex.log (1 - z ^ 2)) *
    ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), phiKernel n F G z p

lemma phiComplex_def (n : ℕ) (F G : EuclideanSpace ℝ (Fin n) → ℝ) (z : ℂ) :
    phiComplex n F G z =
      ((2 * Real.pi : ℂ) ^ (-(n : ℤ))) *
        Complex.exp (-((n : ℂ) / 2) * Complex.log (1 - z ^ 2)) *
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), phiKernel n F G z p := rfl

/-- The real integral expression for `Φ_{F,G}(i) / i`. -/
@[expose] def phiIDivI (n : ℕ) (F G : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (2 * Real.pi * Real.sqrt 2) ^ (-(n : ℤ)) *
    ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      Real.sign (F p.1) * Real.sign (G p.2) *
        Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4) *
        Real.sin (⟪p.1, p.2⟫_ℝ / 2)

lemma phiIDivI_def (n : ℕ) (F G : EuclideanSpace ℝ (Fin n) → ℝ) :
    phiIDivI n F G =
      (2 * Real.pi * Real.sqrt 2) ^ (-(n : ℤ)) *
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          Real.sign (F p.1) * Real.sign (G p.2) *
            Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4) *
            Real.sin (⟪p.1, p.2⟫_ℝ / 2) := rfl

/-- The degree-2 probabilist's Hermite polynomial `H₂(x) = x² - 1`. -/
@[expose] def hermiteTwo (x : ℝ) : ℝ := x ^ 2 - 1

@[simp] lemma hermiteTwo_apply (x : ℝ) : hermiteTwo x = x ^ 2 - 1 := rfl

/-- The polynomial `hermiteTwo` is even. -/
lemma hermiteTwo_neg (x : ℝ) : hermiteTwo (-x) = hermiteTwo x := by
  simp [hermiteTwo]

/-- Krivine's first three-variable test function
`F(x₀, x₁, x₂) = x₁ cos(ε H₂(x₀)) + x₂ sin(ε H₂(x₀))`. -/
@[expose] def krivineF (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 1 * Real.cos (ε * hermiteTwo (x 0)) + x 2 * Real.sin (ε * hermiteTwo (x 0))

@[simp] lemma krivineF_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    krivineF ε x =
      x 1 * Real.cos (ε * hermiteTwo (x 0)) + x 2 * Real.sin (ε * hermiteTwo (x 0)) := rfl

/-- Krivine's first test function `krivineF ε` is odd. -/
lemma krivineF_neg (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    krivineF ε (-x) = -krivineF ε x := by
  simp only [krivineF_apply, PiLp.neg_apply, hermiteTwo_neg]
  ring

/-- Krivine's first test function `krivineF ε` is measurable. -/
lemma measurable_krivineF (ε : ℝ) : Measurable (krivineF ε) := by
  unfold krivineF hermiteTwo
  have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).measurable
  have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable
  fun_prop

/-- Krivine's second three-variable test function
`G(y₀, y₁, y₂) = y₁ cos(ε H₂(y₀)) - y₂ sin(ε H₂(y₀))`. -/
@[expose] def krivineG (ε : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  y 1 * Real.cos (ε * hermiteTwo (y 0)) - y 2 * Real.sin (ε * hermiteTwo (y 0))

@[simp] lemma krivineG_apply (ε : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    krivineG ε y =
      y 1 * Real.cos (ε * hermiteTwo (y 0)) - y 2 * Real.sin (ε * hermiteTwo (y 0)) := rfl

/-- Krivine's second test function `krivineG ε` is odd. -/
lemma krivineG_neg (ε : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    krivineG ε (-y) = -krivineG ε y := by
  simp only [krivineG_apply, PiLp.neg_apply, hermiteTwo_neg]
  ring

/-- Krivine's second test function `krivineG ε` is measurable. -/
lemma measurable_krivineG (ε : ℝ) : Measurable (krivineG ε) := by
  unfold krivineG hermiteTwo
  have h0 : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable
  have h1 : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).measurable
  have h2 : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable
  fun_prop

/-- Krivine's reduced two-dimensional integral
`(2 / π) ∫₀^∞ ∫₀^π arsinh(cos(η (2ρ - 1))) e^{-ρ} cos(ρ sin θ) (√2 / π) dθ dρ`. -/
@[expose] def krivineReducedIntegral (η : ℝ) : ℝ :=
  (2 / Real.pi) *
    ∫ ρ in Set.Ioi (0 : ℝ),
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
        Real.arsinh (Real.cos (η * (2 * ρ - 1))) * Real.exp (-ρ) *
          Real.cos (ρ * Real.sin θ) * (Real.sqrt 2 / Real.pi)

lemma krivineReducedIntegral_def (η : ℝ) :
    krivineReducedIntegral η =
      (2 / Real.pi) *
        ∫ ρ in Set.Ioi (0 : ℝ),
          ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
            Real.arsinh (Real.cos (η * (2 * ρ - 1))) * Real.exp (-ρ) *
              Real.cos (ρ * Real.sin θ) * (Real.sqrt 2 / Real.pi) := rfl

end Papers.arxiv_2306_00995

end
