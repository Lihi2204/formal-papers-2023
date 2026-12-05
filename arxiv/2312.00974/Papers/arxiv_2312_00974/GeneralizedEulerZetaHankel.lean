module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nguyen, "Polynomial formulations of
   Multivariable Arithmetic Progressions of Alternating Powers", arXiv:2312.00974,
   https://arxiv.org/abs/2312.00974. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00974.GeneralizedEulerZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Generalized Euler–Zeta Hankel Contour, Nonpositive Integers, PIE Identity, and Errata

Formalizes the repaired Hankel keyhole contour representation (`lemma1_hankel_representation`),
nonpositive integer evaluation (`lemma2_neg_nat`), the exact multivariable Inclusion–Exclusion
identity (`genEulerZetaCont_pie_identity`), and source discrepancy counterexamples.

## Main declarations & source correspondence (`main.tex` Sec. 2)

- Hankel contour & evaluation: `zetaHankelLowerRayIntegrand`, `zetaHankelUpperRayIntegrand`,
  `zetaHankelCircleIntegrand`, `zetaHankelRawIntegral`, `zetaHankelIntegral`,
  `zetaHankelRawIntegral_eq_sin_add_circle`, `differentiable_zetaHankelRawIntegral`,
  `zetaHankelRawIntegral_eq_of_le`,
  `inv_Gamma_one_sub_mul_genEulerZetaCont_eq_zetaHankelRawIntegral`,
  `lemma1_hankel_representation`, `lemma2_neg_nat`
- PIE identity & errata: `genEulerZetaCont_pie_identity`, `erratum_lemma1_sign` (Sec. 2 Lemma 1
  denominator sign), `erratum_lemma2_spurious_exp` (Sec. 2 Lemma 2 spurious $e^{-jc}$ factor)
-/

@[expose] public section

namespace Papers.arxiv_2312_00974

open Complex Filter Finset MeasureTheory Set
open scoped BigOperators Interval Topology

private lemma denom_pos_of_pos {r : ℕ} {x : ℝ} (hx : 0 < x) {A : Fin r → ℝ}
    (hA : ∀ l, 0 < A l) (M : Fin r → ℕ) : 0 < (∑ l : Fin r, A l * (M l : ℝ)) + x := by
  linarith [Finset.sum_nonneg (s := Finset.univ) fun l _ ↦
    mul_nonneg (hA l).le (Nat.cast_nonneg (M l))]

private lemma gamma_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gamma s ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ by
    have hre := congr_arg Complex.re hk; simp at hre; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma one_sub_exp_mul_ne_zero {a t : ℝ} {c : ℂ} (ha : 0 < a) (ht : 0 < t)
    (hc : c.re ≤ 0) : 1 - Complex.exp ((a : ℂ) * (-(t : ℂ) + c)) ≠ 0 := fun h0 ↦ by
  have h := congr_arg norm (sub_eq_zero.mp h0).symm
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff,
    show ((a : ℂ) * (-(t : ℂ) + c)).re = a * (-t + c.re) by simp] at h; nlinarith

private lemma one_div_ofReal_cpow {r : ℝ} (hr : 0 < r) (a : ℂ) :
    (1 / (r : ℂ)) ^ a = (r : ℂ) ^ (-a) := by
  rw [one_div, ← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
    (inv_ne_zero hr.ne')), Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log (inv_pos.mpr hr).le, ← Complex.ofReal_log hr.le, Real.log_inv,
    Complex.ofReal_neg]; congr 1; ring

private lemma abs_re_sub_le_of_mem_ball {s s₀ : ℂ} {δ : ℝ} (hs : s ∈ Metric.ball s₀ δ) :
    |s.re - s₀.re| ≤ δ := (Complex.abs_re_le_norm (s - s₀)).trans_eq'
  (by simp [Complex.sub_re]) |>.trans (dist_eq_norm s s₀ ▸ (Metric.mem_ball.mp hs).le)

private lemma hasDerivAt_ofReal_cpow_sub_one {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1)) ((Real.log t : ℂ) * (t : ℂ) ^ (s - 1)) s := by
  have hd := (hasStrictDerivAt_const_cpow (y := s - 1)
    (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))).hasDerivAt.comp s ((hasDerivAt_id s).sub_const 1)
  rw [← Complex.ofReal_log ht.le] at hd; exact hd.congr_deriv (by simp; ring)

private lemma differentiableOn_cpow_mul_integral {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : S ⊆ Set.Ioi 0) {K : ℝ → ℂ} (hK : ContinuousOn K S) {s₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hInt : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s₀ - 1) * K t) S) {bound : ℝ → ℝ}
    (hb : IntegrableOn bound S)
    (hle : ∀ t ∈ S, ∀ s ∈ Metric.ball s₀ δ, |Real.log t| * (t ^ (s.re - 1) * ‖K t‖) ≤ bound t) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ∫ t in S, (t : ℂ) ^ (s - 1) * K t) s₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (s : ℂ) (t : ℝ) ↦ (t : ℂ) ^ (s - 1) *
      K t) (F' := fun (s : ℂ) (t : ℝ) ↦ (Real.log t : ℂ) * ((t : ℂ) ^ (s - 1) * K t))
    (Metric.ball_mem_nhds s₀ hδ) (Eventually.of_forall fun _ ↦
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr (hS0 ht)).mul hK).aestronglyMeasurable hS) hInt
    (((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun _ ht ↦
      (hS0 ht).ne')).mul ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr (hS0 ht)).mul hK)).aestronglyMeasurable hS) (by
      filter_upwards [ae_restrict_mem hS] with t ht s hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (hS0 ht), Complex.sub_re, Complex.one_re]
      exact hle t ht s hs) hb (by
      filter_upwards [ae_restrict_mem hS] with t ht s _
      exact ((hasDerivAt_ofReal_cpow_sub_one (hS0 ht) s).mul_const (K t)).congr_deriv
        (by ring))).2.differentiableAt

private lemma continuousOn_genEulerKernel_neg {r : ℕ} {c : ℂ} {A : Fin r → ℝ}
    (hc_re : c.re ≤ 0) (hA : ∀ l, 0 < A l) (y : ℝ) {S : Set ℝ} (hS : S ⊆ Set.Ioi 0) :
    ContinuousOn (fun t : ℝ ↦ genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t)) S :=
  fun t ht ↦ ContinuousAt.continuousWithinAt (by
    simp_rw [genEulerKernel_def]; exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (Finset.prod_ne_zero_iff.mpr fun l _ ↦ one_sub_exp_mul_ne_zero (hA l) (hS ht) hc_re))

private lemma prod_exp_pow_eq {r : ℕ} (c : ℂ) (A : Fin r → ℝ) (t : ℝ)
    (S : Finset (Fin r)) (N : Fin r → ℕ) :
    (∏ l ∈ S, Complex.exp ((A l : ℂ) * (-(t : ℂ) + c)) ^ N l) = Complex.exp (c * ∑ l ∈ S,
      (A l : ℂ) * (N l : ℂ)) * Complex.exp (-((∑ l ∈ S, A l * (N l : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
  have h1 : ∀ l ∈ S, Complex.exp ((A l : ℂ) * (-(t : ℂ) + c)) ^ N l = Complex.exp (c *
      ((A l : ℂ) * (N l : ℂ)) + -((A l : ℂ) * (N l : ℂ) * (t : ℂ))) :=
    fun l _ ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [Finset.prod_congr rfl h1, ← Complex.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib, ← Finset.sum_mul, Complex.exp_add]; congr 2; push_cast; ring

private lemma integrableOn_rpow_mul_exp_neg_Ioi {a b : ℝ} (ha : -1 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-b * t)) (Set.Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow ha zero_lt_one hb

private lemma integrableOn_const_mul_cpow_exp_neg {C : ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : 0 < w.re) : IntegrableOn (fun t : ℝ ↦ C * ((t : ℂ) ^ (w - 1) *
      Complex.exp (-(r : ℂ) * (t : ℂ)))) (Set.Ioi 0) :=
  Integrable.mono' ((integrableOn_rpow_mul_exp_neg_Ioi (a := w.re - 1) (b := r)
    (by linarith) hr).const_mul ‖C‖) ((continuousOn_const.mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr ht).mul (by fun_prop))).aestronglyMeasurable
      measurableSet_Ioi) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ht : 0 < t), Complex.sub_re,
      Complex.one_re, Complex.norm_exp, show (-(r : ℂ) * (t : ℂ)).re = -r * t by simp]; rfl)

private lemma integral_const_mul_cpow_exp_neg {C : ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : 0 < w.re) : (∫ t in Set.Ioi (0 : ℝ), C * ((t : ℂ) ^ (w - 1) *
      Complex.exp (-(r : ℂ) * (t : ℂ)))) = C * Complex.Gamma w / (r : ℂ) ^ w := by
  rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
      dsimp only; congr 2; ring : Set.EqOn _ (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) *
        Complex.exp (-((r : ℂ) * (t : ℂ)))) (Set.Ioi 0)),
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hw hr, one_div_ofReal_cpow hr w, Complex.cpow_neg,
    div_eq_mul_inv]; ring

private lemma exp_neg_sub_mul_genEulerKernel {r : ℕ} (x y : ℝ) (c : ℂ) (AC : Fin r → ℂ) (t : ℝ) :
    (Real.exp (-(x - y) * t) : ℂ) * genEulerKernel (y : ℂ) c AC (-t) =
      (Real.exp (-x * t) : ℂ) * genEulerKernel 0 c AC (-t) := by
  simp only [genEulerKernel_def, zero_mul, Complex.exp_zero, mul_one]
  rw [mul_div_assoc', mul_div_assoc']; congr 1
  rw [← mul_assoc, mul_right_comm _ ((2 : ℂ) ^ r), show (Real.exp (-(x - y) * t) : ℂ) *
    Complex.exp ((y : ℂ) * (-t : ℂ)) = (Real.exp (-x * t) : ℂ) by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring,
    mul_comm]

private lemma integrableOn_exp_neg_mul_cpow_genEulerKernel {r : ℕ} {x y : ℝ} {c : ℂ}
    {A : Fin r → ℝ} (hx : 0 < x) (hc_re : c.re ≤ 0) (hA : ∀ l : Fin r, 0 < A l)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-(x - y) * t) : ℂ) * (t : ℂ) ^ (s - 1) *
        genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t)) (Set.Ioi 0) := by
  let AC : Fin r → ℂ := fun l ↦ (A l : ℂ)
  have heq : Set.EqOn (fun t : ℝ ↦ (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
      genEulerKernel 0 c AC (-t)) (fun t : ℝ ↦ (Real.exp (-(x - y) * t) : ℂ) * (t : ℂ) ^ (s - 1) *
        genEulerKernel (y : ℂ) c AC (-t)) (Set.Ioi 0) := fun t _ ↦ by
    dsimp only; rw [mul_right_comm, ← exp_neg_sub_mul_genEulerKernel x y c AC t]; ring
  obtain ⟨K, _, hK⟩ := exists_norm_genEulerKernel_sub_taylor_le 0 le_rfl hA hc_re hc_ne
  refine IntegrableOn.congr_fun (Integrable.mono' ((integrableOn_rpow_mul_exp_neg_Ioi
    (a := s.re - 1) (b := x) (by linarith) hx).const_mul K) ((((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
      (Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr ht)).mul (continuousOn_genEulerKernel_neg hc_re hA 0
        Subset.rfl)).aestronglyMeasurable measurableSet_Ioi) ?_) heq measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hKt := hK t (ht : 0 < t).le
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hKt
  dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re, mul_comm K, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKt
    (Real.rpow_nonneg (ht : 0 < t).le _)) (Real.exp_pos _).le).trans_eq (by ring)

/-! ### 3. Repaired Hankel Keyhole Contour and Nonpositive Integers -/

section HankelKeyhole

/-- Lower-ray integrand on $[\delta, \infty)$ of the Hankel keyhole contour around $[0, \infty)$. -/
noncomputable def zetaHankelLowerRayIntegrand {r : ℕ} (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ)
    (t : ℝ) : ℂ := (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
  Complex.exp (Complex.I * Real.pi * s) * genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-t)

/-- Upper-ray integrand on $[\delta, \infty)$ of the Hankel keyhole contour around $[0, \infty)$. -/
noncomputable def zetaHankelUpperRayIntegrand {r : ℕ} (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ)
    (t : ℝ) : ℂ := -((Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
  Complex.exp (-(Complex.I * Real.pi * s)) * genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-t))

/-- Circular-arc integrand on $(0, 2\pi)$ of radius $\delta$ around $0$. -/
noncomputable def zetaHankelCircleIntegrand {r : ℕ} (δ : ℝ) (s : ℂ) (x : ℝ) (c : ℂ)
    (A : Fin r → ℝ) (θ : ℝ) : ℂ := Complex.I * Complex.exp (-(x : ℂ) * ((δ : ℂ) *
  Complex.exp (Complex.I * θ))) * (δ : ℂ) ^ s * Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi)) *
  genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-((δ : ℂ) * Complex.exp (Complex.I * θ)))

/-- Raw Hankel keyhole contour integral around $[0, \infty)$ (without $\Gamma(1 - s)$). -/
noncomputable def zetaHankelRawIntegral {r : ℕ} (δ : ℝ) (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) :
    ℂ := (2 * Real.pi * Complex.I)⁻¹ *
  ((∫ t in Set.Ici δ, zetaHankelUpperRayIntegrand s x c A t) +
    (∫ θ in (0 : ℝ)..(2 * Real.pi), zetaHankelCircleIntegrand δ s x c A θ) +
    (∫ t in Set.Ici δ, zetaHankelLowerRayIntegrand s x c A t))

/-- Full Hankel keyhole contour integral $\Gamma(1 - s) \cdot \mathrm{zetaHankelRawIntegral}$. -/
noncomputable def zetaHankelIntegral {r : ℕ} (δ : ℝ) (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) :
    ℂ := Complex.Gamma (1 - s) * zetaHankelRawIntegral δ s x c A

/-- Definitional formula for `zetaHankelLowerRayIntegrand`. -/
theorem zetaHankelLowerRayIntegrand_def {r : ℕ} (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) (t : ℝ) :
    zetaHankelLowerRayIntegrand s x c A t = (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
      Complex.exp (Complex.I * Real.pi * s) * genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-t) := rfl

/-- Definitional formula for `zetaHankelUpperRayIntegrand`. -/
theorem zetaHankelUpperRayIntegrand_def {r : ℕ} (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) (t : ℝ) :
    zetaHankelUpperRayIntegrand s x c A t = -((Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
      Complex.exp (-(Complex.I * Real.pi * s)) * genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-t)) := rfl

/-- Definitional formula for `zetaHankelCircleIntegrand`. -/
theorem zetaHankelCircleIntegrand_def {r : ℕ} (δ : ℝ) (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ)
    (θ : ℝ) : zetaHankelCircleIntegrand δ s x c A θ = Complex.I * Complex.exp (-(x : ℂ) *
      ((δ : ℂ) * Complex.exp (Complex.I * θ))) * (δ : ℂ) ^ s * Complex.exp (Complex.I * s *
        ((θ : ℂ) - Real.pi)) * genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-((δ : ℂ) *
          Complex.exp (Complex.I * θ))) := rfl

/-- Definitional formula for `zetaHankelRawIntegral`. -/
theorem zetaHankelRawIntegral_def {r : ℕ} (δ : ℝ) (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) :
    zetaHankelRawIntegral δ s x c A = (2 * Real.pi * Complex.I)⁻¹ *
      ((∫ t in Set.Ici δ, zetaHankelUpperRayIntegrand s x c A t) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), zetaHankelCircleIntegrand δ s x c A θ) +
        (∫ t in Set.Ici δ, zetaHankelLowerRayIntegrand s x c A t)) := rfl

/-- Definitional formula for `zetaHankelIntegral`. -/
theorem zetaHankelIntegral_def {r : ℕ} (δ : ℝ) (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) :
    zetaHankelIntegral δ s x c A = Complex.Gamma (1 - s) * zetaHankelRawIntegral δ s x c A := rfl

private lemma exp_I_mul_sub_exp_neg_I_mul (w : ℂ) : Complex.exp (Complex.I * w) -
    Complex.exp (-(Complex.I * w)) = 2 * Complex.I * Complex.sin w := by
  rw [Complex.sin, show -w * Complex.I = -(Complex.I * w) by ring, show w * Complex.I =
    Complex.I * w by ring]
  linear_combination -(Complex.exp (-(Complex.I * w)) - Complex.exp (Complex.I * w)) *
    Complex.I_mul_I

private lemma norm_exp_I_mul_sub_pi_le (s : ℂ) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 (2 * Real.pi)) :
    ‖Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi))‖ ≤ Real.exp (‖s‖ * Real.pi) := by
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    (norm_nonneg s)

private lemma integrableOn_exp_neg_mul_rpow_Ici {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t) * t ^ a) (Set.Ici δ) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-x * t) * t ^ a) (Set.Ici δ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hδ.trans_le ht).ne')
  have hdom := (integrableOn_rpow_mul_exp_neg_Ioi (a := max a 0) (b := x)
    (by linarith [le_max_right a 0]) hx).mono_set (Ioi_subset_Ioi zero_le_one)
  have hle : ∀ t : ℝ, 1 ≤ t → ‖Real.exp (-x * t) * t ^ a‖ ≤ t ^ max a 0 * Real.exp (-x * t) :=
    fun t ht1 ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg
        (zero_le_one.trans ht1) _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left a 0))
        (Real.exp_pos _).le
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · rw [← Set.Icc_union_Ioi_eq_Ici hδ1, integrableOn_union]
    exact ⟨(hcont.mono Icc_subset_Ici_self).integrableOn_Icc, hdom.mono' ((hcont.mono
      (Ioi_subset_Ici hδ1)).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hle t ht.le)⟩
  · exact (hdom.mono_set (Ici_subset_Ioi.mpr hδ1)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ici)
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
          exact hle t (hδ1.trans_le ht).le)

private noncomputable def hankelKernel {r : ℕ} (x : ℝ) (c : ℂ) (A : Fin r → ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(x : ℂ) * w) * genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-w)

private lemma exists_ball_poleFree {r : ℕ} {c : ℂ} {A : Fin r → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ w : ℂ, ‖w‖ ≤ δ → ∀ l : Fin r, 1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0) :
    ∃ R > δ, ∀ w ∈ Metric.ball (0 : ℂ) R, ∀ l : Fin r,
      1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0 := by
  obtain ⟨ε, hε0, hε⟩ := (isCompact_closedBall (0 : ℂ) δ).exists_thickening_subset_open
    (isOpen_iInter_of_finite fun l : Fin r ↦ isOpen_compl_singleton.preimage (by fun_prop))
    fun w hw ↦ Set.mem_iInter.mpr fun l ↦ hδ w (by simpa [Metric.mem_closedBall] using hw) l
  refine ⟨δ + ε, by linarith, fun w hw l ↦ ?_⟩; rcases le_or_gt ‖w‖ δ with hle | hlt
  · exact hδ w hle l
  · have hw0 : 0 < ‖w‖ := hδ0.trans_lt hlt; let z : ℂ := ((δ / ‖w‖ : ℝ) : ℂ) * w
    have hz_mem : z ∈ Metric.closedBall (0 : ℂ) δ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hw0.ne']
    have hdist : dist w z < ε := by
      rw [dist_eq_norm, show w - z = ((1 - δ / ‖w‖ : ℝ) : ℂ) * w by dsimp [z]; push_cast; ring,
        norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hw0).mpr hlt.le)),
        sub_mul, one_mul, div_mul_cancel₀ _ hw0.ne']
      linarith [show ‖w‖ < δ + ε by simpa [Metric.mem_ball, dist_zero_right] using hw]
    exact Set.mem_iInter.mp (hε (Metric.mem_thickening_iff.mpr ⟨z, hz_mem, hdist⟩)) l

private lemma hankelKernel_differentiableOn {r : ℕ} (x : ℝ) (c : ℂ) (A : Fin r → ℝ) {R : ℝ}
    (hR : ∀ w ∈ Metric.ball (0 : ℂ) R, ∀ l : Fin r, 1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0) :
    DifferentiableOn ℂ (hankelKernel x c A) (Metric.ball 0 R) := fun w hw ↦ by
  have hden : (∏ l : Fin r, (1 - Complex.exp ((A l : ℂ) * (-w + c)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ by
      have h := hR w hw l; rwa [show -(A l : ℂ) * (w - c) = (A l : ℂ) * (-w + c) by ring] at h
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ ∏ l : Fin r,
      (1 - Complex.exp ((A l : ℂ) * (-z + c)))) w := (HasDerivAt.fun_finsetProd fun l _ ↦
    (((((hasDerivAt_id w).neg.add_const c).const_mul (A l : ℂ)).cexp).const_sub 1)).differentiableAt
  refine ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (-(x : ℂ) * z) *
      ((2 : ℂ) ^ r * Complex.exp ((0 : ℂ) * (-z)))) w).div h2 hden).differentiableWithinAt.congr
    (fun _ _ ↦ by simp [hankelKernel, genEulerKernel_def, mul_div_assoc])
    (by simp [hankelKernel, genEulerKernel_def, mul_div_assoc])

private lemma hankelKernel_continuousOn_Ici {r : ℕ} {δ x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hδ : 0 < δ) (hc_re : c.re ≤ 0) (hA : ∀ l : Fin r, 0 < A l) :
    ContinuousOn (fun t : ℝ ↦ hankelKernel x c A t) (Set.Ici δ) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
    (continuousOn_genEulerKernel_neg hc_re hA 0 (Ici_subset_Ioi.mpr hδ))

private lemma integrableOn_hankelRay {r : ℕ} {δ x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hδ : 0 < δ) (hx : 0 < x) (hA : ∀ l : Fin r, 0 < A l) (hc_re : c.re ≤ 0)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * hankelKernel x c A t) (Set.Ici δ) := by
  obtain ⟨K, _, hK⟩ := exists_norm_genEulerKernel_sub_taylor_le 0 le_rfl hA hc_re hc_ne
  refine Integrable.mono' ((integrableOn_exp_neg_mul_rpow_Ici hδ hx (s.re - 1)).const_mul K)
    (((Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
      Complex.ofReal_mem_slitPlane.mpr (hδ.trans_le ht)).mul
      (hankelKernel_continuousOn_Ici hδ hc_re hA)).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht_pos : 0 < t := hδ.trans_le ht; have hKt := hK t ht_pos.le
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hKt
  rw [hankelKernel, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
    Complex.sub_re, Complex.one_re, Complex.norm_exp, show (-(x : ℂ) * (t : ℂ)).re = -x * t by simp,
    mul_comm K, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKt (Real.exp_pos _).le)
    (Real.rpow_nonneg ht_pos.le _)).trans_eq (by ring)

/-- Branch-jump sine plus circle representation for `zetaHankelRawIntegral`. -/
theorem zetaHankelRawIntegral_eq_sin_add_circle {r : ℕ} {δ x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hδ : 0 < δ) (hx : 0 < x) (hA : ∀ l : Fin r, 0 < A l) (hc_re : c.re ≤ 0)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) (s : ℂ) :
    zetaHankelRawIntegral δ s x c A = Complex.sin (Real.pi * s) / Real.pi *
        (∫ t in Set.Ici δ, (t : ℂ) ^ (s - 1) * ((Real.exp (-x * t) : ℂ) *
          genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-t))) +
      (δ : ℂ) ^ s / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(x : ℂ) *
        ((δ : ℂ) * Complex.exp (Complex.I * θ))) * genEulerKernel 0 c (fun l ↦ (A l : ℂ))
          (-((δ : ℂ) * Complex.exp (Complex.I * θ))) *
        Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi)) := by
  have hker_eq : ∀ t : ℝ, (Real.exp (-x * t) : ℂ) * genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-t) =
      hankelKernel x c A t := fun t ↦ by
    dsimp [hankelKernel]; rw [Complex.ofReal_exp]; push_cast; rfl
  simp_rw [hker_eq]; have hint := integrableOn_hankelRay hδ hx hA hc_re hc_ne s
  rw [zetaHankelRawIntegral_def, add_right_comm, ← integral_add
    (IntegrableOn.congr_fun (hint.mul_const _).neg (fun t _ ↦ by
      dsimp [zetaHankelUpperRayIntegrand, hankelKernel]; rw [Complex.ofReal_exp]; push_cast; ring)
      measurableSet_Ici) (IntegrableOn.congr_fun (hint.mul_const _) (fun t _ ↦ by
      dsimp [zetaHankelLowerRayIntegrand, hankelKernel]; rw [Complex.ofReal_exp]; push_cast; ring)
      measurableSet_Ici)]
  simp_rw [fun t : ℝ ↦ show zetaHankelUpperRayIntegrand s x c A t +
      zetaHankelLowerRayIntegrand s x c A t = 2 * Complex.I * Complex.sin (Real.pi * s) *
        ((t : ℂ) ^ (s - 1) * hankelKernel x c A t) from by
    dsimp [zetaHankelUpperRayIntegrand, zetaHankelLowerRayIntegrand]
    rw [← hker_eq, ← sub_eq_neg_add]
    have hsin := exp_I_mul_sub_exp_neg_I_mul ((Real.pi : ℂ) * s)
    rw [← mul_assoc Complex.I (Real.pi : ℂ) s] at hsin
    linear_combination ((Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
      genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-t)) * hsin,
    integral_const_mul, show (∫ θ in (0 : ℝ)..(2 * Real.pi),
        zetaHankelCircleIntegrand δ s x c A θ) = Complex.I * (δ : ℂ) ^ s *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), hankelKernel x c A ((δ : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi)) from by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp [zetaHankelCircleIntegrand, hankelKernel]; ring, hankelKernel]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero; field_simp

private lemma differentiable_hankelRayIntegral {r : ℕ} {δ x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hδ : 0 < δ) (hx : 0 < x) (hA : ∀ l : Fin r, 0 < A l) (hc_re : c.re ≤ 0)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ t in Set.Ici δ, (t : ℂ) ^ (s - 1) * hankelKernel x c A t) := by
  intro s₀; obtain ⟨K, _, hK⟩ := exists_norm_genEulerKernel_sub_taylor_le 0 le_rfl hA hc_re hc_ne
  let B : ℝ := |s₀.re - 1| + 1
  let bound : ℝ → ℝ := fun t ↦ K * (Real.exp (-x * t) * (|Real.log δ| + t) * (t ^ (-B) + t ^ B))
  have hb_int : IntegrableOn bound (Set.Ici δ) := IntegrableOn.congr_fun
    ((((((integrableOn_exp_neg_mul_rpow_Ici hδ hx (-B)).const_mul |Real.log δ|).add
      ((integrableOn_exp_neg_mul_rpow_Ici hδ hx B).const_mul |Real.log δ|)).add
      (integrableOn_exp_neg_mul_rpow_Ici hδ hx (1 - B))).add
      (integrableOn_exp_neg_mul_rpow_Ici hδ hx (1 + B))).const_mul K) (fun t ht ↦ by
        have ht0 : 0 < t := hδ.trans_le ht
        have hp1 : t * t ^ (-B) = t ^ (1 - B) := by
          rw [sub_eq_add_neg, Real.rpow_add ht0 1 (-B), Real.rpow_one]
        have hp2 : t * t ^ B = t ^ (1 + B) := by rw [Real.rpow_add ht0 1 B, Real.rpow_one]
        dsimp only [bound, Pi.add_apply]
        linear_combination -K * Real.exp (-x * t) * hp1 - K * Real.exp (-x * t) * hp2)
      measurableSet_Ici
  refine differentiableOn_cpow_mul_integral measurableSet_Ici (fun _ ht ↦ hδ.trans_le ht)
    (hankelKernel_continuousOn_Ici hδ hc_re hA) zero_lt_one
    (integrableOn_hankelRay hδ hx hA hc_re hc_ne s₀) hb_int fun t ht s hs ↦ ?_
  have ht0 : 0 < t := hδ.trans_le ht; have hs_dist := abs_re_sub_le_of_mem_ball hs
  have hlog : |Real.log t| ≤ |Real.log δ| + t := by
    rcases le_or_gt t 1 with h | h
    · rw [abs_of_nonpos (Real.log_nonpos ht0.le h)]
      linarith [neg_le_neg (Real.log_le_log hδ ht), le_abs_self (-Real.log δ), abs_neg (Real.log δ)]
    · rw [abs_of_nonneg (Real.log_nonneg h.le)]
      linarith [Real.log_le_sub_one_of_pos ht0, abs_nonneg (Real.log δ)]
  have hB_le : |s.re - 1| ≤ B := abs_le.mpr ⟨by
    have := (abs_le.mp hs_dist).1; have := neg_abs_le (s₀.re - 1); dsimp [B]; linarith, by
    have := (abs_le.mp hs_dist).2; have := le_abs_self (s₀.re - 1); dsimp [B]; linarith⟩
  have hrpow : t ^ (s.re - 1) ≤ t ^ (-B) + t ^ B := by
    rcases le_or_gt t 1 with h | h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht0 h (by
        linarith [(abs_le.mp hB_le).1])) (Real.rpow_nonneg ht0.le B)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht0.le (-B))
        (Real.rpow_le_rpow_of_exponent_le h.le (by linarith [(abs_le.mp hB_le).2]))
  have hKt := hK t ht0.le; simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
    mul_one] at hKt; rw [hankelKernel, norm_mul, Complex.norm_exp,
    show (-(x : ℂ) * (t : ℂ)).re = -x * t by simp]
  calc |Real.log t| * (t ^ (s.re - 1) * (Real.exp (-x * t) *
          ‖genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-t)‖))
      ≤ (|Real.log δ| + t) * ((t ^ (-B) + t ^ B) * (Real.exp (-x * t) * K)) := by gcongr; exact hKt
    _ = bound t := by dsimp [bound]; ring

private lemma differentiable_hankelCircleFactor {r : ℕ} {δ x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hδ0 : 0 ≤ δ)
    (hδ : ∀ w : ℂ, ‖w‖ ≤ δ → ∀ l : Fin r, 1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      hankelKernel x c A ((δ : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi))) := fun s₀ ↦ by
  obtain ⟨R, hRδ, hR⟩ := exists_ball_poleFree hδ0 hδ
  have hker_cont : Continuous (fun θ : ℝ ↦ hankelKernel x c A ((δ : ℂ) *
      Complex.exp (Complex.I * θ))) := (hankelKernel_differentiableOn x c A hR).continuousOn
    |>.comp_continuous (by fun_prop) fun θ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_of_nonneg hδ0,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hRδ
  obtain ⟨BF, hBF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    hker_cont.norm.continuousOn
  let F : ℂ → ℝ → ℂ := fun s θ ↦ hankelKernel x c A ((δ : ℂ) * Complex.exp (Complex.I * θ)) *
    Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi))
  let F' : ℂ → ℝ → ℂ := fun s θ ↦ Complex.I * ((θ : ℂ) - Real.pi) * F s θ
  let B : ℝ := Real.pi * (max 0 BF * Real.exp ((‖s₀‖ + 1) * Real.pi))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds s₀ zero_lt_one) (Eventually.of_forall fun _ ↦
      (hker_cont.mul (by fun_prop)).aestronglyMeasurable) ((hker_cont.mul
        (by fun_prop)).intervalIntegrable 0 (2 * Real.pi))
    (by dsimp [F']; fun_prop : Continuous (F' s₀)).aestronglyMeasurable (by
      refine Eventually.of_forall fun θ hθ s hs ↦ ?_
      rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
      have hθ_abs : |θ - Real.pi| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have h := norm_sub_le s₀ (s₀ - s); rw [sub_sub_cancel] at h
        have hball : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        linarith [norm_sub_rev s₀ s]
      have hker_le := (hBF ⟨θ, ⟨hθ.1.le, hθ.2⟩, rfl⟩).trans (le_max_right 0 BF)
      have hexp_le := (norm_exp_I_mul_sub_pi_le s hθ).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hs_norm Real.pi_pos.le))
      dsimp only [F', F, B]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.ofReal_sub]; gcongr)
    intervalIntegrable_const (Eventually.of_forall fun θ _ s _ ↦
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_id s).const_mul
        Complex.I).mul_const ((θ : ℂ) - Real.pi) : HasDerivAt (fun w : ℂ ↦ Complex.I * w *
          ((θ : ℂ) - Real.pi)) (Complex.I * ((θ : ℂ) - Real.pi)) s).cexp.const_mul _
        |>.congr_deriv (by dsimp only [F', F]; ring))).2.differentiableAt

/-- For $\delta > 0$ avoiding poles on $|w| \le \delta$, `zetaHankelRawIntegral δ · x c A`
is entire on $\mathbb{C}$. -/
theorem differentiable_zetaHankelRawIntegral {r : ℕ} {δ x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hδ : 0 < δ) (hx : 0 < x) (hA : ∀ l : Fin r, 0 < A l) (hc_re : c.re ≤ 0)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1)
    (hδ_pole : ∀ w : ℂ, ‖w‖ ≤ δ → ∀ l : Fin r, 1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ zetaHankelRawIntegral δ s x c A) := by
  rw [show (fun s : ℂ ↦ zetaHankelRawIntegral δ s x c A) = fun s : ℂ ↦
      Complex.sin (Real.pi * s) / Real.pi * (∫ t in Set.Ici δ, (t : ℂ) ^ (s - 1) *
        hankelKernel x c A t) + (δ : ℂ) ^ s / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          hankelKernel x c A ((δ : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * s *
            ((θ : ℂ) - Real.pi)) from funext fun s ↦ by
    rw [zetaHankelRawIntegral_eq_sin_add_circle hδ hx hA hc_re hc_ne s]
    simp_rw [hankelKernel, Complex.ofReal_exp]; push_cast; rfl]
  exact (((differentiable_id.const_mul (Real.pi : ℂ)).csin.div_const (Real.pi : ℂ)).mul
    (differentiable_hankelRayIntegral hδ hx hA hc_re hc_ne)).add
    (((differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hδ.ne'))).div_const
      (2 * Real.pi)).mul (differentiable_hankelCircleFactor hδ.le hδ_pole))

private lemma integral_Ioc_add_Ici {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Ici a)) :
    (∫ t in a..b, g t) + (∫ t in Set.Ici b, g t) = ∫ t in Set.Ici a, g t := by
  have hg_ioi := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hg
  rw [intervalIntegral.integral_of_le hab, integral_Ici_eq_integral_Ioi,
    integral_Ici_eq_integral_Ioi, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg_ioi.mono_set Ioc_subset_Ioi_self) (hg_ioi.mono_set (Ioi_subset_Ioi hab)),
    Ioc_union_Ioi_eq_Ioi hab]

private lemma hasDerivAt_hankelRayIntegral_radius {r : ℕ} {x u₀ : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hu₀ : 0 < u₀) (hx : 0 < x) (hA : ∀ l : Fin r, 0 < A l) (hc_re : c.re ≤ 0)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) (s : ℂ) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in Set.Ici u, (t : ℂ) ^ (s - 1) * hankelKernel x c A t)
      (-((u₀ : ℂ) ^ (s - 1) * hankelKernel x c A u₀)) u₀ := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * hankelKernel x c A t
  let a : ℝ := u₀ / 2; have ha0 : 0 < a := half_pos hu₀; have hau₀ : a < u₀ := half_lt_self hu₀
  have hg_int := integrableOn_hankelRay (x := x) (c := c) (A := A) ha0 hx hA hc_re hc_ne s
  have hg_ioi := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hg_int
  have hcont_at : ContinuousAt g u₀ :=
    ((ContinuousOn.continuousAt (Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
      Complex.ofReal_mem_slitPlane.mpr (ha0.trans_le ht)) (Ici_mem_nhds hau₀)).mul
      ((hankelKernel_continuousOn_Ici (x := x) ha0 hc_re hA).continuousAt (Ici_mem_nhds hau₀)))
  have hd_int := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hau₀.le).mpr
      (hg_ioi.mono_set Ioc_subset_Ioi_self))
    ⟨Set.Ioi a, Ioi_mem_nhds hau₀, hg_ioi.aestronglyMeasurable⟩ hcont_at
  refine (hd_int.const_sub (∫ t in Set.Ici a, g t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hau₀] with u hu
  exact eq_sub_iff_add_eq'.mpr (integral_Ioc_add_Ici hu.le hg_int)

private lemma hasDerivAt_hankelCircle_radius {r : ℕ} (x : ℝ) {R u₀ : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hu₀ : u₀ ∈ Set.Ioo 0 R)
    (hR : ∀ w ∈ Metric.ball (0 : ℂ) R, ∀ l : Fin r, 1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0)
    (s : ℂ) : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ s / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      hankelKernel x c A ((u : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * s *
        ((θ : ℂ) - Real.pi))) (Complex.sin (Real.pi * s) / Real.pi * ((u₀ : ℂ) ^ (s - 1) *
          hankelKernel x c A u₀)) u₀ := by
  let F := hankelKernel x c A; have hF_diff := hankelKernel_differentiableOn x c A hR
  have hF_ana := hF_diff.analyticOnNhd Metric.isOpen_ball
  let a : ℝ := u₀ / 2; let b : ℝ := (u₀ + R) / 2; let Iab : Set ℝ := Set.Icc a b
  have ha0 : 0 < a := half_pos hu₀.1; have hab : a < u₀ := half_lt_self hu₀.1
  have hub : u₀ < b := by dsimp [b]; linarith [hu₀.2]
  have hbR : b < R := by dsimp [b]; linarith [hu₀.2]
  let Φ : ℝ → ℝ → ℂ := fun u θ ↦ (u : ℂ) ^ s * F ((u : ℂ) * Complex.exp (Complex.I * θ)) *
    Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi))
  let Φ' : ℝ → ℝ → ℂ := fun u θ ↦ (s * (u : ℂ) ^ (s - 1) * F ((u : ℂ) * Complex.exp (Complex.I * θ))
    + (u : ℂ) ^ s * deriv F ((u : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)) *
    Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi))
  suffices HasDerivAt (fun u : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ u θ)
      (Complex.sin (Real.pi * s) / Real.pi * ((u₀ : ℂ) ^ (s - 1) * F u₀)) u₀ from
    this.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only [Φ]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring)
  have hmem : ∀ u ∈ Iab, ∀ θ : ℝ, (u : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.ball 0 R :=
    fun u hu θ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_of_nonneg (ha0.le.trans hu.1),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hu.2.trans_lt hbR
  have hΦ_cont : ∀ u ∈ Iab, Continuous (Φ u) := fun u hu ↦ (continuous_const.mul
    (hF_ana.continuousOn.comp_continuous (by fun_prop) (hmem u hu))).mul (by fun_prop)
  have hΦ'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ' p.1 p.2) (Iab ×ˢ uIcc 0 (2 * Real.pi)) := by
    have hmap : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (Complex.I * p.2))
        (Iab ×ˢ uIcc 0 (2 * Real.pi)) (Metric.ball 0 R) := fun p hp ↦ hmem p.1 hp.1 p.2
    have hcp : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (Iab ×ˢ uIcc 0 (2 * Real.pi)) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have hslit : ∀ p ∈ Iab ×ˢ uIcc (0 : ℝ) (2 * Real.pi), (p.1 : ℂ) ∈ Complex.slitPlane :=
      fun p hp ↦ Complex.ofReal_mem_slitPlane.mpr (ha0.trans_le hp.1.1)
    exact (((continuousOn_const.mul (hcp.cpow_const hslit)).mul (hF_ana.continuousOn.comp
      (by fun_prop) hmap)).add (((hcp.cpow_const hslit).mul (hF_ana.deriv.continuousOn.comp
        (by fun_prop) hmap)).mul (by fun_prop))).mul (by fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_uIcc).bddAbove_image hΦ'_cont.norm
  have hΦ'_u₀ : ContinuousOn (Φ' u₀) (uIcc 0 (2 * Real.pi)) := hΦ'_cont.comp
    (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨⟨hab.le, hub.le⟩, hθ⟩
  let Ψ : ℝ → ℂ := fun θ ↦ -Complex.I * (u₀ : ℂ) ^ (s - 1) *
    (F ((u₀ : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi)))
  have hdΨ : ∀ θ : ℝ, HasDerivAt Ψ (Φ' u₀ θ) θ := fun θ ↦ by
    have hd_w : HasDerivAt (fun t : ℝ ↦ (u₀ : ℂ) * Complex.exp (Complex.I * t))
        ((u₀ : ℂ) * Complex.exp (Complex.I * θ) * Complex.I) θ := (((by simpa using
          ((hasDerivAt_id (θ : ℂ)).const_mul Complex.I).comp_ofReal : HasDerivAt (fun t : ℝ ↦
            Complex.I * (t : ℂ)) Complex.I θ).cexp).const_mul (u₀ : ℂ)).congr_deriv (by ring)
    have hd_F0 := (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hmem u₀ ⟨hab.le, hub.le⟩ θ))).hasDerivAt
    have hd_F : HasDerivAt (fun t : ℝ ↦ F ((u₀ : ℂ) * Complex.exp (Complex.I * t)))
        (deriv F ((u₀ : ℂ) * Complex.exp (Complex.I * θ)) *
          ((u₀ : ℂ) * Complex.exp (Complex.I * θ) * Complex.I)) θ := by
      refine (((hd_F0.hasFDerivAt.restrictScalars ℝ).comp θ
        hd_w.hasFDerivAt).hasDerivAt).congr_deriv ?_; simp [smul_eq_mul]; ring
    have hd_e : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * s * ((t : ℂ) - Real.pi)))
        (Complex.exp (Complex.I * s * ((θ : ℂ) - Real.pi)) * (Complex.I * s)) θ := (by simpa using
          (((hasDerivAt_id (θ : ℂ)).sub_const (Real.pi : ℂ)).const_mul
            (Complex.I * s)).comp_ofReal : HasDerivAt (fun t : ℝ ↦
              Complex.I * s * ((t : ℂ) - Real.pi)) (Complex.I * s) θ).cexp
    refine ((hd_F.mul hd_e).const_mul (-Complex.I * (u₀ : ℂ) ^ (s - 1))).congr_deriv ?_
    dsimp only [Φ']; rw [← show (u₀ : ℂ) ^ (s - 1) * (u₀ : ℂ) = (u₀ : ℂ) ^ s by
      nth_rw 2 [← Complex.cpow_one (u₀ : ℂ)]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu₀.1.ne')]; congr 1; ring]
    linear_combination -((u₀ : ℂ) ^ (s - 1) * (u₀ : ℂ) * deriv F ((u₀ : ℂ) *
      Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) + s * (u₀ : ℂ) ^ (s - 1) *
      F ((u₀ : ℂ) * Complex.exp (Complex.I * θ))) * Complex.exp (Complex.I * s *
        ((θ : ℂ) - Real.pi)) * Complex.I_mul_I
  rw [← show (2 * (Real.pi : ℂ))⁻¹ * (Ψ (2 * Real.pi) - Ψ 0) = Complex.sin (Real.pi * s) / Real.pi
      * ((u₀ : ℂ) ^ (s - 1) * F u₀) from by
    dsimp only [Ψ]; rw [show Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 by rw [show
        Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I], show Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 by simp,
      mul_one, show Complex.exp (Complex.I * s * (((2 * Real.pi : ℝ) : ℂ) - Real.pi)) =
        Complex.exp (Complex.I * (Real.pi * s)) by congr 1; push_cast; ring, show Complex.exp
        (Complex.I * s * (((0 : ℝ) : ℂ) - Real.pi)) = Complex.exp (-(Complex.I * (Real.pi * s)))
        by congr 1; push_cast; ring, show -Complex.I * (u₀ : ℂ) ^ (s - 1) * (F u₀ * Complex.exp
        (Complex.I * (Real.pi * s))) - -Complex.I * (u₀ : ℂ) ^ (s - 1) * (F u₀ * Complex.exp
        (-(Complex.I * (Real.pi * s)))) = -Complex.I * ((u₀ : ℂ) ^ (s - 1) * F u₀) *
        (Complex.exp (Complex.I * (Real.pi * s)) - Complex.exp (-(Complex.I * (Real.pi * s)))) by
        ring, exp_I_mul_sub_exp_neg_I_mul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp; rw [Complex.I_sq]; ring,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hdΨ θ) hΦ'_u₀.intervalIntegrable]
  refine HasDerivAt.const_mul _ (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ B) (Icc_mem_nhds hab hub)
    (by filter_upwards [Icc_mem_nhds hab hub] with u hu; exact (hΦ_cont u hu).aestronglyMeasurable)
    ((hΦ_cont u₀ ⟨hab.le, hub.le⟩).intervalIntegrable 0 (2 * Real.pi)) ((hΦ'_u₀.mono
      uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc) (Eventually.of_forall fun θ hθ u
      hu ↦ hB ⟨(u, θ), ⟨hu, uIoc_subset_uIcc hθ⟩, rfl⟩) intervalIntegrable_const
    (Eventually.of_forall fun θ _ u hu ↦ ?_)).2
  have hd1 := (((hasDerivAt_id (u : ℂ)).cpow_const (c := s)
    (Complex.ofReal_mem_slitPlane.mpr (ha0.trans_le hu.1))).congr_deriv (mul_one _)).comp_ofReal
  have ht := (((hasDerivAt_id (u : ℂ)).mul_const
    (Complex.exp (Complex.I * θ))).comp_ofReal).congr_deriv (one_mul _)
  have hd_F0 := (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem u hu θ))).hasDerivAt
  have hd2 : HasDerivAt (fun t : ℝ ↦ F ((t : ℂ) * Complex.exp (Complex.I * θ)))
      (deriv F ((u : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)) u := by
    refine (((hd_F0.hasFDerivAt.restrictScalars ℝ).comp u ht.hasFDerivAt).hasDerivAt).congr_deriv
      ?_; simp [smul_eq_mul]; ring
  exact ((hd1.mul hd2).mul_const _).congr_deriv (by dsimp only [Φ', id_eq]; ring)

/-- Loop-radius invariance of `zetaHankelRawIntegral` for $0 < \delta_1 \le \delta_2$. -/
theorem zetaHankelRawIntegral_eq_of_le {r : ℕ} {δ₁ δ₂ x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (hx : 0 < x) (hA : ∀ l : Fin r, 0 < A l)
    (hc_re : c.re ≤ 0) (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1)
    (hδ₂ : ∀ w : ℂ, ‖w‖ ≤ δ₂ → ∀ l : Fin r, 1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0)
    (s : ℂ) : zetaHankelRawIntegral δ₁ s x c A = zetaHankelRawIntegral δ₂ s x c A := by
  have hδ₂_pos : 0 < δ₂ := hδ₁.trans_le hδ₁₂
  obtain ⟨R, hRδ₂, hR⟩ := exists_ball_poleFree hδ₂_pos.le hδ₂
  have hd : ∀ u ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt (fun t : ℝ ↦ zetaHankelRawIntegral t s x c A) 0 u := fun u hu ↦ by
    have h := ((hasDerivAt_hankelRayIntegral_radius hu.1 hx hA hc_re hc_ne s).const_mul
      (Complex.sin (Real.pi * s) / Real.pi)).add (hasDerivAt_hankelCircle_radius x hu hR s)
    rw [mul_neg, neg_add_cancel] at h; refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu.1] with t ht
    rw [zetaHankelRawIntegral_eq_sin_add_circle ht hx hA hc_re hc_ne s]
    simp_rw [hankelKernel, Complex.ofReal_exp]; push_cast; rfl
  refine Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo 0 R) (fun u hu ↦
    (hd u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ ?_)
    ⟨hδ₁, hδ₁₂.trans_lt hRδ₂⟩ ⟨hδ₂_pos, hRδ₂⟩
  rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hu) (hd u hu).differentiableAt,
    (hd u hu).hasFDerivAt.fderiv]; ext; simp

/-- Global identity: $(\Gamma(1 - s))^{-1} \zeta_E(s, x, c; A) = \mathrm{zetaHankelRawIntegral}$. -/
theorem inv_Gamma_one_sub_mul_genEulerZetaCont_eq_zetaHankelRawIntegral {r : ℕ} {δ x : ℝ}
    {c : ℂ} {A : Fin r → ℝ} (hδ : 0 < δ) (hx : 0 < x) (hA : ∀ l : Fin r, 0 < A l)
    (hc_re : c.re ≤ 0) (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1)
    (hδ_pole : ∀ w : ℂ, ‖w‖ ≤ δ → ∀ l : Fin r, 1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0)
    (s : ℂ) : (Complex.Gamma (1 - s))⁻¹ * genEulerZetaCont s x c A =
      zetaHankelRawIntegral δ s x c A := by
  let s₀ : ℂ := (r : ℂ) + 3 / 2
  refine (((Complex.differentiable_one_div_Gamma.comp ((differentiable_const 1).sub
    differentiable_id)).mul (differentiable_genEulerZetaCont hx hA hc_re
      hc_ne)).differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_zetaHankelRawIntegral hδ hx hA hc_re hc_ne
      hδ_pole).differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ s₀) ?_
    (Set.mem_univ s)
  filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
  have hw_dist : |w.re - ((r : ℝ) + 3 / 2)| < 1 / 4 := by
    rw [← show (w - s₀).re = w.re - ((r : ℝ) + 3 / 2) by dsimp [s₀]; simp]
    exact (Complex.abs_re_le_norm (w - s₀)).trans_lt (dist_eq_norm w s₀ ▸ Metric.mem_ball.mp hw)
  have hw_gt : (r : ℝ) < w.re := by linarith [(abs_lt.mp hw_dist).1]
  have hw_pos : 0 < w.re := lt_of_le_of_lt (Nat.cast_nonneg r) hw_gt
  have hsin_ne : Complex.sin (Real.pi * w) ≠ 0 := fun h0 ↦ by
    rw [mul_comm (Real.pi : ℂ)] at h0; rcases Complex.sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
    have hre : w.re = (k : ℝ) := by
      rw [mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hk, Complex.intCast_re]
    have : (r : ℤ) + 1 < k := by exact_mod_cast (by linarith [(abs_lt.mp hw_dist).1] :
      (r : ℝ) + 1 < (k : ℝ))
    have : k < (r : ℤ) + 2 := by exact_mod_cast (by linarith [(abs_lt.mp hw_dist).2] :
      (k : ℝ) < (r : ℝ) + 2)
    omega
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (w - 1) * hankelKernel x c A t
  have hg_int : IntegrableOn g (Set.Ioi 0) := IntegrableOn.congr_fun
    (integrableOn_exp_neg_mul_cpow_genEulerKernel (x := x) (y := 0) hx hc_re hA hc_ne hw_pos)
    (fun t _ ↦ by dsimp [g, hankelKernel]; rw [sub_zero, Complex.ofReal_exp]; push_cast; ring)
    measurableSet_Ioi
  have hray_lim : Tendsto (fun ε : ℝ ↦ ∫ t in Set.Ici ε, g t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioi 0, g t)) := Tendsto.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hε)] :
    (fun ε : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), (Set.Ici ε).indicator g t) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ∫ t in Set.Ici ε, g t)
    (tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖) (Eventually.of_forall
      fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici) (Eventually.of_forall
        fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self g t) hg_int.norm (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with ε hε
      exact (indicator_of_mem hε.le g).symm))
  have hcirc_lim : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ w / (2 * Real.pi) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), hankelKernel x c A ((ε : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (Complex.I * w * ((θ : ℂ) - Real.pi))) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨R', hRδ, hR'⟩ := exists_ball_poleFree hδ.le hδ_pole
    obtain ⟨B0, hB0⟩ := (isCompact_closedBall (0 : ℂ) δ).bddAbove_image
      ((hankelKernel_differentiableOn x c A hR').continuousOn.mono
        (Metric.closedBall_subset_ball hRδ)).norm
    let M0 : ℝ := max 0 B0 * Real.exp (‖w‖ * Real.pi)
    refine squeeze_zero_norm' (by
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), hankelKernel x c A ((ε : ℂ) *
          Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * w * ((θ : ℂ) - Real.pi))‖ ≤
          M0 * (2 * Real.pi) := (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ; rw [norm_mul]
        exact mul_le_mul ((hB0 ⟨_, by
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_of_nonneg hε.1.le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hε.2.le, rfl⟩).trans
          (le_max_right 0 B0)) (norm_exp_I_mul_sub_pi_le w hθ) (norm_nonneg _)
          (by positivity)).trans_eq (by
          rw [sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)])
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hε.1, norm_mul,
        Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
      exact (mul_le_mul_of_nonneg_left hint_le (div_nonneg (Real.rpow_nonneg hε.1.le _)
        (by positivity))).trans_eq (by field_simp [Real.pi_ne_zero]))
      (by simpa using ((Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot
        hw_pos)).congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; dsimp; rw
          [Real.rpow_def_of_pos hε, mul_comm])).mul_const M0 :
        Tendsto (fun ε : ℝ ↦ ε ^ w.re * M0) (𝓝[>] 0) (𝓝 0))
  have hcomb := (hray_lim.const_mul (Complex.sin (Real.pi * w) / Real.pi)).add hcirc_lim
  rw [add_zero] at hcomb
  have h_raw_eq := tendsto_nhds_unique ((tendsto_const_nhds (x :=
      zetaHankelRawIntegral δ w x c A)).congr' (by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact (zetaHankelRawIntegral_eq_of_le hε.1 hε.2.le hx hA hc_re hc_ne hδ_pole w).symm))
    (hcomb.congr' (by filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
                      rw [zetaHankelRawIntegral_eq_sin_add_circle hε.1 hx hA hc_re hc_ne w]
                      simp_rw [hankelKernel, Complex.ofReal_exp]; push_cast; rfl))
  have hgam_int : (∫ t in Set.Ioi (0 : ℝ), g t) = Complex.Gamma w * genEulerZeta w x c A := by
    rw [← setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
        dsimp [g, hankelKernel]; rw [Complex.ofReal_exp]; push_cast; ring : Set.EqOn (fun t : ℝ ↦
          (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (w - 1) * genEulerKernel 0 c (fun l ↦ (A l : ℂ))
            (-t)) g (Set.Ioi 0)), ← integral_Ioi_genEulerKernel_eq_genEulerZeta (s := w) hx hc_re
        hA hw_gt, ← mul_assoc, mul_inv_cancel₀ (gamma_ne_zero_of_re_pos hw_pos), one_mul]
  dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
  rw [h_raw_eq, hgam_int, ← mul_assoc, show Complex.sin (Real.pi * w) / Real.pi * Complex.Gamma w
    = (Complex.Gamma (1 - w))⁻¹ from eq_inv_of_mul_eq_one_left (by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [mul_assoc, Complex.Gamma_mul_Gamma_one_sub w]; field_simp [hpi, hsin_ne]),
    genEulerZetaCont_eq_genEulerZeta hx hA hc_re hc_ne hw_gt]

/-- Hankel keyhole contour representation of `genEulerZetaCont` for
$s \notin \mathbb{Z}_{\ge 1}$. -/
theorem lemma1_hankel_representation {r : ℕ} {δ x : ℝ} {c : ℂ} {A : Fin r → ℝ} {s : ℂ}
    (hx : 0 < x) (hc_re : c.re ≤ 0) (hA : ∀ l : Fin r, 0 < A l)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) (hδ : 0 < δ)
    (hδ_pole : ∀ w : ℂ, ‖w‖ ≤ δ → ∀ l : Fin r, 1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0)
    (hs : ∀ n : ℕ, s ≠ (n : ℂ) + 1) :
    genEulerZetaCont s x c A = zetaHankelIntegral δ s x c A := by
  have hG : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦
    hs n (by linear_combination -hn)
  rw [zetaHankelIntegral_def, ← inv_Gamma_one_sub_mul_genEulerZetaCont_eq_zetaHankelRawIntegral
    hδ hx hA hc_re hc_ne hδ_pole s, ← mul_assoc, mul_inv_cancel₀ hG, one_mul]

/-- Evaluation at nonpositive integers: $\zeta_E(-k, x, c; A) = E_k(x, c; A)$. -/
theorem lemma2_neg_nat {r : ℕ} (k : ℕ) {x : ℝ} {c : ℂ} {A : Fin r → ℝ} (hx : 0 < x)
    (hc_re : c.re ≤ 0) (hA : ∀ l : Fin r, 0 < A l)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) : genEulerZetaCont (-(k : ℂ)) x c A =
      (genEulerPoly c (fun l ↦ (A l : ℂ)) k).eval (x : ℂ) := by
  rw [← taylorSubtractedMellin_eq_genEulerZetaCont (k + 1) le_rfl hx hA hc_re hc_ne (by simp),
    taylorSubtractedMellin_def, Complex.Gamma_neg_nat_eq_zero k, inv_zero, zero_mul, add_zero,
    eval_genEulerPoly]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [neg_neg, Ring.choose_natCast, Complex.ofReal_zero, eval_genEulerPoly_zero, sub_zero,
      ← Complex.cpow_natCast, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

end HankelKeyhole

/-! ### 4. Exact Principle of Inclusion–Exclusion Identity on $\mathbb{C}$ -/

section PIEIdentity

private lemma one_sub_mul_sum_range {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    (1 - y) * ∑ m ∈ Finset.range n, y ^ m = 1 - y ^ n := by
  have h := geom_sum_mul y n; linear_combination -h

/-- Exact multivariable Inclusion–Exclusion identity on all of $\mathbb{C}$. -/
theorem genEulerZetaCont_pie_identity {r : ℕ} (N : Fin r → ℕ) {x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hx : 0 < x) (hc_re : c.re ≤ 0) (hA : ∀ l : Fin r, 0 < A l)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) (s : ℂ) :
    ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
        Complex.exp (c * ∑ l : Fin r, (A l : ℂ) * (M l : ℂ)) /
          ((∑ l : Fin r, A l * (M l : ℝ)) + x : ℂ) ^ s =
      (2 : ℂ)⁻¹ ^ r * ∑ S : Finset (Fin r), (-1 : ℂ) ^ S.card *
        Complex.exp (c * ∑ l ∈ S, (A l : ℂ) * ((N l : ℂ) + 1)) *
        genEulerZetaCont s (x + ∑ l ∈ S, A l * ((N l : ℝ) + 1)) c A := by
  classical
  let AC : Fin r → ℂ := fun l ↦ (A l : ℂ)
  let yS : Finset (Fin r) → ℝ := fun S ↦ x + ∑ l ∈ S, A l * ((N l : ℝ) + 1)
  have hyS_pos : ∀ S : Finset (Fin r), 0 < yS S := fun S ↦ by
    linarith [Finset.sum_nonneg (s := S) fun l _ ↦ mul_nonneg (hA l).le (by positivity :
      (0 : ℝ) ≤ (N l : ℝ) + 1)]
  have hLHS : Differentiable ℂ (fun w : ℂ ↦ ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦
      Finset.range (N l + 1)), Complex.exp (c * ∑ l, AC l * (M l : ℂ)) / ((∑ l : Fin r, A l *
        (M l : ℝ)) + x : ℂ) ^ w) := Differentiable.fun_sum fun M _ ↦ by
    simp_rw [div_eq_mul_inv, ← Complex.cpow_neg]
    exact Differentiable.const_mul ((differentiable_id.neg).const_cpow (Or.inl (by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (denom_pos_of_pos hx hA M).ne'))) _
  have hRHS : Differentiable ℂ (fun w : ℂ ↦ (2 : ℂ)⁻¹ ^ r * ∑ S : Finset (Fin r), (-1 : ℂ) ^
      S.card * Complex.exp (c * ∑ l ∈ S, AC l * ((N l : ℂ) + 1)) * genEulerZetaCont w (yS S) c A) :=
    Differentiable.const_mul (Differentiable.fun_sum fun S _ ↦
      (differentiable_genEulerZetaCont (hyS_pos S) hA hc_re hc_ne).const_mul _) _
  refine (hLHS.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hRHS.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ (1 : ℂ)) ?_
    (Set.mem_univ s)
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
  have hw_pos : 0 < w.re := by
    have h1 := abs_re_sub_le_of_mem_ball hw; rw [Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
  have hker_int : ∀ y : ℝ, 0 < y → IntegrableOn (fun t : ℝ ↦ (Real.exp (-y * t) : ℂ) *
      (t : ℂ) ^ (w - 1) * genEulerKernel 0 c AC (-t)) (Set.Ioi 0) := fun y hy ↦ by
    simpa only [Complex.ofReal_zero, sub_zero] using
      integrableOn_exp_neg_mul_cpow_genEulerKernel (x := y) (y := 0) hy hc_re hA hc_ne hw_pos
  have hcont_S : ∀ S : Finset (Fin r), genEulerZetaCont w (yS S) c A = (Complex.Gamma w)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-yS S * t) : ℂ) * (t : ℂ) ^ (w - 1) *
        genEulerKernel 0 c AC (-t) := fun S ↦ by
    simpa [taylorSubtractedMellin_def, sub_zero] using (taylorSubtractedMellin_eq_genEulerZetaCont
      0 le_rfl (hyS_pos S) hA hc_re hc_ne (by simpa using hw_pos)).symm
  rw [eq_comm]; simp_rw [hcont_S, ← mul_assoc]; rw [Finset.mul_sum]; simp_rw [← mul_assoc,
    ← integral_const_mul]; rw [← integral_finsetSum _ fun S _ ↦ ((hker_int (yS S)
    (hyS_pos S)).const_mul _)]
  let denom : (Fin r → ℕ) → ℝ := fun M ↦ (∑ l : Fin r, A l * (M l : ℝ)) + x
  rw [show (∫ t in Set.Ioi (0 : ℝ), ∑ S : Finset (Fin r), ((2 : ℂ)⁻¹ ^ r * (-1 : ℂ) ^ S.card *
      Complex.exp (c * ∑ l ∈ S, AC l * ((N l : ℂ) + 1)) * (Complex.Gamma w)⁻¹) *
      ((Real.exp (-yS S * t) : ℂ) * (t : ℂ) ^ (w - 1) * genEulerKernel 0 c AC (-t))) =
    ∫ t in Set.Ioi (0 : ℝ), ∑ M ∈ Fintype.piFinset (fun l : Fin r ↦ Finset.range (N l + 1)),
      (Complex.exp (c * ∑ l : Fin r, AC l * (M l : ℂ)) * (Complex.Gamma w)⁻¹) *
        ((t : ℂ) ^ (w - 1) * Complex.exp (-((denom M : ℝ) : ℂ) * (t : ℂ))) from
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      let u : Fin r → ℂ := fun l ↦ Complex.exp (AC l * (-(t : ℂ) + c))
      have hsplit : ∀ S (K : Fin r → ℕ), (Real.exp (-(x + ∑ l ∈ S, A l * (K l : ℝ)) * t) : ℂ) *
          Complex.exp (c * ∑ l ∈ S, AC l * (K l : ℂ)) = (Real.exp (-x * t) : ℂ) *
            ∏ l ∈ S, u l ^ K l := fun S K ↦ by
        rw [show (Real.exp (-(x + ∑ l ∈ S, A l * (K l : ℝ)) * t) : ℂ) = (Real.exp (-x * t) : ℂ) *
            Complex.exp (-((∑ l ∈ S, A l * (K l : ℝ) : ℝ) : ℂ) * t) by
          rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring,
          show ∏ l ∈ S, u l ^ K l = ∏ l ∈ S, Complex.exp ((A l : ℂ) * (-(t : ℂ) + c)) ^ K l by rfl,
          prod_exp_pow_eq c A t S K]; dsimp [AC]; ring
      have hprod_S : (∑ S : Finset (Fin r), (-1 : ℂ) ^ S.card * Complex.exp (c * ∑ l ∈ S, AC l *
          ((N l : ℂ) + 1)) * (Real.exp (-yS S * t) : ℂ)) =
          (Real.exp (-x * t) : ℂ) * ∏ l : Fin r, (1 - u l ^ (N l + 1)) := by
        have hterm : ∀ S : Finset (Fin r), (-1 : ℂ) ^ S.card * Complex.exp (c * ∑ l ∈ S, AC l *
            ((N l : ℂ) + 1)) * (Real.exp (-yS S * t) : ℂ) = (Real.exp (-x * t) : ℂ) *
            ∏ l ∈ S, (-(u l ^ (N l + 1))) := fun S ↦ by
          have hs := hsplit S (fun l ↦ N l + 1); simp only [Nat.cast_add, Nat.cast_one] at hs
          rw [Finset.prod_neg]; dsimp [yS]; linear_combination (-1 : ℂ) ^ S.card * hs
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.powerset_univ, ← Finset.prod_one_add]; congr 1
      have hgeom : ∀ l : Fin r, (1 - u l ^ (N l + 1)) * (1 - u l)⁻¹ =
          ∑ m ∈ Finset.range (N l + 1), u l ^ m := fun l ↦ by
        rw [← one_sub_mul_sum_range (u l) (N l + 1), mul_assoc, mul_comm _ (1 - u l)⁻¹,
          ← mul_assoc, mul_inv_cancel₀ (one_sub_exp_mul_ne_zero (hA l) (ht : 0 < t) hc_re), one_mul]
      rw [show ∑ S : Finset (Fin r), (2 : ℂ)⁻¹ ^ r * (-1 : ℂ) ^ S.card * Complex.exp (c * ∑ l ∈ S,
          AC l * ((N l : ℂ) + 1)) * (Complex.Gamma w)⁻¹ * ((Real.exp (-yS S * t) : ℂ) *
            (t : ℂ) ^ (w - 1) * genEulerKernel 0 c AC (-t)) = ((2 : ℂ)⁻¹ ^ r * (Complex.Gamma w)⁻¹
          * (t : ℂ) ^ (w - 1) * genEulerKernel 0 c AC (-t)) * ((Real.exp (-x * t) : ℂ) *
            ∏ l : Fin r, (1 - u l ^ (N l + 1))) by
          rw [← hprod_S, Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_; ring,
        genEulerKernel_def, zero_mul, Complex.exp_zero, mul_one, div_eq_mul_inv,
        show (∏ l : Fin r, (1 - Complex.exp (AC l * (-(t : ℂ) + c)))) = ∏ l : Fin r, (1 - u l)
          from rfl, show (2 : ℂ)⁻¹ ^ r * (Complex.Gamma w)⁻¹ * (t : ℂ) ^ (w - 1) * ((2 : ℂ) ^ r *
          (∏ l, (1 - u l))⁻¹) * ((Real.exp (-x * t) : ℂ) * ∏ l, (1 - u l ^ (N l + 1))) =
          ((2 : ℂ)⁻¹ ^ r * (2 : ℂ) ^ r) * ((Complex.Gamma w)⁻¹ * (t : ℂ) ^ (w - 1) *
            ((Real.exp (-x * t) : ℂ) * ((∏ l, (1 - u l ^ (N l + 1))) * (∏ l, (1 - u l))⁻¹))) by
          ring, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul,
        ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun l _ ↦
          hgeom l, Finset.prod_univ_sum, Finset.mul_sum]
      have hM_exp : ∀ M : Fin r → ℕ, (Real.exp (-x * t) : ℂ) * (∏ l : Fin r, u l ^ M l) =
          Complex.exp (c * ∑ l : Fin r, AC l * (M l : ℂ)) *
            Complex.exp (-((denom M : ℝ) : ℂ) * (t : ℂ)) := fun M ↦ by
        rw [← hsplit Finset.univ M, show x + ∑ l, A l * (M l : ℝ) = denom M by dsimp [denom]; ring,
          Complex.ofReal_exp]; push_cast; ring
      simp_rw [hM_exp]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun M _ ↦ ?_; ring,
    integral_finsetSum _ fun M _ ↦ integrableOn_const_mul_cpow_exp_neg
      (denom_pos_of_pos hx hA M) hw_pos]
  refine Finset.sum_congr rfl fun M _ ↦ ?_; rw [integral_const_mul_cpow_exp_neg
    (denom_pos_of_pos hx hA M) hw_pos]; dsimp only [denom, AC]; rw [Complex.ofReal_add]
  field_simp [gamma_ne_zero_of_re_pos hw_pos]

end PIEIdentity

/-! ### 5. Source Discrepancy Counterexamples -/

section Errata

private lemma erratum_exp_ne_one (m : ℤ) (hm : m % 3 ≠ 0) :
    Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I / 3)) ≠ 1 := fun h ↦ by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  rcases mul_eq_zero.mp (by linear_combination hk :
      ((m : ℂ) - 3 * (k : ℂ)) * (2 * Real.pi * Complex.I / 3) = 0) with h0 | h0
  · have hre := congr_arg Complex.re h0
    simp only [Complex.zero_re, Complex.sub_re, Complex.intCast_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero] at hre
    have hz : m = 3 * k := by exact_mod_cast (by push_cast; linarith :
      (m : ℝ) = ((3 * k : ℤ) : ℝ))
    exact hm (by omega)
  · exact (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi * Complex.I / 3 : ℂ) ≠ 0) h0

private lemma erratum_pole_avoid (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    1 - Complex.exp (-(w + (sg : ℂ) * (2 * Real.pi * Complex.I / 3))) ≠ 0 := fun h0 ↦ by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0).symm
  have hc_im : ((sg : ℂ) * (2 * Real.pi * Complex.I / 3)).im = (sg : ℝ) * (2 * Real.pi / 3) := by
    rw [show (sg : ℂ) * (2 * Real.pi * Complex.I / 3) = (((sg : ℝ) * (2 * Real.pi / 3) : ℝ) : ℂ) *
      Complex.I by push_cast; ring]; simp
  have him := congr_arg Complex.im hk
  simp only [Complex.neg_im, Complex.add_im, hc_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul,
    add_zero] at him
  have hk_abs : (1 : ℝ) ≤ |-(sg : ℝ) - 3 * (k : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by rcases hsg with rfl | rfl <;> omega : (-sg - 3 * k : ℤ) ≠ 0)
  have hnorm : 2 * Real.pi / 3 ≤ ‖w‖ := calc 2 * Real.pi / 3
    _ ≤ 2 * Real.pi * (|-(sg : ℝ) - 3 * (k : ℝ)| / 3) := by nlinarith [Real.two_le_pi]
    _ = |w.im| := by rw [show w.im = 2 * Real.pi * ((-(sg : ℝ) - 3 * (k : ℝ)) / 3) by linarith,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ ‖w‖ := Complex.abs_im_le_norm w
  linarith [Real.two_le_pi]

/-- Erratum counterexample for the sign error in the Hankel integral denominator. -/
theorem erratum_lemma1_sign : let c : ℂ := 2 * Real.pi * Complex.I / 3; let A : Fin 1 → ℝ := ![1]
    c.re = 0 ∧ (∀ l : Fin 1, 0 < A l) ∧ (∀ l : Fin 1, Complex.exp ((A l : ℂ) * c) ≠ 1) ∧
      (∀ l : Fin 1, Complex.exp ((A l : ℂ) * (-c)) ≠ 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ∀ l : Fin 1, 1 - Complex.exp (-(A l : ℂ) * (w - c)) ≠ 0) ∧
      (∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ∀ l : Fin 1, 1 - Complex.exp (-(A l : ℂ) * (w + c)) ≠ 0) ∧
      genEulerZetaCont (-1) 1 c A = 2 / (1 - Complex.exp c) ^ 2 ∧
      zetaHankelIntegral (1 / 2) (-1) 1 (-c) A = 2 / (1 - Complex.exp (-c)) ^ 2 ∧
      genEulerZetaCont (-1) 1 c A ≠ zetaHankelIntegral (1 / 2) (-1) 1 (-c) A := by
  intro c A
  have hcre : c.re = 0 := by
    rw [show c = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by dsimp [c]; push_cast; ring]; simp
  have hexp_ne1 : Complex.exp c ≠ 1 := by simpa [c] using erratum_exp_ne_one 1 (by decide)
  have hexp_neg_ne1 : Complex.exp (-c) ≠ 1 :=
    fun h ↦ hexp_ne1 (by rwa [Complex.exp_neg, inv_eq_one] at h)
  have hA : ∀ l : Fin 1, 0 < A l := fun l ↦ by fin_cases l; norm_num [A]
  have hpole_add : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ∀ l : Fin 1, 1 - Complex.exp (-(A l : ℂ) * (w + c)) ≠ 0
      := fun w hw l ↦ by fin_cases l; simpa [A, c] using erratum_pole_avoid 1 (Or.inl rfl) hw
  have heval1 : ∀ j : ℂ, Complex.exp j ≠ 1 →
      (genEulerPoly j (fun l ↦ (A l : ℂ)) 1).eval 1 = 2 / (1 - Complex.exp j) ^ 2 := fun j hj ↦ by
    have hd : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) * Complex.exp z / (1 - Complex.exp (z + j))) _ 0 :=
      (((hasDerivAt_id (0 : ℂ)).cexp.const_mul (2 : ℂ)).div ((((hasDerivAt_id
        (0 : ℂ)).add_const j).cexp).const_sub (1 : ℂ)) (by simpa using sub_ne_zero.mpr hj.symm))
    rw [show (fun l : Fin 1 ↦ (A l : ℂ)) = ![1] by ext l; fin_cases l; simp [A],
      ← iteratedDeriv_genEulerKernel_zero_of_ne_one (1 : ℂ) (fun l ↦ by fin_cases l; simpa using hj)
        1, iteratedDeriv_one, show genEulerKernel (1 : ℂ) j ![1] = fun z : ℂ ↦ (2 : ℂ) *
        Complex.exp z / (1 - Complex.exp (z + j)) by ext z; simp [genEulerKernel_def], hd.deriv]
    simp; have : 1 - Complex.exp j ≠ 0 := sub_ne_zero.mpr hj.symm; field_simp; ring
  have hc1 : genEulerZetaCont (-1) 1 c A = 2 / (1 - Complex.exp c) ^ 2 := by
    simpa [Nat.cast_one] using (lemma2_neg_nat 1 zero_lt_one hcre.le hA fun l ↦ by
      fin_cases l; simpa [A] using hexp_ne1).trans (heval1 c hexp_ne1)
  have hnc1 : zetaHankelIntegral (1 / 2) (-1) 1 (-c) A = 2 / (1 - Complex.exp (-c)) ^ 2 := by
    rw [← lemma1_hankel_representation (s := -1) zero_lt_one (by simp [hcre]) hA
      (fun l ↦ by fin_cases l; simpa [A] using hexp_neg_ne1) (by norm_num : (0 : ℝ) < 1 / 2)
      (fun w hw l ↦ by simpa [sub_neg_eq_add] using hpole_add w hw l) (fun n h ↦ by
        have hre := congr_arg Complex.re h; simp at hre
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
    simpa [Nat.cast_one] using (lemma2_neg_nat 1 zero_lt_one (by simp [hcre]) hA fun l ↦ by
      fin_cases l; simpa [A] using hexp_neg_ne1).trans (heval1 (-c) hexp_neg_ne1)
  refine ⟨hcre, hA, fun l ↦ by fin_cases l; simpa [A] using hexp_ne1,
    fun l ↦ by fin_cases l; simpa [A] using hexp_neg_ne1, fun w hw l ↦ by
      fin_cases l; simpa [A, c, sub_eq_add_neg] using erratum_pole_avoid (-1) (Or.inr rfl) hw,
    hpole_add, hc1, hnc1, fun heq ↦ by
      rw [hc1, hnc1] at heq
      have hsq : (1 - Complex.exp c) ^ 2 = (1 - Complex.exp (-c)) ^ 2 := by
        field_simp [pow_ne_zero 2 (sub_ne_zero.mpr hexp_ne1.symm),
          pow_ne_zero 2 (sub_ne_zero.mpr hexp_neg_ne1.symm)] at heq; exact heq.symm
      rcases mul_eq_zero.mp (by rw [← Complex.exp_neg]; linear_combination -hsq :
          (Complex.exp c - (Complex.exp c)⁻¹) * (2 - Complex.exp c - (Complex.exp c)⁻¹) = 0)
        with h1 | h2
      · exact erratum_exp_ne_one 2 (by decide) (by
          rw [show ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * c by
            dsimp [c]; push_cast; ring, show (2 : ℂ) * c = c + c by ring, Complex.exp_add,
            ← sub_eq_zero]
          have := Complex.exp_ne_zero c; field_simp at h1 ⊢; linear_combination h1)
      · exact hexp_ne1 (sub_eq_zero.mp (sq_eq_zero_iff.mp (by
          have := Complex.exp_ne_zero c; field_simp at h2 ⊢; linear_combination -h2)))⟩

/-- Erratum counterexample for the spurious $e^{-jc}$ factor in the nonpositive-integer zeta
evaluation formula: at the negative integer $s = -1$ ($k = 1$, $r = 1$, $A = ![1]$, $x = 1$,
$c = \pi i$), all standing hypotheses hold ($s < 0$, $x > 0$, $\mathrm{Re}(c) = 0$,
$e^{A_0 c} \ne 1$), yet $\zeta_E(-1, 1, \pi i; ![1]) = 1/2$ whereas
$e^{-\pi i} E_1(1, \pi i; ![1]) = -1/2 \ne 1/2$. -/
theorem erratum_lemma2_spurious_exp :
    let c : ℂ := Real.pi * Complex.I
    let A : Fin 1 → ℝ := ![1]
    (-(1 : ℝ) < 0) ∧ (0 : ℝ) < 1 ∧ c.re = 0 ∧ (∀ l : Fin 1, 0 < A l) ∧
      (∀ l : Fin 1, Complex.exp ((A l : ℂ) * c) ≠ 1) ∧
      genEulerZetaCont (-((1 : ℕ) : ℂ)) 1 c A = 1 / 2 ∧
      Complex.exp (-c * (1 : ℂ)) * (genEulerPoly c (fun l ↦ (A l : ℂ)) 1).eval (1 : ℂ) = -1 / 2 ∧
      genEulerZetaCont (-((1 : ℕ) : ℂ)) 1 c A ≠
        Complex.exp (-c * (1 : ℂ)) * (genEulerPoly c (fun l ↦ (A l : ℂ)) 1).eval (1 : ℂ) := by
  intro c A
  have hA : ∀ l : Fin 1, 0 < A l := fun l ↦ by fin_cases l; norm_num [A]
  have hc_ne : ∀ l : Fin 1, Complex.exp ((A l : ℂ) * c) ≠ 1 := fun l ↦ by
    fin_cases l; dsimp [A, c]; simp only [one_mul, Complex.exp_pi_mul_I]; norm_num
  have hAC : (fun l : Fin 1 ↦ (A l : ℂ)) = ![1] := by ext l; fin_cases l; simp [A]
  have hE1 : (genEulerPoly c (fun l ↦ (A l : ℂ)) 1).eval (1 : ℂ) = 1 / 2 := by
    rw [hAC, show c = Real.pi * Complex.I from rfl, genEulerPoly_one_pi_I, Polynomial.euler_one,
      Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    norm_num
  have htrue : genEulerZetaCont (-((1 : ℕ) : ℂ)) 1 c A = 1 / 2 := by
    rw [lemma2_neg_nat 1 zero_lt_one (by simp [c]) hA hc_ne, Complex.ofReal_one, hE1]
  have hlit : Complex.exp (-c * (1 : ℂ)) *
      (genEulerPoly c (fun l ↦ (A l : ℂ)) 1).eval (1 : ℂ) = -1 / 2 := by
    rw [hE1, mul_one, Complex.exp_neg, show c = Real.pi * Complex.I from rfl, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨by norm_num, zero_lt_one, by simp [c], hA, hc_ne, htrue, hlit, ?_⟩
  rw [htrue, hlit]; norm_num

end Errata

end Papers.arxiv_2312_00974
