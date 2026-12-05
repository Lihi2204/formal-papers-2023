module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, Yoshiki Otobe, "Power means
   of random variables and characterizations of distributions via fractional calculus",
   arXiv:2312.02698v2, https://arxiv.org/abs/2312.02698v2, DOI:
   https://doi.org/10.37190/0208-4147.00175. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_02698.ApplicationsCauchy

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.StudentT.Basic

/-!
# Complex Power Means of Student-$t_3$ Distributions

Formalization of Section 5.2 (`main.tex:861-896`, `eq:t3`) of *Power means of random variables and
characterizations of distributions via fractional calculus* (`arXiv:2312.02698`).

## Main declarations

- `studentT3Density`, `studentT3Measure`, `studentT3Measure_apply`: location-scale Student-$t_3$
  density `p(x) = \frac{2\sigma^3}{\pi ((x-\mu)^2 + \sigma^2)^2}` and probability measure on
  `\mathbb{R}`.
- `expect_add_cpow_studentT3`: fractional moment
  `E[(X_1 + \alpha)^p] = (\gamma + \alpha)^{p-1}(\gamma + \alpha - i p \sigma)` for `p < 0`.
- `charFun_add_cpow_studentT3`: half-line characteristic function
  `E[\exp(i t (X_1 + \alpha)^p)] = (1 + p \sigma (\gamma + \alpha)^{p-1} t)
  \exp(i (\gamma + \alpha)^p t)`
  for `t \le 0` and `-1 \le p < 0`.
- `expect_powerMean_studentT3`, `not_const_expect_powerMean_studentT3`: explicit binomial-Gamma
  polynomial formula of degree `n - 1` in `p` for
  `E[(\frac{1}{n}\sum_{j=1}^n (X_j + \alpha)^p)^{1/p}]` and proof that it is non-constant in
  `p \in [-1, 0)` for `n \ge 2`.

## Source correspondence

- Section 5.2 (`main.tex:861-896`, `eq:t3`): `studentT3Density`, `studentT3Measure`,
  `expect_add_cpow_studentT3`, `charFun_add_cpow_studentT3`, `expect_powerMean_studentT3`,
  `not_const_expect_powerMean_studentT3`.
-/

public section

namespace Papers.arxiv_2312_02698

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 5.2: Location-scale Student-$t_3$ distributions (`eq:t3`) -/

/-- Probability density function of the modified Student-$t_3$ distribution with location `\mu`
and scale `\sigma > 0`:
`p(x) = \frac{2\sigma^3}{\pi ((x - \mu)^2 + \sigma^2)^2}` (`main.tex:864-868`). -/
noncomputable def studentT3Density (μ σ x : ℝ) : ℝ :=
  (2 * σ ^ 3 / Real.pi) / ((x - μ) ^ 2 + σ ^ 2) ^ 2

theorem studentT3Density_nonneg (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ studentT3Density μ σ x := by
  dsimp [studentT3Density]; positivity

theorem studentT3Density_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 < studentT3Density μ σ x := by
  dsimp [studentT3Density]; positivity

@[fun_prop]
theorem measurable_studentT3Density (μ σ : ℝ) : Measurable (studentT3Density μ σ) := by
  unfold studentT3Density; fun_prop

private lemma studentT3Density_le_const_div_one_add_sq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M > 0, ∀ x : ℝ, studentT3Density μ σ x ≤ M / (1 + x ^ 2) := by
  refine ⟨(1 + 2 * μ ^ 2 + 2 * σ ^ 2) * (2 / (Real.pi * σ)), by positivity, fun x ↦ ?_⟩
  dsimp [studentT3Density]
  have h1 : σ ^ 2 * (1 + x ^ 2) ≤ (1 + 2 * μ ^ 2 + 2 * σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2) := by
    have hx : x ^ 2 ≤ 2 * (x - μ) ^ 2 + 2 * μ ^ 2 := by nlinarith [sq_nonneg (x - 2 * μ)]
    have hmul1 : σ ^ 2 * x ^ 2 ≤ σ ^ 2 * (2 * (x - μ) ^ 2 + 2 * μ ^ 2) :=
      mul_le_mul_of_nonneg_left hx (sq_nonneg σ)
    nlinarith [sq_nonneg (x - μ), sq_nonneg μ, sq_nonneg σ]
  have h2 : σ ^ 2 * ((x - μ) ^ 2 + σ ^ 2) ≤ ((x - μ) ^ 2 + σ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x - μ), sq_nonneg σ]
  have h3 : σ ^ 4 * (1 + x ^ 2) ≤ (1 + 2 * μ ^ 2 + 2 * σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2) ^ 2 := by
    calc
      σ ^ 4 * (1 + x ^ 2) = σ ^ 2 * (σ ^ 2 * (1 + x ^ 2)) := by ring
      _ ≤ σ ^ 2 * ((1 + 2 * μ ^ 2 + 2 * σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg σ)
      _ = (1 + 2 * μ ^ 2 + 2 * σ ^ 2) * (σ ^ 2 * ((x - μ) ^ 2 + σ ^ 2)) := by ring
      _ ≤ (1 + 2 * μ ^ 2 + 2 * σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpref : (2 * σ ^ 3 / Real.pi) * (1 + x ^ 2) =
      (2 / (Real.pi * σ)) * (σ ^ 4 * (1 + x ^ 2)) := by
    field_simp [hσ.ne', Real.pi_ne_zero]
  rw [hpref]
  calc
    (2 / (Real.pi * σ)) * (σ ^ 4 * (1 + x ^ 2))
        ≤ (2 / (Real.pi * σ)) * ((1 + 2 * μ ^ 2 + 2 * σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 + 2 * μ ^ 2 + 2 * σ ^ 2) * (2 / (Real.pi * σ)) * ((x - μ) ^ 2 + σ ^ 2) ^ 2 := by
          ring

theorem integrable_studentT3Density (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (studentT3Density μ σ) := by
  obtain ⟨M, _, hle⟩ := studentT3Density_le_const_div_one_add_sq μ hσ
  refine ((integrable_one_add_abs_rpow_mul_inv_one_add_sq (r := 0) zero_lt_one).const_mul M).mono'
    (measurable_studentT3Density μ σ).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (studentT3Density_nonneg μ hσ x)]
  simpa [div_eq_mul_inv] using hle x

theorem integral_studentT3Density (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, studentT3Density μ σ x = 1 := by
  have h_shift : (∫ x : ℝ, studentT3Density μ σ x) = ∫ x : ℝ, studentT3Density 0 σ x := by
    have hcongr : (fun x : ℝ ↦ studentT3Density μ σ (x + μ)) = studentT3Density 0 σ := by
      ext x; simp [studentT3Density]
    rw [← hcongr]
    exact (integral_add_right_eq_self (μ := volume) (studentT3Density μ σ) μ).symm
  have h_scale : (∫ x : ℝ, studentT3Density 0 σ x) = ∫ u : ℝ, studentT3Density 0 1 u := by
    have hmul := Measure.integral_comp_mul_left (studentT3Density 0 σ) σ
    have hcongr : (fun u : ℝ ↦ σ • studentT3Density 0 σ (σ * u)) = studentT3Density 0 1 := by
      ext u
      simp only [smul_eq_mul, studentT3Density, sub_zero, one_pow, mul_one]
      have hpow : ((σ * u) ^ 2 + σ ^ 2) ^ 2 = σ ^ 4 * (u ^ 2 + 1) ^ 2 := by ring
      rw [hpow]
      field_simp [hσ.ne', Real.pi_ne_zero, (show u ^ 2 + 1 ≠ 0 by positivity)]
    rw [abs_inv, abs_of_pos hσ, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hσ.ne',
      ← integral_const_mul] at hmul
    exact hmul.symm.trans (congrArg (fun f : ℝ → ℝ ↦ ∫ u : ℝ, f u) hcongr)
  have h_std : (∫ u : ℝ, studentT3Density 0 1 u) = 1 := by
    have h3 := TauCeti.Probability.integral_studentTPDFReal (by norm_num : (0 : ℝ) < 3)
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3 : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
    have hmul :=
      Measure.integral_comp_mul_left (TauCeti.Probability.studentTPDFReal 3) (Real.sqrt 3)
    have hGamma32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      have h1 := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
      have h2 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
      rw [h2, Real.Gamma_one_half_eq] at h1
      exact h1
    have hGamma2 : Real.Gamma (2 : ℝ) = 1 := by
      simp
    have hcongr :
        (fun u : ℝ ↦ Real.sqrt 3 • TauCeti.Probability.studentTPDFReal 3 (Real.sqrt 3 * u)) =
          studentT3Density 0 1 := by
      ext u
      simp only [smul_eq_mul,
        TauCeti.Probability.studentTPDFReal_of_pos (by norm_num : (0 : ℝ) < 3),
        studentT3Density, sub_zero, one_pow, mul_one]
      have hnum : ((3 : ℝ) + 1) / 2 = 2 := by norm_num
      have hden : (3 : ℝ) / 2 = 3 / 2 := rfl
      rw [hnum, hden, hGamma2, hGamma32, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hsq : (Real.sqrt 3 * u) ^ 2 / 3 = u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [hsq]
      have hrpow : (1 + u ^ 2) ^ (-(2 : ℝ)) = ((u ^ 2 + 1) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity)]
        norm_cast
        ring
      rw [hrpow]
      field_simp [hsqrt3, Real.pi_ne_zero, (show u ^ 2 + 1 ≠ 0 by positivity)]
      rw [Real.sq_sqrt Real.pi_pos.le]
    rw [h3, abs_inv, abs_of_pos hsqrt3_pos, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hsqrt3,
      ← integral_const_mul] at hmul
    simp only [smul_eq_mul] at hcongr
    rw [← hcongr, hmul]
  rw [h_shift, h_scale, h_std]

/-- Location-scale Student-$t_3$ probability measure on `\mathbb{R}` with density
`studentT3Density μ σ` (`main.tex:868-869`). -/
noncomputable def studentT3Measure (μ : ℝ) (σ : ℝ) (hσ : 0 < σ) :
    MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨volume.withDensity (fun x ↦ ENNReal.ofReal (studentT3Density μ σ x)),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_studentT3Density μ hσ)
          (ae_of_all _ (studentT3Density_nonneg μ hσ)),
        integral_studentT3Density μ hσ, ENNReal.ofReal_one]⟩⟩

theorem studentT3Measure_apply (μ : ℝ) (σ : ℝ) (hσ : 0 < σ) {s : Set ℝ} (hs : MeasurableSet s) :
    (studentT3Measure μ σ hσ : Measure ℝ) s =
      ∫⁻ x in s, ENNReal.ofReal (studentT3Density μ σ x) := by
  change (volume.withDensity (fun x ↦ ENNReal.ofReal (studentT3Density μ σ x))) s = _
  exact withDensity_apply _ hs

theorem integral_studentT3Measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ) (σ : ℝ) (hσ : 0 < σ) (f : ℝ → E) :
    ∫ x : ℝ, f x ∂(studentT3Measure μ σ hσ : Measure ℝ) =
      ∫ x : ℝ, studentT3Density μ σ x • f x := by
  change ∫ x : ℝ, f x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (studentT3Density μ σ x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_studentT3Density μ σ).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (studentT3Density_nonneg μ hσ x)]

private lemma charFun_studentT3Measure_std_nonneg {u : ℝ} (hu : 0 ≤ u) :
    (∫ x : ℝ, Complex.exp (I * (u : ℂ) * (x : ℂ)) * ((studentT3Density 0 1 x : ℝ) : ℂ)) =
      ((1 + u : ℝ) : ℂ) * Complex.exp (-(u : ℂ)) := by
  let F : ℝ → ℂ := fun s ↦
    ∫ x : ℝ, Complex.exp (I * (s : ℂ) * (x : ℂ)) * ((studentT3Density 0 1 x : ℝ) : ℂ)
  let F' : ℝ → ℂ := fun s ↦
    ∫ x : ℝ, I * (x : ℂ) * Complex.exp (I * (s : ℂ) * (x : ℂ)) *
      ((studentT3Density 0 1 x : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun x ↦ (2 / Real.pi) / (1 + x ^ 2)
  have hbound_int : Integrable bound volume := by
    simpa [bound, div_eq_mul_inv] using
      (integrable_one_add_abs_rpow_mul_inv_one_add_sq (r := 0) zero_lt_one).const_mul
      (2 / Real.pi)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (F' s) s := by
    intro s
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s)
      (F := fun (r : ℝ) (x : ℝ) ↦
        Complex.exp (I * (r : ℂ) * (x : ℂ)) * ((studentT3Density 0 1 x : ℝ) : ℂ))
      (F' := fun (r : ℝ) (x : ℝ) ↦
        I * (x : ℂ) * Complex.exp (I * (r : ℂ) * (x : ℂ)) * ((studentT3Density 0 1 x : ℝ) : ℂ))
      (s := univ) univ_mem
      (Eventually.of_forall fun r ↦ by fun_prop)
      ((integrable_studentT3Density 0 zero_lt_one).ofReal.mono' (by fun_prop)
        (Eventually.of_forall fun x ↦ le_of_eq (by
          have hexp_norm : ‖Complex.exp (I * (s : ℂ) * (x : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp [Complex.mul_re]
          simp [hexp_norm, Complex.norm_real,
            Real.norm_of_nonneg (studentT3Density_nonneg 0 zero_lt_one x)])))
      (by fun_prop)
      (Eventually.of_forall fun x r _ ↦ by
        have hexp_norm : ‖Complex.exp (I * (r : ℂ) * (x : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp [Complex.mul_re]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hexp_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (studentT3Density_nonneg 0 zero_lt_one x)]
        dsimp [studentT3Density, bound]
        simp only [sub_zero, one_pow, mul_one]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
        have h2 : (x ^ 2 + 1) ^ 2 = (1 + x ^ 2) ^ 2 := by ring
        rw [h2]
        have hpos : 0 < 2 / Real.pi * (1 + x ^ 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        have h_lhs : |x| * (2 / Real.pi) * (1 + x ^ 2) = |x| * (2 / Real.pi * (1 + x ^ 2)) := by
          ring
        have h_rhs :
            2 / Real.pi * (1 + x ^ 2) ^ 2 = (1 + x ^ 2) * (2 / Real.pi * (1 + x ^ 2)) := by
          ring
        linarith)
      hbound_int
      (Eventually.of_forall fun x r _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ) * (x : ℂ)) (I * (x : ℂ)) r := by
          simpa [mul_comm, mul_left_comm] using
            ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (I * (x : ℂ)))
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (hlin.cexp.mul_const ((studentT3Density 0 1 x : ℝ) : ℂ)))
    exact h1.2
  have hF'_eq : ∀ s : ℝ, F' s = -(s : ℂ) * Complex.exp (-((|s| : ℝ) : ℂ)) := by
    intro s
    let u₀ : ℝ → ℂ := fun x ↦ I * Complex.exp (I * (s : ℂ) * (x : ℂ))
    let u₀' : ℝ → ℂ := fun x ↦ -(s : ℂ) * Complex.exp (I * (s : ℂ) * (x : ℂ))
    let v₀ : ℝ → ℂ := fun x ↦ ((-((Real.pi * (1 + x ^ 2))⁻¹) : ℝ) : ℂ)
    let v₀' : ℝ → ℂ := fun x ↦ ((2 * x / (Real.pi * (x ^ 2 + 1) ^ 2) : ℝ) : ℂ)
    have hu₀_deriv : ∀ x : ℝ, HasDerivAt u₀ (u₀' x) x := by
      intro x
      have hlin : HasDerivAt (fun y : ℝ ↦ I * (s : ℂ) * (y : ℂ)) (I * (s : ℂ)) x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * (s : ℂ)))
      refine (hlin.cexp.const_mul I).congr_deriv ?_
      dsimp [u₀']; calc
        I * (Complex.exp (I * (s : ℂ) * (x : ℂ)) * (I * (s : ℂ)))
            = (I * I) * (s : ℂ) * Complex.exp (I * (s : ℂ) * (x : ℂ)) := by ring
        _ = -(s : ℂ) * Complex.exp (I * (s : ℂ) * (x : ℂ)) := by rw [Complex.I_mul_I]; ring
    have hv₀_deriv : ∀ x : ℝ, HasDerivAt v₀ (v₀' x) x := by
      intro x
      have hden : HasDerivAt (fun y : ℝ ↦ Real.pi * (1 + y ^ 2)) (Real.pi * (2 * x)) x := by
        simpa using (((hasDerivAt_pow 2 x).const_add 1).const_mul Real.pi)
      have hinv := hden.inv (by positivity : Real.pi * (1 + x ^ 2) ≠ 0)
      have hreal : HasDerivAt (fun y : ℝ ↦ -(Real.pi * (1 + y ^ 2))⁻¹)
          (2 * x / (Real.pi * (x ^ 2 + 1) ^ 2)) x := by
        refine hinv.neg.congr_deriv ?_
        field_simp [Real.pi_ne_zero, (show 1 + x ^ 2 ≠ 0 by positivity)]
        ring
      exact hreal.ofReal_comp
    have h_base_int : Integrable (fun x : ℝ ↦ (Real.pi * (1 + x ^ 2))⁻¹) volume := by
      simpa [mul_comm] using
        (integrable_one_add_abs_rpow_mul_inv_one_add_sq (r := 0) zero_lt_one).const_mul
        Real.pi⁻¹
    have huv'_int : Integrable (u₀ * v₀') volume := by
      refine (h_base_int.const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      dsimp [u₀, v₀']
      have hexp_norm : ‖Complex.exp (I * (s : ℂ) * (x : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hexp_norm, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos,
        abs_of_pos (by positivity : 0 < Real.pi * (x ^ 2 + 1) ^ 2)]
      have h1 : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      have h2 : 2 * (Real.pi * (1 + x ^ 2))⁻¹ = 2 / (Real.pi * (1 + x ^ 2)) := by ring
      rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (x ^ 2 + 1) ^ 2 = (1 + x ^ 2) * (1 + x ^ 2) := by ring
      have hpi_x : 0 ≤ Real.pi * (1 + x ^ 2) := by positivity
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_right h1 hpi_x]
    have hu'v_int : Integrable (u₀' * v₀) volume := by
      refine (h_base_int.const_mul |s|).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      dsimp [u₀', v₀]
      have hexp_norm : ‖Complex.exp (I * (s : ℂ) * (x : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_inv, abs_of_pos (by positivity : 0 < Real.pi * (1 + x ^ 2))]
    have huv_int : Integrable (u₀ * v₀) volume := by
      refine h_base_int.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      dsimp [u₀, v₀]
      have hexp_norm : ‖Complex.exp (I * (s : ℂ) * (x : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hexp_norm, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_inv,
        abs_of_pos (by positivity : 0 < Real.pi * (1 + x ^ 2))]
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ hu₀_deriv x) (fun x _ ↦ hv₀_deriv x) huv'_int hu'v_int huv_int
    have hF'_lhs : F' s = ∫ x : ℝ, u₀ x * v₀' x := by
      dsimp [F', u₀, v₀', studentT3Density]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [sub_zero, one_pow, mul_one]
      push_cast
      field_simp [Real.pi_ne_zero]
    have hF'_rhs : (∫ x : ℝ, u₀' x * v₀ x) = (s : ℂ) * Complex.exp (-((|s| : ℝ) : ℂ)) := by
      have hcauchy := TauCeti.Probability.charFun_cauchyMeasure 0 1 s
      rw [MeasureTheory.charFun_apply_real,
        ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul
          (ProbabilityTheory.measurable_cauchyPDF 0 1)
          (ae_of_all _ fun _ ↦ by simp [ProbabilityTheory.cauchyPDF])] at hcauchy
      simp only [ProbabilityTheory.cauchyPDF] at hcauchy
      have h_cauchy_eq :
          (∫ x : ℝ, (ENNReal.ofReal (ProbabilityTheory.cauchyPDFReal 0 1 x)).toReal •
            Complex.exp ((s : ℂ) * (x : ℂ) * I)) =
          ∫ x : ℝ, Complex.exp (I * (s : ℂ) * (x : ℂ)) *
            (((Real.pi * (1 + x ^ 2))⁻¹ : ℝ) : ℂ) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (ProbabilityTheory.cauchyPDF_pos 0 one_ne_zero x).le,
          ProbabilityTheory.cauchyPDFReal_def, Complex.real_smul, mul_comm]
        simp only [sub_zero, NNReal.coe_one, one_pow, mul_one]
        congr 2
        · ring
        · rw [← mul_inv]
          congr 1
          ring
      rw [h_cauchy_eq] at hcauchy
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul] at hcauchy
      have heq_int :
          (∫ x : ℝ, u₀' x * v₀ x) =
            (s : ℂ) * ∫ x : ℝ, Complex.exp (I * (s : ℂ) * (x : ℂ)) *
              (((Real.pi * (1 + x ^ 2))⁻¹ : ℝ) : ℂ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp [u₀', v₀]
        push_cast; ring
      rw [heq_int, hcauchy]
    rw [hF'_lhs, hibp, hF'_rhs]
    ring
  let G : ℝ → ℂ := fun s ↦ ((1 + s : ℝ) : ℂ) * Complex.exp (-(s : ℂ))
  have hG_deriv : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt G (F' s) s := by
    intro s hs
    rw [uIcc_of_le hu] at hs
    have h1 : HasDerivAt (fun r : ℝ ↦ ((1 + r : ℝ) : ℂ)) 1 s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_add (1 : ℂ))
    have h2 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(r : ℂ))) (-Complex.exp (-(s : ℂ))) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).neg).cexp
    refine (h1.mul h2).congr_deriv ?_
    rw [hF'_eq s, abs_of_nonneg hs.1]
    push_cast; ring
  have hF_deriv_u : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt F (F' s) s := fun s _ ↦ hF_deriv s
  have hF'_cont : Continuous F' := by
    have heq : F' = fun s : ℝ ↦ -(s : ℂ) * Complex.exp (-((|s| : ℝ) : ℂ)) := funext hF'_eq
    rw [heq]; fun_prop
  have hftc1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv_u (hF'_cont.intervalIntegrable 0 u)
  have hftc2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hF'_cont.intervalIntegrable 0 u)
  have hF0 : F 0 = 1 := by
    dsimp [F]
    simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul]
    change (∫ x : ℝ, (RCLike.ofReal (studentT3Density 0 1 x) : ℂ)) = 1
    rw [integral_ofReal, integral_studentT3Density 0 zero_lt_one]
    simp
  have hG0 : G 0 = 1 := by simp [G]
  have heq_sub : F u - F 0 = G u - G 0 := hftc1.symm.trans hftc2
  rw [hF0, hG0] at heq_sub
  exact sub_left_inj.mp heq_sub

/-- Characteristic function of `studentT3Measure μ σ hσ`:
`\varphi(t) = (1 + \sigma |t|) \exp(i \mu t - \sigma |t|)` (`main.tex:876-877`). -/
theorem charFun_studentT3Measure (μ σ : ℝ) (hσ : 0 < σ) (t : ℝ) :
    MeasureTheory.charFun (studentT3Measure μ σ hσ : Measure ℝ) t =
      ((1 + σ * |t| : ℝ) : ℂ) *
        Complex.exp (I * (μ : ℂ) * (t : ℂ) - (σ : ℂ) * ((|t| : ℝ) : ℂ)) := by
  rw [MeasureTheory.charFun_apply_real, integral_studentT3Measure]
  have h_smul :
      (∫ x : ℝ, studentT3Density μ σ x • Complex.exp ((t : ℂ) * (x : ℂ) * I)) =
        ∫ x : ℝ, Complex.exp (I * (t : ℂ) * (x : ℂ)) * ((studentT3Density μ σ x : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.real_smul, mul_comm]
    congr 2; ring
  rw [h_smul]
  have h_shift :
      (∫ x : ℝ, Complex.exp (I * (t : ℂ) * (x : ℂ)) * ((studentT3Density μ σ x : ℝ) : ℂ)) =
        Complex.exp (I * (μ : ℂ) * (t : ℂ)) *
          ∫ y : ℝ, Complex.exp (I * (t : ℂ) * (y : ℂ)) * ((studentT3Density 0 σ y : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    have hcongr :
        (fun y : ℝ ↦ Complex.exp (I * (μ : ℂ) * (t : ℂ)) *
          (Complex.exp (I * (t : ℂ) * (y : ℂ)) * ((studentT3Density 0 σ y : ℝ) : ℂ))) =
        fun y : ℝ ↦ Complex.exp (I * (t : ℂ) * ((y + μ : ℝ) : ℂ)) *
          ((studentT3Density μ σ (y + μ) : ℝ) : ℂ) := by
      ext y
      simp only [studentT3Density, add_sub_cancel_right, sub_zero]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hcongr]
    exact (integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ Complex.exp (I * (t : ℂ) * (x : ℂ)) * ((studentT3Density μ σ x : ℝ) : ℂ))
      μ).symm
  rw [h_shift]
  have h_scale :
      (∫ y : ℝ, Complex.exp (I * (t : ℂ) * (y : ℂ)) * ((studentT3Density 0 σ y : ℝ) : ℂ)) =
        ∫ u : ℝ, Complex.exp (I * ((σ * t : ℝ) : ℂ) * (u : ℂ)) *
          ((studentT3Density 0 1 u : ℝ) : ℂ) := by
    have hmul := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ Complex.exp (I * (t : ℂ) * (y : ℂ)) * ((studentT3Density 0 σ y : ℝ) : ℂ)) σ
    have hcongr :
        (fun u : ℝ ↦ σ • (Complex.exp (I * (t : ℂ) * ((σ * u : ℝ) : ℂ)) *
          ((studentT3Density 0 σ (σ * u) : ℝ) : ℂ))) =
        fun u : ℝ ↦ Complex.exp (I * ((σ * t : ℝ) : ℂ) * (u : ℂ)) *
          ((studentT3Density 0 1 u : ℝ) : ℂ) := by
      ext u
      rw [Complex.real_smul]
      have hdens : σ * studentT3Density 0 σ (σ * u) = studentT3Density 0 1 u := by
        simp only [studentT3Density, sub_zero, one_pow, mul_one]
        have hpow : ((σ * u) ^ 2 + σ ^ 2) ^ 2 = σ ^ 4 * (u ^ 2 + 1) ^ 2 := by ring
        rw [hpow]
        field_simp [hσ.ne', Real.pi_ne_zero, (show u ^ 2 + 1 ≠ 0 by positivity)]
      calc
        (σ : ℂ) * (Complex.exp (I * (t : ℂ) * ((σ * u : ℝ) : ℂ)) *
            ((studentT3Density 0 σ (σ * u) : ℝ) : ℂ))
            = Complex.exp (I * (t : ℂ) * ((σ * u : ℝ) : ℂ)) *
                (((σ * studentT3Density 0 σ (σ * u) : ℝ) : ℂ)) := by push_cast; ring
        _ = Complex.exp (I * ((σ * t : ℝ) : ℂ) * (u : ℂ)) *
              ((studentT3Density 0 1 u : ℝ) : ℂ) := by
            rw [hdens]; congr 2; push_cast; ring
    rw [abs_inv, abs_of_pos hσ, Complex.real_smul, Complex.ofReal_inv] at hmul
    rw [eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.mpr hσ.ne'), mul_comm (σ : ℂ),
      ← integral_mul_const] at hmul
    have hmul' :
        (∫ u : ℝ, σ • (Complex.exp (I * (t : ℂ) * ((σ * u : ℝ) : ℂ)) *
          ((studentT3Density 0 σ (σ * u) : ℝ) : ℂ))) =
        ∫ y : ℝ, Complex.exp (I * (t : ℂ) * (y : ℂ)) * ((studentT3Density 0 σ y : ℝ) : ℂ) := by
      simpa [Complex.real_smul, mul_comm] using hmul
    rw [← hmul', hcongr]
  rw [h_scale]
  have h_abs_eq :
      (∫ u : ℝ, Complex.exp (I * ((σ * t : ℝ) : ℂ) * (u : ℂ)) *
          ((studentT3Density 0 1 u : ℝ) : ℂ)) =
        ∫ u : ℝ, Complex.exp (I * ((σ * |t| : ℝ) : ℂ) * (u : ℂ)) *
          ((studentT3Density 0 1 u : ℝ) : ℂ) := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht]
      have hneg := Measure.integral_comp_mul_left
        (fun u : ℝ ↦ Complex.exp (I * ((σ * t : ℝ) : ℂ) * (u : ℂ)) *
          ((studentT3Density 0 1 u : ℝ) : ℂ)) (-1 : ℝ)
      norm_num at hneg
      calc
        (∫ u : ℝ, Complex.exp (I * ((σ * t : ℝ) : ℂ) * (u : ℂ)) *
            ((studentT3Density 0 1 u : ℝ) : ℂ))
            = ∫ u : ℝ, Complex.exp (I * ((σ : ℂ) * (t : ℂ)) * (u : ℂ)) *
                ((studentT3Density 0 1 u : ℝ) : ℂ) := by
              refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
              push_cast; rfl
        _ = ∫ x : ℝ, Complex.exp (-(I * ((σ : ℂ) * (t : ℂ)) * (x : ℂ))) *
              ((studentT3Density 0 1 (-x) : ℝ) : ℂ) := hneg.symm
        _ = ∫ u : ℝ, Complex.exp (I * ((σ * -t : ℝ) : ℂ) * (u : ℂ)) *
              ((studentT3Density 0 1 u : ℝ) : ℂ) := by
            refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
            dsimp only
            have hdens_neg : studentT3Density 0 1 (-u) = studentT3Density 0 1 u := by
              simp [studentT3Density]
            rw [hdens_neg]
            congr 2; push_cast; ring
  rw [h_abs_eq, charFun_studentT3Measure_std_nonneg (mul_nonneg hσ.le (abs_nonneg t)),
    ← mul_assoc, mul_comm (Complex.exp (I * (μ : ℂ) * (t : ℂ))), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Fractional moment of `X_1 + \alpha` for `X_1 \sim t_3(\mu, \sigma)`, `\alpha \in \mathbb{H}`,
and `p < 0`:
`E[(X_1 + \alpha)^p] = (\gamma + \alpha)^{p - 1}(\gamma + \alpha - i p \sigma)` (`main.tex:875`). -/
theorem expect_add_cpow_studentT3 {μ σ : ℝ} (hσ : 0 < σ)
    {α : ℂ} (hα : α ∈ upperHalfPlane) {p : ℝ} (hp : p < 0) :
    ∫ x : ℝ, ((x : ℂ) + α) ^ (p : ℂ) ∂(studentT3Measure μ σ hσ : Measure ℝ) =
      (((μ : ℂ) + (σ : ℂ) * I) + α) ^ ((p : ℂ) - 1) *
        (((μ : ℂ) + (σ : ℂ) * I) + α - I * (p : ℂ) * (σ : ℂ)) := by
  have hlam : (p : ℂ) ∈ leftHalfPlane := by simpa [mem_leftHalfPlane_iff] using hp
  have h1 := expect_add_cpow_eq_integral_charFun_neg (P := (studentT3Measure μ σ hσ : Measure ℝ))
    (X := id) aemeasurable_id hlam hα
  rw [Measure.map_id] at h1
  let γ : ℂ := (μ : ℂ) + (σ : ℂ) * I
  have hγα : γ + α ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]; dsimp [γ]; simp; linarith [mem_upperHalfPlane_iff.mp hα]
  have hγα_ne : γ + α ≠ 0 := ne_zero_of_mem_upperHalfPlane hγα
  have hlam2 : ((p : ℂ) - 1) ∈ leftHalfPlane := by
    rw [mem_leftHalfPlane_iff]; simp; linarith
  have hcongr : EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-(p : ℂ) - 1) *
        MeasureTheory.charFun (studentT3Measure μ σ hσ : Measure ℝ) t *
          Complex.exp (I * α * (t : ℂ)))
      (fun t : ℝ ↦ (t : ℂ) ^ (-(p : ℂ) - 1) * Complex.exp (I * (t : ℂ) * (γ + α)) +
        (σ : ℂ) * ((t : ℂ) ^ (-((p : ℂ) - 1) - 1) * Complex.exp (I * (t : ℂ) * (γ + α))))
      (Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only
    rw [charFun_studentT3Measure μ σ hσ t, abs_of_pos ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hexp_eq :
        Complex.exp (I * (μ : ℂ) * (t : ℂ) - (σ : ℂ) * (t : ℂ)) *
          Complex.exp (I * α * (t : ℂ)) =
        Complex.exp (I * (t : ℂ) * (γ + α)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [γ]
      calc
        I * (μ : ℂ) * (t : ℂ) - (σ : ℂ) * (t : ℂ) + I * α * (t : ℂ)
            = I * (μ : ℂ) * (t : ℂ) + I * (t : ℂ) * α + (I * I) * ((t : ℂ) * (σ : ℂ)) := by
              rw [Complex.I_mul_I]; ring
        _ = I * (t : ℂ) * ((μ : ℂ) + (σ : ℂ) * I + α) := by ring
    have ht_pow : (t : ℂ) ^ (-(p : ℂ) - 1) * (t : ℂ) = (t : ℂ) ^ (-((p : ℂ) - 1) - 1) := by
      nth_rw 2 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht_ne]
      congr 1; ring
    calc
      (t : ℂ) ^ (-(p : ℂ) - 1) *
          (((1 + σ * t : ℝ) : ℂ) * Complex.exp (I * (μ : ℂ) * (t : ℂ) - (σ : ℂ) * (t : ℂ))) *
          Complex.exp (I * α * (t : ℂ))
          = (t : ℂ) ^ (-(p : ℂ) - 1) * (1 + (σ : ℂ) * (t : ℂ)) *
              (Complex.exp (I * (μ : ℂ) * (t : ℂ) - (σ : ℂ) * (t : ℂ)) *
                Complex.exp (I * α * (t : ℂ))) := by push_cast; ring
      _ = (t : ℂ) ^ (-(p : ℂ) - 1) * Complex.exp (I * (t : ℂ) * (γ + α)) +
            (σ : ℂ) * (((t : ℂ) ^ (-(p : ℂ) - 1) * (t : ℂ)) *
              Complex.exp (I * (t : ℂ) * (γ + α))) := by rw [hexp_eq]; ring
      _ = (t : ℂ) ^ (-(p : ℂ) - 1) * Complex.exp (I * (t : ℂ) * (γ + α)) +
            (σ : ℂ) * ((t : ℂ) ^ (-((p : ℂ) - 1) - 1) * Complex.exp (I * (t : ℂ) * (γ + α))) := by
          rw [ht_pow]
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-(p : ℂ) - 1) * Complex.exp (I * (t : ℂ) * (γ + α))) (Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (by linarith : 0 < -p) (mem_upperHalfPlane_iff.mp hγα)).mono'
      (ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦
        ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')).mul
          (by fun_prop)).continuousWithinAt) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    have hre1 : (-(p : ℂ) - 1).re = -p - 1 := by simp
    have hre2 : (I * (t : ℂ) * (γ + α)).re = -((γ + α).im * t) := by simp [Complex.mul_re]; ring
    rw [hre1, hre2]
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (σ : ℂ) * ((t : ℂ) ^ (-((p : ℂ) - 1) - 1) * Complex.exp (I * (t : ℂ) * (γ + α))))
      (Ioi 0) := by
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (by linarith : 0 < -(p - 1)) (mem_upperHalfPlane_iff.mp hγα)).const_mul ‖(σ : ℂ)‖).mono'
      (ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦
        (continuousAt_const.mul ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.ne')).mul
          (by fun_prop))).continuousWithinAt) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    have hre1 : (-((p : ℂ) - 1) - 1).re = -(p - 1) - 1 := by simp
    have hre2 : (I * (t : ℂ) * (γ + α)).re = -((γ + α).im * t) := by simp [Complex.mul_re]; ring
    rw [hre1, hre2]
  simp only [id_eq] at h1
  rw [h1, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add hint1 hint2, integral_const_mul,
    integral_cpow_mul_exp_I_mul_upperHalfPlane hlam hγα,
    integral_cpow_mul_exp_I_mul_upperHalfPlane hlam2 hγα]
  have hGamma_ne : Complex.Gamma (-(p : ℂ)) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm; simp at hre; linarith
  have hGamma_step : Complex.Gamma (-((p : ℂ) - 1)) = (-(p : ℂ)) * Complex.Gamma (-(p : ℂ)) := by
    have heq : -((p : ℂ) - 1) = (-(p : ℂ)) + 1 := by ring
    rw [heq]
    exact Complex.Gamma_add_one (-(p : ℂ)) (by simp [hp.ne])
  have hI_step : (I : ℂ) ^ (-((p : ℂ) - 1)) = (I : ℂ) ^ (-(p : ℂ)) * I := by
    have heq : -((p : ℂ) - 1) = (-(p : ℂ)) + 1 := by ring
    rw [heq, Complex.cpow_add _ _ I_ne_zero, Complex.cpow_one]
  have h_I_cancel : (I : ℂ) ^ (p : ℂ) * (I : ℂ) ^ (-(p : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ I_ne_zero, add_neg_cancel, Complex.cpow_zero]
  have hγα_pow : (γ + α) ^ (p : ℂ) = (γ + α) ^ ((p : ℂ) - 1) * (γ + α) := by
    nth_rw 1 [show (p : ℂ) = ((p : ℂ) - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ hγα_ne, Complex.cpow_one]
  rw [hGamma_step, hI_step, hγα_pow]
  calc
    (I : ℂ) ^ (p : ℂ) * (Complex.Gamma (-(p : ℂ)))⁻¹ *
        ((γ + α) ^ ((p : ℂ) - 1) * (γ + α) * (I : ℂ) ^ (-(p : ℂ)) * Complex.Gamma (-(p : ℂ)) +
          (σ : ℂ) * ((γ + α) ^ ((p : ℂ) - 1) * ((I : ℂ) ^ (-(p : ℂ)) * I) *
            (-(p : ℂ) * Complex.Gamma (-(p : ℂ)))))
        = ((I : ℂ) ^ (p : ℂ) * (I : ℂ) ^ (-(p : ℂ))) *
            ((Complex.Gamma (-(p : ℂ)))⁻¹ * Complex.Gamma (-(p : ℂ))) *
            ((γ + α) ^ ((p : ℂ) - 1) * ((γ + α) - I * (p : ℂ) * (σ : ℂ))) := by ring
    _ = (γ + α) ^ ((p : ℂ) - 1) * (γ + α - I * (p : ℂ) * (σ : ℂ)) := by
        rw [h_I_cancel, inv_mul_cancel₀ hGamma_ne, one_mul, one_mul]

/-- Characteristic function of `(X_1 + \alpha)^p` for `X_1 \sim t_3(\mu, \sigma)`,
`\alpha \in \mathbb{H}`, `t \in \mathbb{R}`, and `p < 0` (generalizing `main.tex:877` from
`t \le 0`, `-1 \le p < 0` to all `t \in \mathbb{R}`, `p < 0`):
`E[\exp(i t (X_1 + \alpha)^p)] = (1 + p \sigma (\gamma + \alpha)^{p - 1} t)
\exp(i (\gamma + \alpha)^p t)`. -/
theorem charFun_add_cpow_studentT3 {μ σ : ℝ} (hσ : 0 < σ)
    {α : ℂ} (hα : α ∈ upperHalfPlane) (t : ℝ) {p : ℝ} (hp0 : p < 0) :
    ∫ x : ℝ, Complex.exp (I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ))
        ∂(studentT3Measure μ σ hσ : Measure ℝ) =
      (1 + (p : ℂ) * (σ : ℂ) * (((μ : ℂ) + (σ : ℂ) * I) + α) ^ ((p : ℂ) - 1) * (t : ℂ)) *
        Complex.exp (I * (((μ : ℂ) + (σ : ℂ) * I) + α) ^ (p : ℂ) * (t : ℂ)) := by
  let P₀ : Measure ℝ := (studentT3Measure μ σ hσ : Measure ℝ)
  let γ : ℂ := (μ : ℂ) + (σ : ℂ) * I
  have hγα : γ + α ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]; dsimp [γ]; simp; linarith [mem_upperHalfPlane_iff.mp hα]
  have hγα_ne : γ + α ≠ 0 := ne_zero_of_mem_upperHalfPlane hγα
  let β : ℂ := (γ + α) ^ (p : ℂ)
  let B : ℝ := negOrderPowerConst (p : ℂ) * α.im ^ p
  have hbound_x : ∀ x : ℝ, ‖((x : ℂ) + α) ^ (p : ℂ)‖ ≤ B := by
    intro x
    have h1 := norm_cpow_le_im_rpow (lam := (p : ℂ)) (z := (x : ℂ) + α)
      (by simpa [mem_leftHalfPlane_iff] using hp0)
      (by
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, ne_eq]
        exact (mem_upperHalfPlane_iff.mp hα).ne')
    simpa [B, abs_of_pos (mem_upperHalfPlane_iff.mp hα)] using h1
  let f : ℕ → ℝ → ℂ := fun k x ↦
    ((I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ)) ^ k) / (Nat.factorial k : ℂ)
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
    (((measurable_cpow_const_app (p : ℂ)).comp
      (Complex.measurable_ofReal.add_const α)).const_mul (I * (t : ℂ))).pow_const k |>.div_const _
  have hf_int : ∀ k : ℕ, Integrable (f k) P₀ := by
    intro k
    refine (integrable_const ((|t| * B) ^ k / (Nat.factorial k : ℝ))).mono'
      (hf_meas k).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp [f]
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    gcongr
    exact hbound_x x
  have h_sum_norm : Summable (fun k : ℕ ↦ ∫ x : ℝ, ‖f k x‖ ∂P₀) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial (|t| * B)))
    calc
      ∫ x : ℝ, ‖f k x‖ ∂P₀ ≤ ∫ _ : ℝ, (|t| * B) ^ k / (Nat.factorial k : ℝ) ∂P₀ := by
        refine integral_mono (hf_int k).norm (integrable_const _) fun x ↦ ?_
        dsimp [f]
        rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
        gcongr
        exact hbound_x x
      _ = (|t| * B) ^ k / (Nat.factorial k : ℝ) := by simp
  have h_hasSum : ∀ x : ℝ, HasSum (fun k : ℕ ↦ f k x)
      (Complex.exp (I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ))) := fun x ↦ by
    simpa [f, Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp (I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ))
  have h_enorm_ne_top : (∑' k : ℕ, ∫⁻ x : ℝ, ‖f k x‖ₑ ∂P₀) ≠ ⊤ := by
    have h_eq_ofReal : (fun k : ℕ ↦ ∫⁻ x : ℝ, ‖f k x‖ₑ ∂P₀) =
        fun k : ℕ ↦ ENNReal.ofReal (∫ x : ℝ, ‖f k x‖ ∂P₀) := by
      ext k
      have heq_fn : (fun x : ℝ ↦ ‖f k x‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal ‖f k x‖ :=
        funext fun x ↦ by rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_norm]
      rw [heq_fn, ← ofReal_integral_eq_lintegral_ofReal (hf_int k).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    rw [h_eq_ofReal, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      h_sum_norm]
    exact ENNReal.ofReal_ne_top
  rw [← integral_congr_ae (Eventually.of_forall fun x ↦ (h_hasSum x).tsum_eq),
    integral_tsum (fun k ↦ (hf_int k).aestronglyMeasurable) h_enorm_ne_top]
  let a : ℕ → ℂ := fun k ↦ ((I * (t : ℂ) * β) ^ k) / (Nat.factorial k : ℂ)
  let b : ℕ → ℂ := fun k ↦
    if k = 0 then 0
    else ((p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * (t : ℂ)) *
      (((I * (t : ℂ) * β) ^ (k - 1)) / (Nat.factorial (k - 1) : ℂ))
  have h_term_split : ∀ k : ℕ, (∫ x : ℝ, f k x ∂P₀) = a k + b k := by
    intro k
    dsimp [f]
    rw [integral_div]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    rcases k with _ | k
    · simp [a, b]
    · have hkp : (((k + 1 : ℕ) : ℝ) * p) < 0 :=
        mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.succ_pos k)) hp0
      simp_rw [← cpow_ofReal_mul_nat p (k + 1)]
      rw [expect_add_cpow_studentT3 hσ hα hkp]
      have hpow_rel : (γ + α) ^ (((((k + 1 : ℕ) : ℝ) * p : ℝ) : ℂ) - 1) =
          (γ + α) ^ ((p : ℂ) - 1) * β ^ k := by
        have hexp : (((((k + 1 : ℕ) : ℝ) * p : ℝ) : ℂ) - 1) =
            ((p : ℂ) - 1) + (((k : ℝ) * p : ℝ) : ℂ) := by
          push_cast; ring
        rw [hexp, Complex.cpow_add _ _ hγα_ne, cpow_ofReal_mul_nat]
      have h_alg :
          (γ + α) ^ (((((k + 1 : ℕ) : ℝ) * p : ℝ) : ℂ) - 1) *
              (γ + α - I * (((((k + 1 : ℕ) : ℝ) * p : ℝ) : ℂ)) * (σ : ℂ)) =
            β ^ (k + 1) -
              ((k + 1 : ℕ) : ℂ) * I * (p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * β ^ k := by
        rw [hpow_rel]
        have hβ1 : β = (γ + α) ^ ((p : ℂ) - 1) * (γ + α) := by
          dsimp [β]
          nth_rw 1 [show (p : ℂ) = ((p : ℂ) - 1) + 1 by ring]
          rw [Complex.cpow_add _ _ hγα_ne, Complex.cpow_one]
        rw [pow_succ, hβ1]
        push_cast; ring
      rw [h_alg]
      dsimp [a, b]
      have hfac : (Nat.factorial (k + 1) : ℂ) = ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [hfac]
      calc
        I ^ (k + 1) * (t : ℂ) ^ (k + 1) *
              (β ^ (k + 1) - ((k + 1 : ℕ) : ℂ) * I * (p : ℂ) * (σ : ℂ) *
                (γ + α) ^ ((p : ℂ) - 1) * β ^ k) /
            (((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ))
            = ((I * (t : ℂ) * β) ^ (k + 1)) /
                (((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ)) +
              (((p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * (t : ℂ)) *
                ((I * (t : ℂ) * β) ^ k / (Nat.factorial k : ℂ))) *
                (-(I * I) * (((k + 1 : ℕ) : ℂ) / ((k + 1 : ℕ) : ℂ))) := by
              rw [mul_pow, mul_pow]; ring
        _ = (I * (t : ℂ) * β) ^ k * (I * (t : ℂ) * β) /
              (((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ)) +
            (p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * (t : ℂ) *
              ((I * (t : ℂ) * β) ^ k / (Nat.factorial k : ℂ)) := by
              rw [pow_succ, Complex.I_mul_I, div_self hk1_ne]; ring
  have ha_hasSum : HasSum a (Complex.exp (I * (t : ℂ) * β)) := by
    simpa [a, Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (I * (t : ℂ) * β)
  have hb_hasSum : HasSum b
      (((p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * (t : ℂ)) *
        Complex.exp (I * (t : ℂ) * β)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [b] using ha_hasSum.mul_left
      ((p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * (t : ℂ))
  simp_rw [h_term_split]
  rw [(ha_hasSum.add hb_hasSum).tsum_eq]
  have hexp_comm : Complex.exp (I * (t : ℂ) * β) =
      Complex.exp (I * (((μ : ℂ) + (σ : ℂ) * I) + α) ^ (p : ℂ) * (t : ℂ)) := by
    dsimp [β, γ]; congr 1; ring
  rw [hexp_comm]
  dsimp [γ]
  ring

private lemma gamma_rising_factorial_cpow (k : ℕ) {p : ℝ} (hp : p < 0) :
    (p : ℂ) ^ k * Complex.Gamma ((k : ℂ) - 1 / (p : ℂ)) / Complex.Gamma (-1 / (p : ℂ)) =
      ∏ j ∈ Finset.range k, ((j : ℂ) * (p : ℂ) - 1) := by
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne
  have hGamma0 : Complex.Gamma (-1 / (p : ℂ)) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    have hre_lhs : (-1 / (p : ℂ)).re = -1 / p := by simp
    simp [hre_lhs] at hre
    linarith [show 0 < -1 / p from div_pos_of_neg_of_neg (by norm_num) hp]
  induction k with
  | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_sub, Finset.range_zero,
        Finset.prod_empty]
      rw [← neg_div]
      exact div_self hGamma0
  | succ k ih =>
      rw [Finset.prod_range_succ, ← ih]
      have harg_ne : (k : ℂ) - 1 / (p : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        have hre_lhs : ((k : ℂ) - 1 / (p : ℂ)).re = (k : ℝ) - 1 / p := by simp
        rw [hre_lhs, Complex.zero_re] at hre
        have h1p_neg : 1 / p < 0 := one_div_neg.mpr hp
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hstep : Complex.Gamma (((k + 1 : ℕ) : ℂ) - 1 / (p : ℂ)) =
          ((k : ℂ) - 1 / (p : ℂ)) * Complex.Gamma ((k : ℂ) - 1 / (p : ℂ)) := by
        have heq : (((k + 1 : ℕ) : ℂ) - 1 / (p : ℂ)) = ((k : ℂ) - 1 / (p : ℂ)) + 1 := by
          push_cast; ring
        rw [heq]
        exact Complex.Gamma_add_one _ harg_ne
      rw [hstep, pow_succ']
      have hp_mul : (p : ℂ) * ((k : ℂ) - 1 / (p : ℂ)) = (k : ℂ) * (p : ℂ) - 1 := by
        field_simp [hp_ne]
      calc
        ((p : ℂ) * (p : ℂ) ^ k) *
          (((k : ℂ) - 1 / (p : ℂ)) * Complex.Gamma ((k : ℂ) - 1 / (p : ℂ))) /
            Complex.Gamma (-1 / (p : ℂ))
            = ((p : ℂ) * ((k : ℂ) - 1 / (p : ℂ))) *
                ((p : ℂ) ^ k * Complex.Gamma ((k : ℂ) - 1 / (p : ℂ)) /
                  Complex.Gamma (-1 / (p : ℂ))) := by
              ring
        _ = ((p : ℂ) ^ k * Complex.Gamma ((k : ℂ) - 1 / (p : ℂ)) / Complex.Gamma (-1 / (p : ℂ))) *
              ((k : ℂ) * (p : ℂ) - 1) := by rw [hp_mul]; ring

/-- Explicit formula (`main.tex:888`, `eq:t3` with scale factor `\sigma^k`): for i.i.d.
`studentT3Measure μ σ hσ` random variables `X_1, \dots, X_n` (`n \ge 2`), `\alpha \in \mathbb{H}`,
and `-1 \le p < 0`,
`E\left[\left(\frac{1}{n}\sum_{j=1}^n (X_j + \alpha)^p\right)^{1/p}\right] =
\frac{\gamma + \alpha}{\Gamma(-1/p)} \sum_{k=0}^n \binom{n}{k}
\left(\frac{i p \sigma}{n(\gamma + \alpha)}\right)^k \Gamma(k - 1/p)`. -/
theorem expect_powerMean_studentT3
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ σ : ℝ} (hσ : 0 < σ) {α : ℂ} (hα : α ∈ upperHalfPlane)
    {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ j : Fin n,
      Measure.map (X j) P = (studentT3Measure μ σ hσ : Measure ℝ)) :
    ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P =
      ((((μ : ℂ) + (σ : ℂ) * I) + α) / Complex.Gamma (-1 / (p : ℂ))) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) *
            ((I * (p : ℂ) * (σ : ℂ)) / ((n : ℂ) * (((μ : ℂ) + (σ : ℂ) * I) + α))) ^ k *
            Complex.Gamma ((k : ℂ) - 1 / (p : ℂ)) := by
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_cne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_atom : ∀ x : ℝ, (studentT3Measure μ σ hσ : Measure ℝ) {x} = 0 := fun x ↦ by
    simp [studentT3Measure_apply]
  have hX_meas : ∀ j : Fin n, AEMeasurable (X j) P :=
    fun j ↦ aemeasurable_of_map_prob h_atom (hX_law j)
  have hX_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (X j) (X ⟨0, hn_pos⟩) P P :=
    fun j ↦ ⟨hX_meas j, hX_meas ⟨0, hn_pos⟩, (hX_law j).trans (hX_law ⟨0, hn_pos⟩).symm⟩
  have hX_pos_prob : ∀ M : ℝ, 0 < M → P {ω | |X ⟨0, hn_pos⟩ ω| ≤ M} ≠ 0 := by
    intro M hM
    have hset : {ω | |X ⟨0, hn_pos⟩ ω| ≤ M} = X ⟨0, hn_pos⟩ ⁻¹' Icc (-M) M := by
      ext ω; simp [abs_le]
    rw [hset, ← Measure.map_apply_of_aemeasurable (hX_meas ⟨0, hn_pos⟩) measurableSet_Icc,
      hX_law ⟨0, hn_pos⟩, studentT3Measure_apply μ σ hσ measurableSet_Icc]
    intro h0
    have hae : ∀ᵐ x ∂(volume.restrict (Icc (-M) M)),
        ENNReal.ofReal (studentT3Density μ σ x) = 0 :=
      (lintegral_eq_zero_iff (measurable_studentT3Density μ σ).ennreal_ofReal).mp h0
    have hne_ae : (volume.restrict (Icc (-M) M)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
      intro hvol
      have : M - -M ≤ 0 := ENNReal.ofReal_eq_zero.mp hvol
      linarith
    have : NeBot (ae (volume.restrict (Icc (-M) M))) := ae_neBot.mpr hne_ae
    obtain ⟨x, hx⟩ := hae.exists
    have hpos := studentT3Density_pos μ hσ x
    have hx_real : studentT3Density μ σ x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    linarith
  have hZ_int : Integrable (fun ω ↦ complexPowerMean p (fun j ↦ (X j ω : ℂ) + α)) P := by
    obtain ⟨M, hM, hle⟩ := studentT3Density_le_const_div_one_add_sq μ hσ
    exact integrable_powerMean_real_shift_of_density_bound hn hp1 hp0 hα hX_indep hX_meas
      (measurable_studentT3Density μ σ) (studentT3Density_nonneg μ hσ) hM.le hle hX_law
  let γ : ℂ := (μ : ℂ) + (σ : ℂ) * I
  have hγα : γ + α ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]; dsimp [γ]; simp; linarith [mem_upperHalfPlane_iff.mp hα]
  have hγα_ne : γ + α ≠ 0 := ne_zero_of_mem_upperHalfPlane hγα
  have hγα_p_low : (γ + α) ^ (p : ℂ) ∈ lowerHalfPlane :=
    cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane hγα hp1 hp0
  let ψ : ℝ → ℂ := fun t ↦
    (1 + (p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * (t : ℂ)) *
      Complex.exp (I * (γ + α) ^ (p : ℂ) * (t : ℂ))
  have hψ_eq : ∀ t : ℝ, t ≤ 0 →
      ∫ ω, Complex.exp (I * (t : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P = ψ t := by
    intro t _
    let g : ℝ → ℂ := fun x ↦ Complex.exp (I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ))
    have hg_meas : Measurable g :=
      Complex.measurable_exp.comp
        (((measurable_cpow_const_app (p : ℂ)).comp
          (Complex.measurable_ofReal.add_const α)).const_mul _)
    change (∫ ω, g (X ⟨0, hn_pos⟩ ω) ∂P) = ψ t
    rw [← MeasureTheory.integral_map (hX_meas ⟨0, hn_pos⟩) hg_meas.aestronglyMeasurable,
      hX_law ⟨0, hn_pos⟩]
    exact charFun_add_cpow_studentT3 hσ hα t hp0
  let A : ℝ := ‖(p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1)‖
  let b₀ : ℝ := -((γ + α) ^ (p : ℂ)).im
  have hb₀ : 0 < b₀ := neg_pos.mpr (mem_lowerHalfPlane_iff.mp hγα_p_low)
  have hψ_bound : ∀ t : ℝ, t ≤ 0 → ‖ψ t‖ ≤ 1 := by
    intro t ht
    have h_int_eq := (hψ_eq t ht).symm
    rw [h_int_eq]
    calc
      ‖∫ ω, Complex.exp (I * (t : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P‖
          ≤ ∫ ω, ‖Complex.exp (I * (t : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ))‖ ∂P :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω ↦ ?_)
            dsimp only
            rw [Complex.norm_exp, Real.exp_le_one_iff]
            have hre : (I * (t : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)).re =
                (-t) * (((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)).im := by
              simp [Complex.mul_re]
            rw [hre]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
              (le_of_lt (mem_lowerHalfPlane_iff.mp
                (cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane
                  (shift_mem_upperHalfPlane (X ⟨0, hn_pos⟩ ω) hα) hp1 hp0)))
      _ = 1 := by simp
  let c : ℝ := (((n : ℝ) - 1) / (n : ℝ)) * b₀
  have hc_pos : 0 < c := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 0 < ((n : ℝ) - 1) / (n : ℝ) := div_pos (by linarith) (by linarith)
    dsimp [c]; positivity
  have h1p_pos : 0 < -1 / p := div_pos_of_neg_of_neg (by norm_num) hp0
  let dom : ℝ → ℝ := fun u ↦
    ∑ k ∈ Finset.range n,
      ((Nat.choose (n - 1) k : ℝ) * A ^ k) *
        (u ^ ((k : ℝ) - 1 / p - 1) * Real.exp (-(c * u)))
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) := by
    dsimp [dom]
    induction Finset.range n using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        refine IntegrableOn.add ?_ ih
        have h1p_neg : 1 / p < 0 := one_div_neg.mpr hp0
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
          (by linarith : 0 < (k : ℝ) - 1 / p) hc_pos).const_mul _
  have hψ_dom : ∀ u : ℝ, 0 < u → u ^ (-1 / p - 1) * ‖ψ (-u / (n : ℝ))‖ ^ (n - 1) ≤ dom u := by
    intro u hu
    have h_step : ‖ψ (-u / (n : ℝ))‖ ≤ (1 + A * u) * Real.exp (-(b₀ / (n : ℝ)) * u) := by
      dsimp [ψ]
      rw [norm_mul, Complex.norm_exp]
      have h1 : ‖1 + (p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * ((-u / (n : ℝ) : ℝ) : ℂ)‖ ≤
          1 + A * u := by
        calc
          ‖1 + (p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * ((-u / (n : ℝ) : ℝ) : ℂ)‖
              ≤ ‖(1 : ℂ)‖ +
                  ‖(p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1) * ((-u / (n : ℝ) : ℝ) : ℂ)‖ :=
                norm_add_le _ _
          _ = 1 + A * (u / (n : ℝ)) := by
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
                  abs_neg, abs_of_pos hu, abs_of_pos hn_rpos]
          _ ≤ 1 + A * u := by
                gcongr
                exact div_le_self hu.le (by exact_mod_cast (by omega : 1 ≤ n))
      have hre : (I * (γ + α) ^ (p : ℂ) * ((-u / (n : ℝ) : ℝ) : ℂ)).re =
          -(b₀ / (n : ℝ)) * u := by
        dsimp [b₀]; simp [Complex.mul_re]; ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h_pow : ‖ψ (-u / (n : ℝ))‖ ^ (n - 1) ≤
        (1 + A * u) ^ (n - 1) * Real.exp (-(c * u)) := by
      calc
        ‖ψ (-u / (n : ℝ))‖ ^ (n - 1)
            ≤ ((1 + A * u) * Real.exp (-(b₀ / (n : ℝ)) * u)) ^ (n - 1) :=
              pow_le_pow_left₀ (norm_nonneg _) h_step _
        _ = (1 + A * u) ^ (n - 1) * Real.exp (-(c * u)) := by
              rw [mul_pow, ← Real.exp_nat_mul]
              congr 2
              have h1n : 1 ≤ n := by omega
              rw [Nat.cast_sub h1n]; dsimp [c]; ring
    have h_expand :
        (1 + A * u) ^ (n - 1) * (u ^ (-1 / p - 1) * Real.exp (-(c * u))) = dom u := by
      dsimp [dom]
      rw [add_comm 1 (A * u), add_pow, Nat.sub_add_cancel (by omega : 1 ≤ n), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_pow]
      nth_rw 2 [← Real.rpow_natCast]
      calc
        (A ^ k * u ^ (k : ℝ)) * (Nat.choose (n - 1) k : ℝ) *
            (u ^ (-1 / p - 1) * Real.exp (-(c * u)))
            = ((Nat.choose (n - 1) k : ℝ) * A ^ k) *
                ((u ^ (k : ℝ) * u ^ (-1 / p - 1)) * Real.exp (-(c * u))) := by ring
        _ = ((Nat.choose (n - 1) k : ℝ) * A ^ k) *
              (u ^ ((k : ℝ) - 1 / p - 1) * Real.exp (-(c * u))) := by
            rw [← Real.rpow_add hu]; congr 3; ring
    calc
      u ^ (-1 / p - 1) * ‖ψ (-u / (n : ℝ))‖ ^ (n - 1)
          ≤ u ^ (-1 / p - 1) * ((1 + A * u) ^ (n - 1) * Real.exp (-(c * u))) :=
            mul_le_mul_of_nonneg_left h_pow (Real.rpow_nonneg hu.le _)
      _ = (1 + A * u) ^ (n - 1) * (u ^ (-1 / p - 1) * Real.exp (-(c * u))) := by ring
      _ = dom u := h_expand
  have h_main := expect_powerMean_real_shift_of_charFun_cpow hn hp1 hp0 hα hX_indep hX_meas
    hX_ident hX_pos_prob hZ_int hψ_eq hψ_bound hdom_int hψ_dom
  let B : ℂ := -((p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1)) / (n : ℂ)
  have h_binom : ∀ u : ℝ, 0 < u →
      (u : ℂ) ^ (-(1 / (p : ℂ)) - 1) * (ψ (-u / (n : ℝ))) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          ((Nat.choose n k : ℂ) * B ^ k) *
            ((u : ℂ) ^ (-(((1 / p - (k : ℝ) : ℝ) : ℂ)) - 1) *
              Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ))) := by
    intro u hu
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hψ_u : ψ (-u / (n : ℝ)) =
        (1 + B * (u : ℂ)) * Complex.exp (-I * ((u / (n : ℝ) : ℝ) : ℂ) * (γ + α) ^ (p : ℂ)) := by
      dsimp [ψ, B]; push_cast; field_simp [hn_cne]
    rw [hψ_u, mul_pow, ← Complex.exp_nat_mul, add_comm 1 (B * (u : ℂ)), add_pow,
      ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_pow]
    have h_u_pow : (u : ℂ) ^ (-(1 / (p : ℂ)) - 1) * (u : ℂ) ^ k =
        (u : ℂ) ^ (-(((1 / p - (k : ℝ) : ℝ) : ℂ)) - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hu_ne]
      congr 1; push_cast; ring
    have h_exp_n :
        Complex.exp ((n : ℂ) * (-I * ((u / (n : ℝ) : ℝ) : ℂ) * (γ + α) ^ (p : ℂ))) =
          Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ)) := by
      congr 1; push_cast; field_simp [hn_cne]
    rw [h_exp_n]
    calc
      (u : ℂ) ^ (-(1 / (p : ℂ)) - 1) *
          (B ^ k * (u : ℂ) ^ k * (Nat.choose n k : ℂ)) *
            Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ))
          = ((Nat.choose n k : ℂ) * B ^ k) *
              (((u : ℂ) ^ (-(1 / (p : ℂ)) - 1) * (u : ℂ) ^ k) *
                Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ))) := by ring
      _ = ((Nat.choose n k : ℂ) * B ^ k) *
            ((u : ℂ) ^ (-(((1 / p - (k : ℝ) : ℝ) : ℂ)) - 1) *
              Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ))) := by rw [h_u_pow]
  have h_term_int : ∀ k ∈ Finset.range (n + 1),
      IntegrableOn
        (fun u : ℝ ↦ ((Nat.choose n k : ℂ) * B ^ k) *
          ((u : ℂ) ^ (-(((1 / p - (k : ℝ) : ℝ) : ℂ)) - 1) *
            Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ))))
        (Ioi (0 : ℝ)) := by
    intro k _
    have h1p_neg : 1 / p < 0 := one_div_neg.mpr hp0
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (by linarith : 0 < (k : ℝ) - 1 / p) hb₀).const_mul
        ‖(Nat.choose n k : ℂ) * B ^ k‖).mono'
      (ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦
        (continuousAt_const.mul ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne')).mul
          (by fun_prop))).continuousWithinAt) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
    have hre1 : (-(((1 / p - (k : ℝ) : ℝ) : ℂ)) - 1).re = (k : ℝ) - 1 / p - 1 := by simp
    have hre2 : (-I * (u : ℂ) * (γ + α) ^ (p : ℂ)).re = -(b₀ * u) := by
      dsimp [b₀]; simp [Complex.mul_re]; ring
    rw [hre1, hre2]
  have h_sum_int :
      (∫ u : ℝ in Ioi (0 : ℝ),
        ∑ k ∈ Finset.range (n + 1),
          ((Nat.choose n k : ℂ) * B ^ k) *
            ((u : ℂ) ^ (-(((1 / p - (k : ℝ) : ℝ) : ℂ)) - 1) *
              Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ)))) =
      ∑ k ∈ Finset.range (n + 1),
        ∫ u : ℝ in Ioi (0 : ℝ),
          ((Nat.choose n k : ℂ) * B ^ k) *
            ((u : ℂ) ^ (-(((1 / p - (k : ℝ) : ℝ) : ℂ)) - 1) *
              Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ))) := by
    let g_term : ℕ → ℝ → ℂ := fun r u ↦
      ((Nat.choose n r : ℂ) * B ^ r) *
        ((u : ℂ) ^ (-(((1 / p - (r : ℝ) : ℝ) : ℂ)) - 1) *
          Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ)))
    have h_int_finset : ∀ s : Finset ℕ,
        (∀ r ∈ s, IntegrableOn (g_term r) (Ioi (0 : ℝ))) →
        IntegrableOn (fun u : ℝ ↦ ∑ r ∈ s, g_term r u) (Ioi (0 : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert j s' hj ih =>
          intro hs
          simp only [Finset.sum_insert hj]
          exact IntegrableOn.add (hs j (Finset.mem_insert_self j s'))
            (ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
    have h_gen : ∀ s : Finset ℕ,
        (∀ r ∈ s, IntegrableOn (g_term r) (Ioi (0 : ℝ))) →
        (∫ u : ℝ in Ioi (0 : ℝ), ∑ r ∈ s, g_term r u) =
        ∑ r ∈ s, ∫ u : ℝ in Ioi (0 : ℝ), g_term r u := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert j s' hj ih =>
          intro hs
          simp only [Finset.sum_insert hj]
          rw [integral_add (hs j (Finset.mem_insert_self j s'))
            (h_int_finset s' fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)),
            ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)]
    exact h_gen _ h_term_int
  rw [setIntegral_congr_fun measurableSet_Ioi h_binom, h_sum_int] at h_main
  have h_eval_k : ∀ k ∈ Finset.range (n + 1),
      (∫ u : ℝ in Ioi (0 : ℝ),
        ((Nat.choose n k : ℂ) * B ^ k) *
          ((u : ℂ) ^ (-(((1 / p - (k : ℝ) : ℝ) : ℂ)) - 1) *
            Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ)))) =
      (-I : ℂ) ^ (-(1 / (p : ℂ))) * (γ + α) *
        ((Nat.choose n k : ℂ) * ((I * (p : ℂ) * (σ : ℂ)) / ((n : ℂ) * (γ + α))) ^ k *
          Complex.Gamma ((k : ℂ) - 1 / (p : ℂ))) := by
    intro k _
    rw [integral_const_mul]
    let lam_k : ℂ := ((1 / p - (k : ℝ) : ℝ) : ℂ)
    have hlam_k : lam_k ∈ leftHalfPlane := by
      have h1p_neg : p⁻¹ < 0 := by simpa [one_div] using (one_div_neg.mpr hp0)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [mem_leftHalfPlane_iff]; dsimp [lam_k]; simp
      linarith
    rw [integral_cpow_mul_exp_neg_I_mul_lowerHalfPlane hlam_k hγα_p_low]
    have h_gamma_arg : -lam_k = (k : ℂ) - 1 / (p : ℂ) := by dsimp [lam_k]; push_cast; ring
    have hlow_ne : (γ + α) ^ (p : ℂ) ≠ 0 := ne_zero_of_mem_lowerHalfPlane hγα_p_low
    have h_neg_k_gen : ∀ m : ℕ, ((γ + α) ^ (p : ℂ)) ^ (-(m : ℂ)) = ((γ + α) ^ (-(p : ℂ))) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          push_cast
          rw [neg_add, Complex.cpow_add _ _ hlow_ne, ihm, pow_succ, Complex.cpow_neg_one,
            Complex.cpow_neg (γ + α)]
    have h_cpow_k : ((γ + α) ^ (p : ℂ)) ^ lam_k = (γ + α) * ((γ + α) ^ (-(p : ℂ))) ^ k := by
      have h1 : lam_k = ((1 / p : ℝ) : ℂ) + (-(k : ℂ)) := by dsimp [lam_k]; push_cast; ring
      rw [h1, Complex.cpow_add _ _ hlow_ne]
      have h_inv_p : ((γ + α) ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ) = γ + α :=
        cpow_ofReal_cpow_ofReal_inv_of_mem_upperHalfPlane hγα hp1 (by linarith) hp0.ne
      rw [h_inv_p, h_neg_k_gen k]
    have h_I_k : (-I : ℂ) ^ (-lam_k) = (-I : ℂ) ^ (-(1 / (p : ℂ))) * (-I : ℂ) ^ k := by
      have h1 : -lam_k = (-(1 / (p : ℂ))) + (k : ℂ) := by dsimp [lam_k]; push_cast; ring
      rw [h1, Complex.cpow_add _ _ (neg_ne_zero.mpr I_ne_zero), Complex.cpow_natCast]
    rw [h_cpow_k, h_I_k, h_gamma_arg]
    have h_comb :
        B ^ k * (((γ + α) ^ (-(p : ℂ))) ^ k * (-I : ℂ) ^ k) =
          ((I * (p : ℂ) * (σ : ℂ)) / ((n : ℂ) * (γ + α))) ^ k := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      dsimp [B]
      have hpow_rel : (γ + α) ^ ((p : ℂ) - 1) * (γ + α) ^ (-(p : ℂ)) = (γ + α)⁻¹ := by
        rw [← Complex.cpow_add _ _ hγα_ne]
        have : (p : ℂ) - 1 + -(p : ℂ) = -1 := by ring
        rw [this, Complex.cpow_neg_one]
      calc
        -((p : ℂ) * (σ : ℂ) * (γ + α) ^ ((p : ℂ) - 1)) / (n : ℂ) *
              ((γ + α) ^ (-(p : ℂ)) * (-I : ℂ))
            = -((p : ℂ) * (σ : ℂ) * (-I : ℂ) *
                ((γ + α) ^ ((p : ℂ) - 1) * (γ + α) ^ (-(p : ℂ)))) / (n : ℂ) := by ring
        _ = -((p : ℂ) * (σ : ℂ) * (-I : ℂ) * (γ + α)⁻¹) / (n : ℂ) := by rw [hpow_rel]
        _ = (I * (p : ℂ) * (σ : ℂ)) / ((n : ℂ) * (γ + α)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring
    calc
      (Nat.choose n k : ℂ) * B ^ k *
          ((γ + α) * ((γ + α) ^ (-(p : ℂ))) ^ k *
            ((-I : ℂ) ^ (-(1 / (p : ℂ))) * (-I : ℂ) ^ k) *
            Complex.Gamma ((k : ℂ) - 1 / (p : ℂ)))
          = (-I : ℂ) ^ (-(1 / (p : ℂ))) * (γ + α) *
              ((Nat.choose n k : ℂ) *
                (B ^ k * (((γ + α) ^ (-(p : ℂ))) ^ k * (-I : ℂ) ^ k)) *
                Complex.Gamma ((k : ℂ) - 1 / (p : ℂ))) := by ring
      _ = (-I : ℂ) ^ (-(1 / (p : ℂ))) * (γ + α) *
            ((Nat.choose n k : ℂ) * ((I * (p : ℂ) * (σ : ℂ)) / ((n : ℂ) * (γ + α))) ^ k *
              Complex.Gamma ((k : ℂ) - 1 / (p : ℂ))) := by rw [h_comb]
  rw [Finset.sum_congr rfl h_eval_k, ← Finset.mul_sum] at h_main
  have h_I_ne : (-I : ℂ) ^ (-(1 / (p : ℂ))) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_ne_zero.mpr I_ne_zero))
  have h_cancel :
      (-I : ℂ) ^ (-(1 / (p : ℂ))) *
          ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P =
        (-I : ℂ) ^ (-(1 / (p : ℂ))) *
          (((γ + α) / Complex.Gamma (-1 / (p : ℂ))) *
            ∑ k ∈ Finset.range (n + 1),
              (Nat.choose n k : ℂ) * ((I * (p : ℂ) * (σ : ℂ)) / ((n : ℂ) * (γ + α))) ^ k *
                Complex.Gamma ((k : ℂ) - 1 / (p : ℂ))) := by
    rw [h_main]; ring
  exact mul_left_cancel₀ h_I_ne h_cancel

/-- Non-constancy and exact polynomial degree (`main.tex:891-894`): for `n \ge 2`, the expected
complex power mean `p \mapsto E[(\frac{1}{n}\sum_{j=1}^n (X_j + \alpha)^p)^{1/p}]` of i.i.d.
`studentT3Measure μ σ hσ` random variables coincides on `[-1, 0)` with a complex polynomial of
exact degree `n - 1` and is therefore non-constant on `[-1, 0)`. -/
theorem not_const_expect_powerMean_studentT3
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ σ : ℝ} (hσ : 0 < σ) {α : ℂ} (hα : α ∈ upperHalfPlane)
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ j : Fin n,
      Measure.map (X j) P = (studentT3Measure μ σ hσ : Measure ℝ)) :
    ∃ Q : Polynomial ℂ, Q.natDegree = n - 1 ∧
      (∀ p ∈ Set.Ico (-1 : ℝ) 0,
        ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P = Q.eval (p : ℂ)) ∧
      ∃ p₁ ∈ Set.Ico (-1 : ℝ) 0, ∃ p₂ ∈ Set.Ico (-1 : ℝ) 0,
        (∫ ω, complexPowerMean p₁ (fun j ↦ (X j ω : ℂ) + α) ∂P) ≠
          ∫ ω, complexPowerMean p₂ (fun j ↦ (X j ω : ℂ) + α) ∂P := by
  let γ : ℂ := (μ : ℂ) + (σ : ℂ) * I
  have hγα : γ + α ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]; dsimp [γ]; simp; linarith [mem_upperHalfPlane_iff.mp hα]
  have hγα_ne : γ + α ≠ 0 := ne_zero_of_mem_upperHalfPlane hγα
  have hn_cne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c_k : ℕ → ℂ := fun k ↦
    (γ + α) * (Nat.choose n k : ℂ) * ((I * (σ : ℂ)) / ((n : ℂ) * (γ + α))) ^ k
  let poly_k : ℕ → Polynomial ℂ := fun k ↦
    Polynomial.C (c_k k) * ∏ j ∈ Finset.range k, (Polynomial.C (j : ℂ) * Polynomial.X - 1)
  let Q : Polynomial ℂ := ∑ k ∈ Finset.range (n + 1), poly_k k
  have hck_ne : ∀ k ≤ n, c_k k ≠ 0 := by
    intro k hk
    dsimp [c_k]
    refine mul_ne_zero (mul_ne_zero hγα_ne (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')) ?_
    exact pow_ne_zero k (div_ne_zero
      (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne'))
      (mul_ne_zero hn_cne hγα_ne))
  have h_prod_deg : ∀ k : ℕ, 1 ≤ k →
      (∏ j ∈ Finset.range k, (Polynomial.C (j : ℂ) * Polynomial.X - 1)).natDegree = k - 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        rw [Finset.prod_range_succ]
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · simp
        · have h_lin_deg : (Polynomial.C ((k : ℂ)) * Polynomial.X - 1).natDegree = 1 := by
            rw [← Polynomial.C_1, Polynomial.natDegree_sub_C,
              Polynomial.natDegree_C_mul_X _ (Nat.cast_ne_zero.mpr hk_pos.ne')]
          have h_lin_ne : Polynomial.C ((k : ℂ)) * Polynomial.X - 1 ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at h_lin_deg; omega
          have h_prod_ne :
              (∏ j ∈ Finset.range k, (Polynomial.C (j : ℂ) * Polynomial.X - 1)) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
            rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
            · simp
            · intro h0
              have hd : (Polynomial.C (j : ℂ) * Polynomial.X - 1).natDegree = 1 := by
                rw [← Polynomial.C_1, Polynomial.natDegree_sub_C,
                  Polynomial.natDegree_C_mul_X _ (Nat.cast_ne_zero.mpr hj_pos.ne')]
              rw [h0, Polynomial.natDegree_zero] at hd; omega
          rw [Polynomial.natDegree_mul h_prod_ne h_lin_ne, ih hk_pos, h_lin_deg]
          omega
  have hpoly_deg : ∀ k ≤ n, (poly_k k).natDegree = k - 1 := by
    intro k hk
    dsimp [poly_k]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · simp [Polynomial.natDegree_C]
    · have h_prod_ne : (∏ j ∈ Finset.range k, (Polynomial.C (j : ℂ) * Polynomial.X - 1)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j _ h0
        have hev := congrArg (fun P : Polynomial ℂ ↦ P.eval 0) h0
        simp at hev
      rw [Polynomial.natDegree_C_mul (hck_ne k hk), h_prod_deg k hk_pos]
  have hQ_deg : Q.natDegree = n - 1 := by
    have hsplit : Q = (∑ k ∈ Finset.range n, poly_k k) + poly_k n :=
      Finset.sum_range_succ poly_k n
    have h_lt : (∑ k ∈ Finset.range n, poly_k k).natDegree < (poly_k n).natDegree := by
      rw [hpoly_deg n le_rfl]
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun k hk ↦ ?_⟩
      dsimp [Function.comp]
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [hpoly_deg k hk_lt.le]
      omega
    rw [hsplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt h_lt, hpoly_deg n le_rfl]
  have hQ_eval : ∀ p ∈ Set.Ico (-1 : ℝ) 0,
      ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P = Q.eval (p : ℂ) := by
    intro p hp
    rw [expect_powerMean_studentT3 hσ hα hp.1 hp.2 hn hX_indep hX_law]
    dsimp [Q]
    have h_eval_sum : ∀ s : Finset ℕ,
        (∑ k ∈ s, poly_k k).eval (p : ℂ) = ∑ k ∈ s, (poly_k k).eval (p : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih => simp [Finset.sum_insert hk, ih]
    rw [h_eval_sum, Finset.mul_sum]
    dsimp [poly_k, c_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have h_alg :
        ((γ + α) / Complex.Gamma (-1 / (p : ℂ))) *
            ((Nat.choose n k : ℂ) * ((I * (p : ℂ) * (σ : ℂ)) / ((n : ℂ) * (γ + α))) ^ k *
              Complex.Gamma ((k : ℂ) - 1 / (p : ℂ))) =
          ((γ + α) * (Nat.choose n k : ℂ) * ((I * (σ : ℂ)) / ((n : ℂ) * (γ + α))) ^ k) *
            ((p : ℂ) ^ k * Complex.Gamma ((k : ℂ) - 1 / (p : ℂ)) /
              Complex.Gamma (-1 / (p : ℂ))) := by
      have hpow : ((I * (p : ℂ) * (σ : ℂ)) / ((n : ℂ) * (γ + α))) ^ k =
          ((I * (σ : ℂ)) / ((n : ℂ) * (γ + α))) ^ k * (p : ℂ) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow]; ring
    rw [h_alg, gamma_rising_factorial_cpow k hp.2]
  refine ⟨Q, hQ_deg, hQ_eval, ?_⟩
  by_contra hconst
  push Not at hconst
  let R : Polynomial ℂ := Q - Polynomial.C (Q.eval ((-1 : ℝ) : ℂ))
  have hR_deg : R.natDegree = n - 1 := by
    dsimp [R]; rw [Polynomial.natDegree_sub_C, hQ_deg]
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hR_deg; omega
  have h_inf_roots : ∀ m : ℕ, ∃ p ∈ Set.Ico (-1 : ℝ) 0,
      p = -1 / ((m : ℝ) + 1) ∧ (p : ℂ) ∈ R.roots := by
    intro m
    let p : ℝ := -1 / ((m : ℝ) + 1)
    have hp_mem : p ∈ Set.Ico (-1 : ℝ) 0 := by
      refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
      dsimp [p]
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    refine ⟨p, hp_mem, rfl, ?_⟩
    rw [Polynomial.mem_roots hR_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
      sub_eq_zero]
    have h1 := hconst p hp_mem (-1) ⟨le_rfl, by norm_num⟩
    rwa [hQ_eval p hp_mem, hQ_eval (-1) ⟨le_rfl, by norm_num⟩] at h1
  let f_root : Fin (n + 1) → ℂ := fun m ↦ ((-1 / ((m : ℝ) + 1) : ℝ) : ℂ)
  have hf_inj : Function.Injective f_root := by
    intro i j hij
    have hre := congrArg Complex.re hij
    simp only [f_root, Complex.ofReal_re] at hre
    have hden : ((i : ℝ) + 1) = ((j : ℝ) + 1) := by
      have hi : (i : ℝ) + 1 ≠ 0 := by positivity
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hi, hj] at hre
      linarith
    exact Fin.ext (Nat.cast_injective (add_right_cancel hden))
  have h_sub : Finset.univ.image f_root ⊆ R.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
    obtain ⟨p, _, hp_eq, hp_root⟩ := h_inf_roots m
    rw [Multiset.mem_toFinset]
    simpa [f_root, hp_eq] using hp_root
  have h_card_le := Finset.card_le_card h_sub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at h_card_le
  have h_roots_le : R.roots.toFinset.card ≤ R.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' R)
  omega

end Papers.arxiv_2312_02698
