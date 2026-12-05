module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Edgar van Boven, Ioannis
   Manolopoulos, Trivik Verma, Gert Buiten, Frank Pijpers, Hans van Hooff, Piet Van Mieghem,
   "Time Dynamics of the Dutch Municipality Network", arXiv:2311.06041 (v1),
   https://arxiv.org/abs/2311.06041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.Probability.Distributions.LogLogistic.Basic
public import TauCeti.Probability.Distributions.LogLogistic.Moments
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.Logistic.Moments
public import TauCeti.Probability.Distributions.Logistic.Transforms

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Moments.ComplexMGF

/-!
# Logistic and Log-Logistic Moments, Generating Functions, and Errata

Formalization of the logistic (Fermi-Dirac) and log-logistic distribution results in
Jokić et al., *Time Dynamics of the Dutch Municipality Network* (`arXiv:2311.06041v1`),
Section 2.3.1 and Appendices E.3–E.4, stated on the canonical `TauCeti.Probability`
`logisticMeasure` and `logLogisticMeasure` carriers and proved under standard Lean axioms.

## Main Results

- **Part 1 (Logistic / Fermi-Dirac distribution, Section 2.3.1 & Appendix E.3)**:
  - Hyperbolic-tangent CDF identity (`Eq_Logistic_Distribution_F`), hyperbolic-secant-squared
    PDF identity (`Eq_Logistic_Distribution_f`), and CDF derivative.
  - Mode peak height `1 / (4 * s)` (expressed also in terms of `√Var`) and refutation of the
    missing factor `1 / 4` in Section 2.3.1 (`erratum_logistic_mode_height`).
  - Standardization `Z = (X - μ) / s ~ logisticMeasure 0 1`, bilateral Laplace transform
    `E[e^{-w Z}] = π w / sin (π w)`, intermediate Beta integral
    (`integral_rpow_div_one_add_Ioi`, `integral_rpow_div_one_add_Ioi_eq_pi_div_sin`), and
    refutation of the dropped factor `w` in the Gamma reflection step
    (`erratum_logistic_pgf_gamma_factor`).
  - Complex and real Bernoulli Taylor series for `π w / sin (π w)` via
    `Bernoulli.bernoulliGenKernel`.
  - All odd moments (`= 0`) and even moments (via Bernoulli numbers) of the standardized
    logistic distribution, recovering the mean and variance of `logisticMeasure μ s`.
- **Part 2 (Log-logistic distribution, Appendix E.4)**:
  - Exponential pushforward parametrization `Y = e^X ~ logLogisticMeasure (exp μ) s⁻¹`,
    hyperbolic CDF/PDF identities (`eq_logistic_Y_F`, `eq_loglogistic_pdf`), and normalized
    log-logistic formulas (`a = 1, b = 1`) including non-existence of positive integer moments.
  - Repaired integrability thresholds (`|q| < 1 / s`, `s < 1`, `s < 1 / 2`) and exact
    moment, mean, and variance formulas for `logLogisticMeasure (exp μ) s⁻¹`.
  - Formal refutations of the dropped factor `2` in `cosh²` in Appendix E.4
    (`erratum_logLogistic_mean_existence_threshold`,
    `erratum_logLogistic_var_existence_threshold`,
    `erratum_logLogistic_mean_formula`, `erratum_logLogistic_var_formula`).
-/

namespace Papers.arxiv_2311_06041

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Real NNReal ENNReal

/-! ### Private Algebraic and Analytic Helpers -/

private lemma inv_one_add_exp_neg_eq_half_add_half_tanh (t : ℝ) :
    (1 + Real.exp (-t))⁻¹ = 1 / 2 + 1 / 2 * Real.tanh (t / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (t / 2) + Real.exp (-(t / 2)) := by positivity
  have hpos2 : 0 < 1 + Real.exp (-t) := by positivity
  have hexp : Real.exp (-(t / 2)) = Real.exp (-t) * Real.exp (t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [hpos.ne', hpos2.ne']
  rw [hexp]
  ring

private lemma exp_neg_div_one_add_sq_eq_quarter_inv_cosh_sq (t : ℝ) :
    Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 = (1 / 4) * (Real.cosh (t / 2))⁻¹ ^ 2 := by
  rw [Real.cosh_eq]
  have hpos1 : 0 < Real.exp (t / 2) + Real.exp (-(t / 2)) := by positivity
  have hpos2 : 0 < 1 + Real.exp (-t) := by positivity
  have hexp1 : Real.exp (-(t / 2)) = Real.exp (-t) * Real.exp (t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (-t) * Real.exp (t / 2) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  field_simp [hpos1.ne', hpos2.ne']
  rw [hexp1]
  calc
    Real.exp (-t) * 4 * (Real.exp (t / 2) + Real.exp (-t) * Real.exp (t / 2)) ^ 2
        = 4 * (Real.exp (-t) * Real.exp (t / 2) ^ 2) * (1 + Real.exp (-t)) ^ 2 := by ring
    _ = (1 + Real.exp (-t)) ^ 2 * 2 ^ 2 := by rw [hexp2]; ring

private lemma cosh_eq_one_imp_zero {u : ℝ} (hu : Real.cosh u = 1) : u = 0 := by
  rw [Real.cosh_eq] at hu
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hmul : (Real.exp u - 1) ^ 2 = 0 := by
    have h1 : Real.exp u + Real.exp (-u) = 2 := by linarith
    have h2 : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hexp : Real.exp u = 1 := by nlinarith
  exact Real.exp_injective (hexp.trans Real.exp_zero.symm)

private lemma gamma_one_add_mul_gamma_one_sub {w : ℝ} (hw : w ≠ 0) :
    Real.Gamma (1 + w) * Real.Gamma (1 - w) = Real.pi * w / Real.sin (Real.pi * w) := by
  rw [add_comm 1 w, Real.Gamma_add_one hw, mul_assoc, Real.Gamma_mul_Gamma_one_sub]
  ring

private lemma two_sub_two_pow_mul_pi_pow_complex (n : ℕ) :
    ((2 : ℂ) - (2 : ℂ) ^ (2 * n)) * (Real.pi : ℂ) ^ (2 * n) =
      ((2 : ℂ) ^ (1 - 2 * (n : ℤ)) - 1) * (2 * Real.pi : ℂ) ^ (2 * n) := by
  symm
  rw [mul_pow, sub_mul, one_mul, ← mul_assoc, ← zpow_natCast (2 : ℂ) (2 * n),
    ← zpow_add₀ (by norm_num)]
  have hexp : (1 - 2 * (n : ℤ)) + ((2 * n : ℕ) : ℤ) = 1 := by push_cast; ring
  rw [hexp, zpow_one]
  ring

private noncomputable def bernoulliSinSeriesCoeff (k : ℕ) : ℝ :=
  if k % 2 = 0 then
    ((2 : ℝ) ^ (1 - 2 * ((k / 2 : ℕ) : ℤ)) - 1) * (2 * Real.pi) ^ k *
      (bernoulli k : ℝ) * (-1 : ℝ) ^ (k / 2) / (k.factorial : ℝ)
  else 0

private lemma bernoulliSinSeriesCoeff_even (n : ℕ) :
    bernoulliSinSeriesCoeff (2 * n) =
      ((2 : ℝ) ^ (1 - 2 * (n : ℤ)) - 1) * (2 * Real.pi) ^ (2 * n) *
        (bernoulli (2 * n) : ℝ) * (-1 : ℝ) ^ n / ((2 * n).factorial : ℝ) := by
  simp [bernoulliSinSeriesCoeff]

private lemma bernoulliSinSeriesCoeff_odd (n : ℕ) :
    bernoulliSinSeriesCoeff (2 * n + 1) = 0 := by
  simp [bernoulliSinSeriesCoeff]

private lemma bernoulliSinSeriesCoeff_zero : bernoulliSinSeriesCoeff 0 = 1 := by
  simp [bernoulliSinSeriesCoeff, bernoulli_zero]
  norm_num

private lemma bernoulliSinSeriesCoeff_eq_complex (k : ℕ) :
    (bernoulliSinSeriesCoeff k : ℂ) =
      ((2 : ℂ) - (2 : ℂ) ^ k) * (bernoulli k : ℂ) * (Complex.I * Real.pi) ^ k /
        (k.factorial : ℂ) := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [bernoulliSinSeriesCoeff_even]
    have hI : (Complex.I * (Real.pi : ℂ)) ^ (2 * n) = (-1 : ℂ) ^ n * (Real.pi : ℂ) ^ (2 * n) := by
      rw [mul_pow, pow_mul, Complex.I_sq]
    rw [hI]
    push_cast
    rw [← two_sub_two_pow_mul_pi_pow_complex n]
    ring
  · rw [bernoulliSinSeriesCoeff_odd]
    rcases n with _ | n
    · norm_num
    · have hodd : Odd (2 * (n + 1) + 1) := ⟨n + 1, rfl⟩
      have hgt : 1 < 2 * (n + 1) + 1 := by omega
      rw [bernoulli_eq_zero_of_odd hodd hgt]
      simp

private lemma aeval_zero_bernoulli_eq_cast (k : ℕ) :
    Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) = (bernoulli k : ℂ) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_bernoulli]
  simp

private lemma complex_sinh_eq_div (z : ℂ) :
    Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 := by
  have h1 : Complex.sinh z = -Complex.I * Complex.sin (Complex.I * z) := by
    have h := Complex.sinh_mul_I (Complex.I * z)
    rw [show Complex.I * z * Complex.I = -z by ring_nf; simp [Complex.I_sq],
      Complex.sinh_neg] at h
    linear_combination -h
  rw [h1, Complex.sin]
  have hmul : Complex.I * z * Complex.I = -z := by ring_nf; simp [Complex.I_sq]
  have hmul2 : -(Complex.I * z) * Complex.I = z := by ring_nf; simp [Complex.I_sq]
  rw [hmul, hmul2]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma two_mul_bernoulliGenKernel_sub_double_eq (z : ℂ) (hz0 : z ≠ 0)
    (hz : ‖z‖ < Real.pi) :
    2 * Bernoulli.bernoulliGenKernel 0 z - Bernoulli.bernoulliGenKernel 0 (2 * z) =
      z / Complex.sinh z := by
  have hz2 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
  rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 hz0,
    Bernoulli.bernoulliGenKernel_of_ne_zero 0 hz2]
  simp only [zero_mul, Complex.exp_zero, mul_one]
  have hz_norm : ‖z‖ < 2 * Real.pi := by linarith [Real.pi_pos]
  have h2z_norm : ‖2 * z‖ < 2 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have h1 : Complex.exp z - 1 ≠ 0 :=
    Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hz0 hz_norm
  have h2 : Complex.exp (2 * z) - 1 ≠ 0 :=
    Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hz2 h2z_norm
  have hexp2 : Complex.exp (2 * z) = Complex.exp z ^ 2 := by
    rw [sq, ← Complex.exp_add, two_mul]
  have hsinh : Complex.sinh z = (Complex.exp (2 * z) - 1) / (2 * Complex.exp z) := by
    rw [complex_sinh_eq_div, hexp2, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero z]
  rw [hsinh]
  have hfac : Complex.exp (2 * z) - 1 = (Complex.exp z - 1) * (Complex.exp z + 1) := by
    rw [hexp2]
    ring
  field_simp [h1, h2, Complex.exp_ne_zero z]
  rw [hfac]
  ring

private lemma hasSum_bernoulliSinSeriesCoeff_complex {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => (bernoulliSinSeriesCoeff k : ℂ) * w ^ k)
      (2 * Bernoulli.bernoulliGenKernel 0 (Complex.I * Real.pi * w) -
        Bernoulli.bernoulliGenKernel 0 (2 * (Complex.I * Real.pi * w))) := by
  set z : ℂ := Complex.I * Real.pi * w
  have hz_norm : ‖z‖ < Real.pi := by
    simp only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    nlinarith [Real.pi_pos]
  have hz_lt : ‖z‖ < 2 * Real.pi := by linarith [Real.pi_pos]
  have h2z_lt : ‖2 * z‖ < 2 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have h1 := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz_lt
  have h2 := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 h2z_lt
  have hsub := (h1.mul_left 2).sub h2
  refine hsub.congr_fun fun k => ?_
  rw [aeval_zero_bernoulli_eq_cast, bernoulliSinSeriesCoeff_eq_complex]
  simp only [z, mul_pow]
  ring

private lemma hasSum_bernoulliSinSeriesCoeff_real {w : ℝ} (hw : |w| < 1) :
    HasSum (fun k : ℕ => bernoulliSinSeriesCoeff k * w ^ k)
      (mgf id (logisticMeasure 0 1) w) := by
  have hwC : ‖(w : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs] using hw
  have hC := hasSum_bernoulliSinSeriesCoeff_complex hwC
  have hval :
      2 * Bernoulli.bernoulliGenKernel 0 (Complex.I * Real.pi * (w : ℂ)) -
        Bernoulli.bernoulliGenKernel 0 (2 * (Complex.I * Real.pi * (w : ℂ))) =
        (mgf id (logisticMeasure 0 1) w : ℂ) := by
    by_cases hw0 : w = 0
    · subst hw0
      simp only [Complex.ofReal_zero, mul_zero, Bernoulli.bernoulliGenKernel_zero]
      have : IsProbabilityMeasure (logisticMeasure 0 1) :=
        isProbabilityMeasure_logisticMeasure zero_lt_one 0
      simp only [mgf, zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul,
        Complex.ofReal_one]
      norm_num
    · have hz0 : Complex.I * Real.pi * (w : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) (Complex.ofReal_ne_zero.mpr hw0)
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hz_norm : ‖Complex.I * Real.pi * (w : ℂ)‖ < Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [Real.pi_pos]
      rw [two_mul_bernoulliGenKernel_sub_double_eq _ hz0 hz_norm]
      have hsinh : Complex.sinh (Complex.I * Real.pi * (w : ℂ)) =
          Complex.I * Complex.sin ((Real.pi * w : ℝ) : ℂ) := by
        have heq : Complex.I * Real.pi * (w : ℂ) = ((Real.pi * w : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [heq, Complex.sinh_mul_I]
        ring
      have hw_mem : w ∈ Set.Ioo (-1 / (1 : ℝ)) (1 / (1 : ℝ)) := by
        simp only [div_one, Set.mem_Ioo]
        exact abs_lt.mp hw
      rw [mgf_id_logisticMeasure hw_mem]
      simp only [zero_mul, Real.exp_zero, one_mul, mul_comm (Real.Gamma (1 - w))]
      rw [gamma_one_add_mul_gamma_one_sub hw0, hsinh]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
  rw [hval] at hC
  have hC' : HasSum (fun k : ℕ => ((bernoulliSinSeriesCoeff k * w ^ k : ℝ) : ℂ))
      (mgf id (logisticMeasure 0 1) w : ℂ) := by
    refine hC.congr_fun fun k => ?_
    push_cast
    rfl
  exact Complex.hasSum_ofReal.mp hC'

private lemma hasFPowerSeriesAt_mgf_standardLogistic_bernoulli :
    HasFPowerSeriesAt (mgf id (logisticMeasure 0 1))
      (FormalMultilinearSeries.ofScalars ℝ bernoulliSinSeriesCoeff) 0 := by
  refine ⟨1, ?_⟩
  refine
    { r_le := ?_
      r_pos := zero_lt_one
      hasSum := ?_ }
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    by_cases hε1 : (1 : ℝ≥0) ≤ ε
    · exact le_trans (by exact_mod_cast hε1) le_add_self
    · push Not at hε1
      set r : ℝ≥0 := 1 - ε
      have hr_lt : (r : ℝ) < 1 := by
        have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        have hr_coe : (r : ℝ) = 1 - (ε : ℝ) := by
          simpa [r] using NNReal.coe_sub hε1.le
        linarith
      have hle_radius : (r : ℝ≥0∞) ≤
          (FormalMultilinearSeries.ofScalars ℝ bernoulliSinSeriesCoeff).radius := by
        refine FormalMultilinearSeries.le_radius_of_summable _ ?_
        have hz_lt : ‖(Complex.I * Real.pi * ((r : ℝ) : ℂ))‖ < 2 * Real.pi := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
            Real.norm_of_nonneg r.coe_nonneg]
          nlinarith [Real.pi_pos]
        have h2z_lt : ‖2 * (Complex.I * Real.pi * ((r : ℝ) : ℂ))‖ < 2 * Real.pi := by
          rw [norm_mul, Complex.norm_ofNat, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
            Real.norm_of_nonneg r.coe_nonneg]
          nlinarith [Real.pi_pos]
        have hs1 := Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial 0 hz_lt
        have hs2 := Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial 0 h2z_lt
        refine ((hs1.mul_left 2).add hs2).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
        have hcast : |bernoulliSinSeriesCoeff k| * (r : ℝ) ^ k =
            ‖(bernoulliSinSeriesCoeff k : ℂ) * ((r : ℝ) : ℂ) ^ k‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg r.coe_nonneg]
        rw [hcast, bernoulliSinSeriesCoeff_eq_complex]
        have heq :
            ((2 : ℂ) - (2 : ℂ) ^ k) * (bernoulli k : ℂ) * (Complex.I * Real.pi) ^ k /
              (k.factorial : ℂ) * ((r : ℝ) : ℂ) ^ k =
            2 * (Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) *
              (Complex.I * Real.pi * ((r : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) -
            Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) *
              (2 * (Complex.I * Real.pi * ((r : ℝ) : ℂ))) ^ k / (k.factorial : ℂ) := by
          rw [aeval_zero_bernoulli_eq_cast]
          simp only [mul_pow]
          ring
        rw [heq]
        calc
          ‖2 * (Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) *
              (Complex.I * Real.pi * ((r : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) -
            Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) *
              (2 * (Complex.I * Real.pi * ((r : ℝ) : ℂ))) ^ k / (k.factorial : ℂ)‖
            ≤ ‖2 * (Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) *
                (Complex.I * Real.pi * ((r : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))‖ +
              ‖Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) *
                (2 * (Complex.I * Real.pi * ((r : ℝ) : ℂ))) ^ k / (k.factorial : ℂ)‖ :=
            norm_sub_le _ _
          _ = 2 * ‖Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) *
                (Complex.I * Real.pi * ((r : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)‖ +
              ‖Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) *
                (2 * (Complex.I * Real.pi * ((r : ℝ) : ℂ))) ^ k / (k.factorial : ℂ)‖ := by
            rw [norm_mul, Complex.norm_ofNat]
      have h1_eq : (1 : ℝ≥0∞) = (r : ℝ≥0∞) + (ε : ℝ≥0∞) := by
        norm_cast
        exact (tsub_add_cancel_of_le hε1.le).symm
      rw [h1_eq]
      exact add_le_add hle_radius le_rfl
  · intro y hy
    simp only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    have hy_abs : |y| < 1 := by
      have hlt : (‖y‖₊ : ℝ) < 1 := by exact_mod_cast hy
      simpa [Real.norm_eq_abs] using hlt
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
      hasSum_bernoulliSinSeriesCoeff_real hy_abs

/-! ### Part 1: Logistic (Fermi-Dirac) Distribution -/

section LogisticDistribution

/-- Exponential formula for the cumulative distribution function of the logistic distribution. -/
theorem cdf_logisticMeasure_eq_inv_one_add_exp {μ s : ℝ} (hs : 0 < s) (x : ℝ) :
    cdf (logisticMeasure μ s) x = (1 + Real.exp (-((x - μ) / s)))⁻¹ := by
  rw [cdf_logisticMeasure_eq hs μ x, Real.sigmoid_def]

/-- Hyperbolic-tangent formula for the cumulative distribution function of the logistic
distribution. -/
theorem cdf_logisticMeasure_eq_half_add_half_tanh {μ s : ℝ} (hs : 0 < s) (x : ℝ) :
    cdf (logisticMeasure μ s) x = 1 / 2 + 1 / 2 * Real.tanh ((x - μ) / (2 * s)) := by
  rw [cdf_logisticMeasure_eq_inv_one_add_exp hs x, inv_one_add_exp_neg_eq_half_add_half_tanh]
  congr 3
  ring

/-- Hyperbolic-secant-squared formula for the probability density function of the logistic
distribution. -/
theorem logisticPDFReal_eq_inv_cosh_sq {μ s : ℝ} (hs : 0 < s) (x : ℝ) :
    logisticPDFReal μ s x = (1 / (4 * s)) * (Real.cosh ((x - μ) / (2 * s)))⁻¹ ^ 2 := by
  rw [logisticPDFReal_of_pos hs μ x]
  have h := exp_neg_div_one_add_sq_eq_quarter_inv_cosh_sq ((x - μ) / s)
  have hdiv : (x - μ) / s / 2 = (x - μ) / (2 * s) := by ring
  rw [hdiv] at h
  have hpos : 0 < 1 + Real.exp (-((x - μ) / s)) := by positivity
  calc
    Real.exp (-((x - μ) / s)) / (s * (1 + Real.exp (-((x - μ) / s))) ^ 2)
        = (1 / s) * (Real.exp (-((x - μ) / s)) / (1 + Real.exp (-((x - μ) / s))) ^ 2) := by
          field_simp [hs.ne', hpos.ne']
    _ = (1 / s) * ((1 / 4) * (Real.cosh ((x - μ) / (2 * s)))⁻¹ ^ 2) := by rw [h]
    _ = (1 / (4 * s)) * (Real.cosh ((x - μ) / (2 * s)))⁻¹ ^ 2 := by ring

/-- The cumulative distribution function of the logistic distribution has derivative equal to
its probability density function everywhere. -/
theorem hasDerivAt_cdf_logisticMeasure {μ s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (cdf (logisticMeasure μ s)) (logisticPDFReal μ s x) x := by
  have hfun : cdf (logisticMeasure μ s) = fun y => Real.sigmoid ((y - μ) / s) :=
    funext (cdf_logisticMeasure_eq hs μ)
  rw [hfun]
  exact hasDerivAt_sigmoid_logisticPDFReal hs μ x

/-- Peak height of the logistic density at its mode `x = μ`. -/
theorem logisticPDFReal_mode {μ s : ℝ} (hs : 0 < s) :
    logisticPDFReal μ s μ = 1 / (4 * s) := by
  rw [logisticPDFReal_eq_inv_cosh_sq hs μ]
  simp

/-- The logistic density achieves its global maximum at `x = μ`. -/
theorem logisticPDFReal_le_mode {μ s : ℝ} (hs : 0 < s) (x : ℝ) :
    logisticPDFReal μ s x ≤ logisticPDFReal μ s μ := by
  rw [logisticPDFReal_eq_inv_cosh_sq hs x, logisticPDFReal_mode hs]
  have hcosh : 1 ≤ Real.cosh ((x - μ) / (2 * s)) := Real.one_le_cosh _
  have hinv_le : (Real.cosh ((x - μ) / (2 * s)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcosh
  have hinv_nonneg : 0 ≤ (Real.cosh ((x - μ) / (2 * s)))⁻¹ :=
    inv_nonneg.mpr (Real.cosh_pos _).le
  have hsq : (Real.cosh ((x - μ) / (2 * s)))⁻¹ ^ 2 ≤ 1 := by nlinarith
  have hcoef : 0 ≤ 1 / (4 * s) := by positivity
  nlinarith

/-- The global maximum of the logistic density is uniquely attained at `x = μ`. -/
theorem logisticPDFReal_eq_mode_iff {μ s : ℝ} (hs : 0 < s) (x : ℝ) :
    logisticPDFReal μ s x = logisticPDFReal μ s μ ↔ x = μ := by
  constructor
  · intro h
    rw [logisticPDFReal_eq_inv_cosh_sq hs x, logisticPDFReal_mode hs] at h
    have hpos : 1 / (4 * s) ≠ 0 := by positivity
    have hsq : (Real.cosh ((x - μ) / (2 * s)))⁻¹ ^ 2 = 1 :=
      mul_left_cancel₀ hpos (h.trans (mul_one (1 / (4 * s))).symm)
    have hinv_pos : 0 < (Real.cosh ((x - μ) / (2 * s)))⁻¹ :=
      inv_pos.mpr (Real.cosh_pos _)
    have hinv_eq : (Real.cosh ((x - μ) / (2 * s)))⁻¹ = 1 := by nlinarith
    have hcosh_eq : Real.cosh ((x - μ) / (2 * s)) = 1 := by
      simpa using congrArg Inv.inv hinv_eq
    have harg : (x - μ) / (2 * s) = 0 := cosh_eq_one_imp_zero hcosh_eq
    have h2s : 2 * s ≠ 0 := by positivity
    have hsub : x - μ = 0 := (div_eq_zero_iff.mp harg).resolve_right h2s
    linarith
  · rintro rfl
    rfl

/-- Peak height of the logistic density expressed in terms of the standard deviation
`√Var[id; logisticMeasure μ s]`. -/
theorem logisticPDFReal_mode_eq_div_sqrt_variance {μ s : ℝ} (hs : 0 < s) :
    logisticPDFReal μ s μ =
      Real.pi / (4 * Real.sqrt 3 * Real.sqrt (Var[id; logisticMeasure μ s])) := by
  rw [logisticPDFReal_mode hs, variance_id_logisticMeasure hs μ]
  have hsqrt : Real.sqrt (Real.pi ^ 2 * s ^ 2 / 3) = Real.pi * s / Real.sqrt 3 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq hs.le]
  rw [hsqrt]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs.ne', Real.pi_ne_zero, h3]

/-- Disproof of the claimed logistic mode height `1 / s`: the true peak value is `1 / (4 * s)`,
which differs from `1 / s` for every positive scale parameter `s`. -/
theorem erratum_logistic_mode_height (μ s : ℝ) (hs : 0 < s) :
    logisticPDFReal μ s μ ≠ 1 / s := by
  rw [logisticPDFReal_mode hs]
  intro h
  have h' := congrArg (fun t => t * (4 * s)) h
  field_simp [hs.ne'] at h'
  norm_num at h'

/-- Concrete unit-scale check of the logistic mode height discrepancy (`1 / 4 ≠ 1`). -/
theorem erratum_logistic_mode_height_unit :
    logisticPDFReal 0 1 0 ≠ 1 / 1 :=
  erratum_logistic_mode_height 0 1 zero_lt_one

/-- Standardization of a logistic random variable: `(X - μ) / s` follows the standard logistic
distribution `logisticMeasure 0 1`. -/
theorem map_standardize_logisticMeasure {μ s : ℝ} (hs : 0 < s) :
    (logisticMeasure μ s).map (fun x => (x - μ) / s) = logisticMeasure 0 1 := by
  have hfun : (fun x : ℝ => (x - μ) / s) = fun x => -μ / s + s⁻¹ * x := by
    ext x
    ring
  rw [hfun, map_affine_logisticMeasure μ s (inv_ne_zero hs.ne')]
  congr 1
  · field_simp [hs.ne']
    ring
  · rw [abs_of_pos (inv_pos.mpr hs), inv_mul_cancel₀ hs.ne']

/-- Cumulative distribution function of the standard logistic distribution. -/
theorem cdf_standardLogistic (z : ℝ) :
    cdf (logisticMeasure 0 1) z = (1 + Real.exp (-z))⁻¹ := by
  simpa using cdf_logisticMeasure_eq_inv_one_add_exp (μ := 0) zero_lt_one z

/-- Complement representation of the standard logistic cumulative distribution function. -/
theorem cdf_standardLogistic_eq_one_sub (z : ℝ) :
    cdf (logisticMeasure 0 1) z = 1 - (1 + Real.exp z)⁻¹ := by
  rw [cdf_standardLogistic]
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  have h2 : 0 < 1 + Real.exp z := by positivity
  rw [Real.exp_neg]
  field_simp [h1.ne', h2.ne', (Real.exp_pos z).ne']
  ring

/-- The bilateral Laplace transform of the standard logistic distribution equals `1` at `0`. -/
theorem integral_exp_neg_mul_standardLogistic_zero :
    ∫ t, Real.exp (-(0 : ℝ) * t) ∂logisticMeasure 0 1 = 1 := by
  have : IsProbabilityMeasure (logisticMeasure 0 1) :=
    isProbabilityMeasure_logisticMeasure zero_lt_one 0
  simp

/-- Bilateral Laplace transform of the standard logistic distribution on `(-1, 1) \ {0}`. -/
theorem integral_exp_neg_mul_standardLogistic {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1)
    (hw0 : w ≠ 0) :
    ∫ t, Real.exp (-w * t) ∂logisticMeasure 0 1 = Real.pi * w / Real.sin (Real.pi * w) := by
  have hneg : -w ∈ Set.Ioo (-1 / (1 : ℝ)) (1 / (1 : ℝ)) := by
    simp only [div_one, Set.mem_Ioo] at hw ⊢
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hmgf := mgf_id_logisticMeasure (m := 0) hneg
  simp only [mgf, id_eq, zero_mul, Real.exp_zero, one_mul, mul_neg, neg_zero,
    sub_neg_eq_add] at hmgf
  rw [hmgf, ← sub_eq_add_neg, gamma_one_add_mul_gamma_one_sub hw0]

private theorem analyticOnNhd_standardLogisticComplexMGF :
    AnalyticOnNhd ℂ (fun z : ℂ => Complex.Gamma (1 - z) * Complex.Gamma (1 + z))
      {z : ℂ | z.re ∈ Set.Ioo (-1 : ℝ) 1} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_Ioo.preimage Complex.continuous_re)
  intro z hz
  have hlo : 0 < (1 + z).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [hz.1]
  have hhi : 0 < (1 - z).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [hz.2]
  have hGamma_lo : DifferentiableAt ℂ Complex.Gamma (1 + z) :=
    Complex.differentiableAt_Gamma _ fun n hn => by
      rw [hn] at hlo
      have hneg : (0 : ℝ) < -(n : ℝ) := by
        simpa only [Complex.neg_re, Complex.natCast_re] using hlo
      exact (not_lt_of_ge (Nat.cast_nonneg n)) (neg_pos.mp hneg)
  have hGamma_hi : DifferentiableAt ℂ Complex.Gamma (1 - z) :=
    Complex.differentiableAt_Gamma _ fun n hn => by
      rw [hn] at hhi
      have hneg : (0 : ℝ) < -(n : ℝ) := by
        simpa only [Complex.neg_re, Complex.natCast_re] using hhi
      exact (not_lt_of_ge (Nat.cast_nonneg n)) (neg_pos.mp hneg)
  exact ((hGamma_hi.comp z (by fun_prop)).mul
    (hGamma_lo.comp z (by fun_prop))).differentiableWithinAt

private theorem complexMGF_standardLogistic {z : ℂ} (hz1 : -1 < z.re) (hz2 : z.re < 1) :
    complexMGF id (logisticMeasure 0 1) z = Complex.Gamma (1 - z) * Complex.Gamma (1 + z) := by
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ integrableExpSet id (logisticMeasure 0 1) := by
    rw [integrableExpSet_id_logisticMeasure zero_lt_one]
    simp [div_one]
  have hEq :
      Set.EqOn (complexMGF id (logisticMeasure 0 1))
        (fun w : ℂ => Complex.Gamma (1 - w) * Complex.Gamma (1 + w))
        {w : ℂ | w.re ∈ Set.Ioo (-1 : ℝ) 1} := by
    refine TauCeti.eqOn_complexMGF_of_eqOn_mgf isOpen_Ioo (convex_Ioo _ _) hsub
      analyticOnNhd_standardLogisticComplexMGF fun t ht => ?_
    have ht' : t ∈ Set.Ioo (-1 / (1 : ℝ)) (1 / (1 : ℝ)) := by simpa [div_one] using ht
    rw [mgf_id_logisticMeasure (m := 0) ht']
    simp only [zero_mul, Real.exp_zero, one_mul, Complex.ofReal_mul]
    have h1 : Complex.Gamma (1 - (t : ℂ)) = (Real.Gamma (1 - t) : ℂ) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using Complex.Gamma_ofReal (1 - t)
    have h2 : Complex.Gamma (1 + (t : ℂ)) = (Real.Gamma (1 + t) : ℂ) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using Complex.Gamma_ofReal (1 + t)
    rw [h1, h2]
  exact hEq ⟨hz1, hz2⟩

/-- The complex bilateral Laplace transform of the standard logistic distribution equals `1`
at `w = 0`. -/
theorem integral_exp_neg_mul_standardLogistic_complex_zero :
    ∫ t : ℝ, Complex.exp (-(0 : ℂ) * (t : ℂ)) ∂logisticMeasure 0 1 = 1 := by
  have : IsProbabilityMeasure (logisticMeasure 0 1) :=
    isProbabilityMeasure_logisticMeasure zero_lt_one 0
  simp

/-- Complex bilateral Laplace transform `φ(w) = E[e^{-w Z}] = π w / sin (π w)` of the standard
logistic distribution on the vertical strip `-1 < Re(w) < 1`, `w ≠ 0` (Appendix E.3). -/
theorem integral_exp_neg_mul_standardLogistic_complex {w : ℂ}
    (hw1 : -1 < w.re) (hw2 : w.re < 1) (hw0 : w ≠ 0) :
    ∫ t : ℝ, Complex.exp (-w * (t : ℂ)) ∂logisticMeasure 0 1 =
      (Real.pi : ℂ) * w / Complex.sin ((Real.pi : ℂ) * w) := by
  have hre1 : -1 < (-w).re := by simp [Complex.neg_re]; linarith
  have hre2 : (-w).re < 1 := by simp [Complex.neg_re]; linarith
  have hcmgf := complexMGF_standardLogistic hre1 hre2
  simp only [complexMGF, id_eq, sub_neg_eq_add, ← sub_eq_add_neg] at hcmgf
  rw [hcmgf, add_comm (1 : ℂ) w, Complex.Gamma_add_one w hw0, mul_assoc,
    Complex.Gamma_mul_Gamma_one_sub w]
  ring

/-- Beta integral representation on `(0, ∞)` in terms of the Gamma function. -/
theorem integral_rpow_div_one_add_Ioi {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (w - 1) / (1 + u) = Real.Gamma w * Real.Gamma (1 - w) := by
  have h := TauCeti.integral_rpow_div_add w 1 hw0 hw1 zero_lt_one
  simp only [Real.one_rpow, one_mul] at h
  rw [Real.Gamma_mul_Gamma_one_sub]
  simpa [add_comm] using h

/-- Evaluation of the Beta integral `∫_0^∞ u^{w-1} / (1 + u) du` via Euler's reflection
formula. -/
theorem integral_rpow_div_one_add_Ioi_eq_pi_div_sin {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (w - 1) / (1 + u) = Real.pi / Real.sin (Real.pi * w) := by
  rw [integral_rpow_div_one_add_Ioi hw0 hw1, Real.Gamma_mul_Gamma_one_sub]

/-- Disproof of the identity `Γ(w) Γ(1 - w) = π w / sin(π w)` on `(0, 1)`: the left-hand side
is `π / sin(π w)` and lacks the factor `w`. -/
theorem erratum_logistic_pgf_gamma_factor {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    Real.Gamma w * Real.Gamma (1 - w) ≠ Real.pi * w / Real.sin (Real.pi * w) := by
  rw [Real.Gamma_mul_Gamma_one_sub]
  have hsin : 0 < Real.sin (Real.pi * w) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw0) (by nlinarith [Real.pi_pos])
  intro h
  have h' := congrArg (fun t => t * Real.sin (Real.pi * w)) h
  field_simp [hsin.ne'] at h'
  linarith

/-- Concrete witness at `w = 1 / 2` showing `Γ(1/2) Γ(1/2) ≠ (π / 2) / sin(π / 2)`. -/
theorem erratum_logistic_pgf_gamma_factor_half :
    Real.Gamma (1 / 2) * Real.Gamma (1 - 1 / 2) ≠
      Real.pi * (1 / 2) / Real.sin (Real.pi * (1 / 2)) :=
  erratum_logistic_pgf_gamma_factor (by norm_num) (by norm_num)

/-- Generating-kernel identity relating `2 B(0, z) - B(0, 2z)` to `z / sinh z`. -/
theorem bernoulliGenKernel_two_sub_double {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    2 * Bernoulli.bernoulliGenKernel 0 z - Bernoulli.bernoulliGenKernel 0 (2 * z) =
      z / Complex.sinh z :=
  two_mul_bernoulliGenKernel_sub_double_eq z hz0 hz

/-- Complex Bernoulli Taylor series of `π w / sin(π w)` on the punctured open unit disk. -/
theorem hasSum_pi_mul_div_sin_complex {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    HasSum
      (fun n : ℕ =>
        if n = 0 then (1 : ℂ)
        else
          ((2 : ℂ) ^ (1 - 2 * (n : ℤ)) - 1) * (2 * Real.pi : ℂ) ^ (2 * n) *
            (bernoulli (2 * n) : ℂ) * ((-1 : ℂ) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ)))
      (Real.pi * w / Complex.sin (Real.pi * w)) := by
  have hfull := hasSum_bernoulliSinSeriesCoeff_complex hw
  have hz0 : Complex.I * Real.pi * w ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hw0
  have hz_norm : ‖Complex.I * Real.pi * w‖ < Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    nlinarith [Real.pi_pos]
  rw [two_mul_bernoulliGenKernel_sub_double_eq _ hz0 hz_norm] at hfull
  have hsinh_eq : Complex.I * Real.pi * w / Complex.sinh (Complex.I * Real.pi * w) =
      Real.pi * w / Complex.sin (Real.pi * w) := by
    have hsinh : Complex.sinh (Complex.I * Real.pi * w) =
        Complex.I * Complex.sin (Real.pi * w) := by
      have : Complex.I * Real.pi * w = (Real.pi * w) * Complex.I := by ring
      rw [this, Complex.sinh_mul_I]
      ring
    rw [hsinh, mul_assoc]
    exact mul_div_mul_left _ _ Complex.I_ne_zero
  rw [hsinh_eq] at hfull
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp at h; omega
  have hsupp : ∀ k : ℕ, k ∉ Set.range (fun n : ℕ => 2 * n) →
      (bernoulliSinSeriesCoeff k : ℂ) * w ^ k = 0 := by
    intro k hk
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · exact absurd ⟨n, rfl⟩ hk
    · rw [bernoulliSinSeriesCoeff_odd]
      simp
  have heven := (hinj.hasSum_iff hsupp).mpr hfull
  refine heven.congr_fun fun n => ?_
  symm
  change (bernoulliSinSeriesCoeff (2 * n) : ℂ) * w ^ (2 * n) = _
  split_ifs with hn
  · subst hn
    simp [bernoulliSinSeriesCoeff_zero]
  · rw [bernoulliSinSeriesCoeff_even]
    push_cast
    ring

/-- Explicit series identity `π w / sin(π w) = 1 + ∑_{n ≥ 1} ...` on the punctured open unit
disk in `ℂ`. -/
theorem pi_mul_div_sin_complex_eq_one_add_tsum {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    Real.pi * w / Complex.sin (Real.pi * w) =
      1 + ∑' n : ℕ,
        ((2 : ℂ) ^ (1 - 2 * ((n + 1 : ℕ) : ℤ)) - 1) * (2 * Real.pi : ℂ) ^ (2 * (n + 1)) *
          (bernoulli (2 * (n + 1)) : ℂ) *
          ((-1 : ℂ) ^ (n + 1) * w ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℂ)) := by
  have h := hasSum_pi_mul_div_sin_complex hw0 hw
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp

/-- Real Bernoulli Taylor series of `π w / sin(π w)` on `(-1, 1) \ {0}`. -/
theorem hasSum_pi_mul_div_sin_real {w : ℝ} (hw0 : w ≠ 0) (hw : |w| < 1) :
    HasSum
      (fun n : ℕ =>
        if n = 0 then (1 : ℝ)
        else
          ((2 : ℝ) ^ (1 - 2 * (n : ℤ)) - 1) * (2 * Real.pi) ^ (2 * n) *
            (bernoulli (2 * n) : ℝ) * ((-1 : ℝ) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℝ)))
      (Real.pi * w / Real.sin (Real.pi * w)) := by
  have hC := hasSum_pi_mul_div_sin_complex (Complex.ofReal_ne_zero.mpr hw0)
    (by simpa [Real.norm_eq_abs] using hw)
  have hC' :
      HasSum
        (fun n : ℕ =>
          ((if n = 0 then (1 : ℝ)
            else
              ((2 : ℝ) ^ (1 - 2 * (n : ℤ)) - 1) * (2 * Real.pi) ^ (2 * n) *
                (bernoulli (2 * n) : ℝ) *
                ((-1 : ℝ) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℝ)) : ℝ) : ℂ))
        ((Real.pi * w / Real.sin (Real.pi * w) : ℝ) : ℂ) := by
    convert hC using 1
    · ext n
      split_ifs <;> push_cast <;> rfl
    · simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sin]
  exact Complex.hasSum_ofReal.mp hC'

/-- All moments of the standard logistic distribution equal `k! * bernoulliSinSeriesCoeff k`. -/
private lemma integral_pow_standardLogistic_eq_coeff (k : ℕ) :
    ∫ t, t ^ k ∂logisticMeasure 0 1 = (k.factorial : ℝ) * bernoulliSinSeriesCoeff k := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (logisticMeasure 0 1)) := by
    rw [integrableExpSet_id_logisticMeasure zero_lt_one, interior_Ioo]
    norm_num
  have hmgf := hasFPowerSeriesAt_mgf h0
  have hbern := hasFPowerSeriesAt_mgf_standardLogistic_bernoulli
  have heq := hmgf.eq_formalMultilinearSeries hbern
  have hval := congrArg (fun p => p k (fun _ => (1 : ℝ))) heq
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    zero_mul, Real.exp_zero, id_eq] at hval
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact (div_eq_iff hfac).mp hval |>.trans (mul_comm _ _)

/-- Every odd moment of the standard logistic distribution vanishes. -/
theorem integral_pow_odd_standardLogistic (n : ℕ) :
    ∫ t, t ^ (2 * n + 1) ∂logisticMeasure 0 1 = 0 := by
  rw [integral_pow_standardLogistic_eq_coeff, bernoulliSinSeriesCoeff_odd, mul_zero]

/-- Closed-form Bernoulli formula for all even moments of the standard logistic distribution. -/
theorem integral_pow_even_standardLogistic (n : ℕ) :
    ∫ t, t ^ (2 * n) ∂logisticMeasure 0 1 =
      ((2 : ℝ) ^ (1 - 2 * (n : ℤ)) - 1) * (2 * Real.pi) ^ (2 * n) *
        (-1 : ℝ) ^ n * (bernoulli (2 * n) : ℝ) := by
  rw [integral_pow_standardLogistic_eq_coeff, bernoulliSinSeriesCoeff_even]
  have hfac : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

/-- Mean of the standard logistic distribution is `0`. -/
theorem integral_id_standardLogistic :
    ∫ t, t ∂logisticMeasure 0 1 = 0 := by
  have h := integral_pow_odd_standardLogistic 0
  simpa only [mul_zero, zero_add, pow_one] using h

/-- Mean of the logistic distribution `logisticMeasure μ s` is `μ`. -/
theorem integral_id_logistic {μ s : ℝ} (hs : 0 < s) :
    ∫ x, x ∂logisticMeasure μ s = μ :=
  integral_id_logisticMeasure hs μ

/-- Variance of the standard logistic distribution is `π² / 3`. -/
theorem variance_id_standardLogistic :
    Var[id; logisticMeasure 0 1] = Real.pi ^ 2 / 3 := by
  have : IsProbabilityMeasure (logisticMeasure 0 1) :=
    isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have hint : MemLp id 2 (logisticMeasure 0 1) := by
    rw [memLp_two_iff_integrable_sq (aestronglyMeasurable_id)]
    simpa [sq] using integrable_pow_logisticMeasure 0 1 2
  rw [variance_eq_sub hint]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_id_standardLogistic]
  have h2 := integral_pow_even_standardLogistic 1
  simp only [zero_pow two_ne_zero, sub_zero]
  change ∫ t, t ^ (2 * 1) ∂logisticMeasure 0 1 = Real.pi ^ 2 / 3
  rw [h2]
  have hB2 : (bernoulli 2 : ℝ) = 1 / 6 := by
    rw [bernoulli_two]
    norm_num
  norm_num [hB2]
  ring

/-- Variance of the logistic distribution `logisticMeasure μ s` is `π² s² / 3`. -/
theorem variance_id_logistic {μ s : ℝ} (hs : 0 < s) :
    Var[id; logisticMeasure μ s] = Real.pi ^ 2 * s ^ 2 / 3 :=
  variance_id_logisticMeasure hs μ

end LogisticDistribution

/-! ### Part 2: Log-Logistic Distribution and Errata -/

section LogLogisticDistribution

/-- Pushforward parametrization: if `X ~ logisticMeasure μ s` (`s > 0`), then
`Y = exp X ~ logLogisticMeasure (exp μ) s⁻¹`. -/
theorem map_exp_logisticMeasure {μ s : ℝ} (hs : 0 < s) :
    (logisticMeasure μ s).map Real.exp = logLogisticMeasure (Real.exp μ) s⁻¹ := by
  have _ := hs
  rw [logLogisticMeasure_of_pos (Real.exp_pos μ), Real.log_exp, inv_inv]

/-- Exponential formula for the cumulative distribution function of the log-logistic
distribution `logLogisticMeasure (exp μ) s⁻¹` on `(0, ∞)`. -/
theorem cdf_logLogisticMeasure_exp_inv {μ s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    cdf (logLogisticMeasure (Real.exp μ) s⁻¹) y =
      (1 + Real.exp (-((Real.log y - μ) / s)))⁻¹ := by
  rw [cdf_logLogisticMeasure_eq (Real.exp_pos μ) (inv_pos.mpr hs) y,
    ite_eq_right_iff.mpr fun h => absurd hy (not_lt.mpr h)]
  have hdiv : 0 < y / Real.exp μ := div_pos hy (Real.exp_pos μ)
  rw [Real.rpow_def_of_pos hdiv, Real.log_div hy.ne' (Real.exp_pos μ).ne', Real.log_exp]
  congr 3
  ring

/-- Hyperbolic-tangent formula for the cumulative distribution function of the log-logistic
distribution `logLogisticMeasure (exp μ) s⁻¹` on `(0, ∞)`. -/
theorem cdf_logLogisticMeasure_exp_inv_tanh {μ s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    cdf (logLogisticMeasure (Real.exp μ) s⁻¹) y =
      1 / 2 + 1 / 2 * Real.tanh ((Real.log y - μ) / (2 * s)) := by
  rw [cdf_logLogisticMeasure_exp_inv hs hy, inv_one_add_exp_neg_eq_half_add_half_tanh]
  congr 3
  ring

/-- Hyperbolic-secant-squared formula for the probability density function of the log-logistic
distribution `logLogisticMeasure (exp μ) s⁻¹` on `(0, ∞)`. -/
theorem logLogisticPDFReal_exp_inv_eq_inv_cosh_sq {μ s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    logLogisticPDFReal (Real.exp μ) s⁻¹ y =
      (1 / (4 * s * y)) * (Real.cosh ((Real.log y - μ) / (2 * s)))⁻¹ ^ 2 := by
  rw [logLogisticPDFReal_of_pos (Real.exp_pos μ) (inv_pos.mpr hs) hy]
  set t : ℝ := (Real.log y - μ) / s
  have hdiv : 0 < y / Real.exp μ := div_pos hy (Real.exp_pos μ)
  have hrpow1 : (y / Real.exp μ) ^ s⁻¹ = Real.exp t := by
    rw [Real.rpow_def_of_pos hdiv, Real.log_div hy.ne' (Real.exp_pos μ).ne', Real.log_exp]
    congr 1
  have hrpow2 : (y / Real.exp μ) ^ (s⁻¹ - 1) = Real.exp t * (Real.exp μ / y) := by
    rw [Real.rpow_sub hdiv, Real.rpow_one, hrpow1, div_eq_mul_inv, inv_div]
  rw [hrpow1, hrpow2]
  have hcosh := exp_neg_div_one_add_sq_eq_quarter_inv_cosh_sq (-t)
  rw [neg_neg, neg_div, Real.cosh_neg] at hcosh
  have hhalf : t / 2 = (Real.log y - μ) / (2 * s) := by simp only [t]; ring
  rw [hhalf] at hcosh
  have hpos1 : 0 < 1 + Real.exp t := by positivity
  calc
    s⁻¹ / Real.exp μ * (Real.exp t * (Real.exp μ / y)) / (1 + Real.exp t) ^ 2
        = (1 / (s * y)) * (Real.exp t / (1 + Real.exp t) ^ 2) := by
          field_simp [hs.ne', hy.ne', (Real.exp_pos μ).ne', hpos1.ne']
    _ = (1 / (s * y)) * ((1 / 4) * (Real.cosh ((Real.log y - μ) / (2 * s)))⁻¹ ^ 2) := by
          rw [hcosh]
    _ = (1 / (4 * s * y)) * (Real.cosh ((Real.log y - μ) / (2 * s)))⁻¹ ^ 2 := by ring

/-- Cumulative distribution function of the normalized log-logistic distribution on `(0, ∞)`. -/
theorem cdf_standardLogLogistic {z : ℝ} (hz : 0 < z) :
    cdf (logLogisticMeasure 1 1) z = z / (z + 1) := by
  rw [cdf_logLogisticMeasure_eq zero_lt_one zero_lt_one z,
    ite_eq_right_iff.mpr fun h => absurd hz (not_lt.mpr h)]
  rw [div_one, Real.rpow_neg hz.le, Real.rpow_one]
  field_simp [hz.ne', (show (0 : ℝ) < z + 1 by linarith).ne']

/-- Complement form of the normalized log-logistic cumulative distribution function on `(0, ∞)`. -/
theorem cdf_standardLogLogistic_eq_one_sub {z : ℝ} (hz : 0 < z) :
    cdf (logLogisticMeasure 1 1) z = 1 - 1 / (z + 1) := by
  rw [cdf_standardLogLogistic hz]
  field_simp [(show (0 : ℝ) < z + 1 by linarith).ne']
  ring

/-- Probability density function of the normalized log-logistic distribution on `(0, ∞)`. -/
theorem logLogisticPDFReal_standardLogLogistic {z : ℝ} (hz : 0 < z) :
    logLogisticPDFReal 1 1 z = 1 / (z + 1) ^ 2 := by
  rw [logLogisticPDFReal_of_pos zero_lt_one zero_lt_one hz]
  simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
  rw [add_comm 1 z]

/-- Real moments of the normalized log-logistic distribution for `0 < |q| < 1`. -/
theorem integral_rpow_standardLogLogistic {q : ℝ} (hq : |q| < 1) (hq0 : q ≠ 0) :
    ∫ t, t ^ q ∂logLogisticMeasure 1 1 = Real.pi * q / Real.sin (Real.pi * q) := by
  rw [integral_rpow_logLogisticMeasure zero_lt_one hq]
  simp only [Real.one_rpow, one_mul, div_one]
  exact gamma_one_add_mul_gamma_one_sub hq0

/-- No positive integer moment of the normalized log-logistic distribution exists. -/
theorem not_integrable_pow_standardLogLogistic {k : ℕ} (hk : 1 ≤ k) :
    ¬ Integrable (fun t : ℝ => t ^ k) (logLogisticMeasure 1 1) := by
  rw [integrable_pow_logLogisticMeasure_iff zero_lt_one zero_lt_one k]
  exact not_lt.mpr (by exact_mod_cast hk)

/-- Exact integrability threshold for real moments of `logLogisticMeasure (exp μ) s⁻¹`:
the `q`-th moment exists if and only if `|q| < 1 / s`. -/
theorem integrable_rpow_logLogisticMeasure_exp_inv_iff {μ s : ℝ} (hs : 0 < s) (q : ℝ) :
    Integrable (fun y : ℝ => y ^ q) (logLogisticMeasure (Real.exp μ) s⁻¹) ↔ |q| < 1 / s := by
  rw [integrable_rpow_logLogisticMeasure_iff (Real.exp_pos μ) (inv_pos.mpr hs) q, one_div]

/-- Repaired real-moment formula for `logLogisticMeasure (exp μ) s⁻¹` when `0 < |q| < 1 / s`. -/
theorem integral_rpow_logLogisticMeasure_exp_inv {μ s q : ℝ} (hs : 0 < s) (hq : |q| < 1 / s)
    (hq0 : q ≠ 0) :
    ∫ y, y ^ q ∂logLogisticMeasure (Real.exp μ) s⁻¹ =
      Real.exp (q * μ) * (Real.pi * q * s / Real.sin (Real.pi * q * s)) := by
  have hq' : |q| < s⁻¹ := by simpa [one_div] using hq
  rw [integral_rpow_logLogisticMeasure (Real.exp_pos μ) hq']
  rw [Real.rpow_def_of_pos (Real.exp_pos μ), Real.log_exp, mul_comm μ q, div_inv_eq_mul,
    mul_assoc, gamma_one_add_mul_gamma_one_sub (mul_ne_zero hq0 hs.ne')]
  ring_nf

private lemma ofReal_exp_cpow (x : ℝ) (α : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ α = Complex.exp (α * (x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]

private lemma aestronglyMeasurable_cpow_logLogistic (μ : ℝ) {s : ℝ} (α : ℂ) :
    AEStronglyMeasurable (fun y : ℝ => (y : ℂ) ^ α)
      (logLogisticMeasure (Real.exp μ) s⁻¹) := by
  have hmeas : Measurable (fun y : ℝ => Complex.exp (α * (Real.log y : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))
  refine hmeas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_Ioi_logLogisticMeasure (Real.exp μ) s⁻¹] with y hy
  have hy0 : (0 : ℝ) < y := hy
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne'),
    ← Complex.ofReal_log hy0.le, mul_comm]

/-- Exact integrability strip for complex `α`-moments of `logLogisticMeasure (exp μ) s⁻¹`:
`y ↦ (y : ℂ) ^ α` is integrable if and only if `|Re(α)| < 1 / s` (repaired Appendix E.4). -/
theorem integrable_cpow_logLogisticMeasure_exp_inv_iff {μ s : ℝ} (hs : 0 < s) (α : ℂ) :
    Integrable (fun y : ℝ => (y : ℂ) ^ α) (logLogisticMeasure (Real.exp μ) s⁻¹) ↔
      |α.re| < 1 / s := by
  rw [← map_exp_logisticMeasure hs,
    integrable_map_measure (by rw [map_exp_logisticMeasure hs]; exact
      aestronglyMeasurable_cpow_logLogistic μ α) Real.measurable_exp.aemeasurable]
  have hcomp :
      ((fun y : ℝ => (y : ℂ) ^ α) ∘ Real.exp) = fun x : ℝ => Complex.exp (α * (x : ℂ)) := by
    ext x
    exact ofReal_exp_cpow x α
  rw [hcomp]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Complex.exp (α * (x : ℂ)))
      (logisticMeasure μ s) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  rw [← integrable_norm_iff hmeas]
  have hnorm :
      (fun x : ℝ => ‖Complex.exp (α * (x : ℂ))‖) = fun x : ℝ => Real.exp (α.re * x) := by
    ext x
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [hnorm, integrable_exp_mul_id_logisticMeasure_iff hs, abs_lt, neg_div]

/-- The zeroth complex moment of `logLogisticMeasure (exp μ) s⁻¹` equals `1`. -/
theorem integral_cpow_logLogisticMeasure_exp_inv_zero {μ s : ℝ} (hs : 0 < s) :
    ∫ y : ℝ, (y : ℂ) ^ (0 : ℂ) ∂logLogisticMeasure (Real.exp μ) s⁻¹ = 1 := by
  have : IsProbabilityMeasure (logLogisticMeasure (Real.exp μ) s⁻¹) :=
    isProbabilityMeasure_logLogisticMeasure (Real.exp_pos μ) (inv_pos.mpr hs)
  simp

/-- Repaired complex `α`-moment formula for `logLogisticMeasure (exp μ) s⁻¹` on the vertical
strip `|Re(α)| < 1 / s`, `α ≠ 0` (Appendix E.4):
`E[Y^α] = e^{α μ} * (π α s / sin (π α s))`. -/
theorem integral_cpow_logLogisticMeasure_exp_inv {μ s : ℝ} (hs : 0 < s) {α : ℂ}
    (hα : |α.re| < 1 / s) (hα0 : α ≠ 0) :
    ∫ y : ℝ, (y : ℂ) ^ α ∂logLogisticMeasure (Real.exp μ) s⁻¹ =
      Complex.exp (α * (μ : ℂ)) *
        ((Real.pi : ℂ) * α * (s : ℂ) / Complex.sin ((Real.pi : ℂ) * α * (s : ℂ))) := by
  have hmeas_y := aestronglyMeasurable_cpow_logLogistic μ (s := s) α
  rw [← map_exp_logisticMeasure hs] at hmeas_y ⊢
  rw [integral_map Real.measurable_exp.aemeasurable hmeas_y]
  simp_rw [ofReal_exp_cpow]
  have haff : (logisticMeasure 0 1).map (fun t : ℝ => μ + s * t) = logisticMeasure μ s := by
    rw [map_affine_logisticMeasure 0 1 hs.ne', mul_zero, add_zero, abs_of_pos hs, mul_one]
  have hmeas_x : AEStronglyMeasurable (fun x : ℝ => Complex.exp (α * (x : ℂ)))
      ((logisticMeasure 0 1).map (fun t : ℝ => μ + s * t)) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  rw [← haff, integral_map (by fun_prop) hmeas_x]
  have hsplit :
      (fun t : ℝ => Complex.exp (α * ((μ + s * t : ℝ) : ℂ))) =
        fun t : ℝ => Complex.exp (α * (μ : ℂ)) * Complex.exp (-(-(α * (s : ℂ))) * (t : ℂ)) := by
    ext t
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hsplit, integral_const_mul]
  have hw1 : -1 < (-(α * (s : ℂ))).re := by
    have hlt := (abs_lt.mp hα).2
    have hmul : α.re * s < 1 := (lt_div_iff₀ hs).mp hlt
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    linarith
  have hw2 : (-(α * (s : ℂ))).re < 1 := by
    have hlt : -(1 / s) < α.re := (abs_lt.mp hα).1
    have hlt' : (-1 : ℝ) / s < α.re := by rwa [neg_div]
    have hmul : -1 < α.re * s := (div_lt_iff₀ hs).mp hlt'
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    linarith
  have hw0 : -(α * (s : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hα0 (Complex.ofReal_ne_zero.mpr hs.ne'))
  rw [integral_exp_neg_mul_standardLogistic_complex hw1 hw2 hw0]
  congr 1
  have hmul_neg : (Real.pi : ℂ) * -(α * (s : ℂ)) = -((Real.pi : ℂ) * α * (s : ℂ)) := by ring
  rw [hmul_neg, Complex.sin_neg, neg_div_neg_eq]

/-- Exact existence threshold for the mean of `logLogisticMeasure (exp μ) s⁻¹`: it exists if
and only if `s < 1`. -/
theorem integrable_id_logLogisticMeasure_exp_inv_iff {μ s : ℝ} (hs : 0 < s) :
    Integrable id (logLogisticMeasure (Real.exp μ) s⁻¹) ↔ s < 1 := by
  rw [integrable_id_logLogisticMeasure_iff (Real.exp_pos μ) (inv_pos.mpr hs),
    one_lt_inv_iff₀]
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

/-- Repaired mean formula for `logLogisticMeasure (exp μ) s⁻¹` when `0 < s < 1`. -/
theorem integral_id_logLogisticMeasure_exp_inv {μ s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∫ y, y ∂logLogisticMeasure (Real.exp μ) s⁻¹ =
      Real.exp μ * (Real.pi * s / Real.sin (Real.pi * s)) := by
  have h1 : 1 < s⁻¹ := one_lt_inv_iff₀.mpr ⟨hs, hs1⟩
  rw [integral_id_logLogisticMeasure (Real.exp_pos μ) h1, div_inv_eq_mul, one_mul, mul_assoc,
    gamma_one_add_mul_gamma_one_sub hs.ne']

/-- Exact existence threshold for the second moment of `logLogisticMeasure (exp μ) s⁻¹`: it
exists if and only if `s < 1 / 2`. -/
theorem integrable_sq_logLogisticMeasure_exp_inv_iff {μ s : ℝ} (hs : 0 < s) :
    Integrable (fun y : ℝ => y ^ 2) (logLogisticMeasure (Real.exp μ) s⁻¹) ↔ s < 1 / 2 := by
  rw [integrable_pow_logLogisticMeasure_iff (Real.exp_pos μ) (inv_pos.mpr hs) 2]
  simp only [Nat.cast_ofNat]
  rw [lt_inv_comm₀ (by norm_num) hs, one_div]

/-- Repaired variance formula for `logLogisticMeasure (exp μ) s⁻¹` when `0 < s < 1 / 2`. -/
theorem variance_id_logLogisticMeasure_exp_inv {μ s : ℝ} (hs : 0 < s) (hs2 : s < 1 / 2) :
    Var[id; logLogisticMeasure (Real.exp μ) s⁻¹] =
      Real.exp (2 * μ) *
        (2 * Real.pi * s / Real.sin (2 * Real.pi * s) -
          (Real.pi * s / Real.sin (Real.pi * s)) ^ 2) := by
  have h2 : (2 : ℝ) < s⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hs]
    simpa [one_div] using hs2
  rw [variance_id_logLogisticMeasure (Real.exp_pos μ) h2]
  have hexp2 : Real.exp μ ^ 2 = Real.exp (2 * μ) := by
    rw [sq, ← Real.exp_add, two_mul]
  rw [hexp2, div_inv_eq_mul, div_inv_eq_mul, one_mul]
  rw [gamma_one_add_mul_gamma_one_sub (mul_ne_zero two_ne_zero hs.ne'),
    gamma_one_add_mul_gamma_one_sub hs.ne']
  ring_nf

/-- Disproof of the claimed `s < 2` existence threshold for the log-logistic mean: at `s = 1`
(which satisfies `0 < s < 2`), the identity function is not integrable. -/
theorem erratum_logLogistic_mean_existence_threshold :
    ¬ Integrable id (logLogisticMeasure (Real.exp 0) (1 : ℝ)⁻¹) := by
  rw [integrable_id_logLogisticMeasure_exp_inv_iff zero_lt_one]
  exact lt_irrefl 1

/-- Disproof of the claimed `s < 1` existence threshold for the log-logistic variance: at
`s = 1 / 2` (which satisfies `0 < s < 1`), the squared function is not integrable. -/
theorem erratum_logLogistic_var_existence_threshold :
    ¬ Integrable (fun y : ℝ => y ^ 2) (logLogisticMeasure (Real.exp 0) (1 / 2 : ℝ)⁻¹) := by
  rw [integrable_sq_logLogisticMeasure_exp_inv_iff (by norm_num)]
  exact lt_irrefl (1 / 2)

/-- Disproof of the literal log-logistic mean formula at `μ = 0, s = 1 / 3` (`0 < s < 1`): the
true mean is `2 π / (3 √3)` whereas the formula with the dropped factor `2` yields `π / 6`. -/
theorem erratum_logLogistic_mean_formula :
    ∫ y, y ∂logLogisticMeasure (Real.exp 0) (1 / 3 : ℝ)⁻¹ ≠
      (1 / 4) * Real.exp 0 * (Real.pi * (1 / 3) / Real.sin (Real.pi * (1 / 3) / 2)) := by
  rw [integral_id_logLogisticMeasure_exp_inv (by norm_num) (by norm_num)]
  have h2 : Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 6 := by ring
  have h1 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
  rw [h2, h1, Real.exp_zero, Real.sin_pi_div_three, Real.sin_pi_div_six]
  intro h
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [h3pos.ne'] at h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt4 : Real.sqrt 3 = 4 := by nlinarith
  nlinarith

/-- Disproof of the literal log-logistic variance formula at `μ = 0, s = 1 / 3`
(`0 < s < 1 / 2`): the true variance differs strictly from the formula obtained after dropping
the factor `2` in `cosh²`. -/
theorem erratum_logLogistic_var_formula :
    Var[id; logLogisticMeasure (Real.exp 0) (1 / 3 : ℝ)⁻¹] ≠
      (1 / 4) * Real.exp (2 * 0) *
        (2 * Real.pi * (1 / 3) / Real.sin (Real.pi * (1 / 3)) -
          (1 / 4) * (Real.pi ^ 2 * (1 / 3) ^ 2 / Real.sin (Real.pi * (1 / 3) / 2) ^ 2)) := by
  rw [variance_id_logLogisticMeasure_exp_inv (by norm_num) (by norm_num)]
  have h3 : Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 6 := by ring
  have h2 : 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  have h1 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
  rw [h3, h2, Real.sin_pi_sub, h1, Real.sin_pi_div_three, Real.sin_pi_div_six]
  simp only [mul_zero, Real.exp_zero, one_mul]
  intro h
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3lt : Real.sqrt 3 < 1.8 := by nlinarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  field_simp [h3pos.ne'] at h
  have heq : 108 = 13 * Real.pi * Real.sqrt 3 := by
    have hdiv : Real.pi * (108 - 13 * Real.pi * Real.sqrt 3) = 0 := by nlinarith
    have := (mul_eq_zero.mp hdiv).resolve_left hpi_pos.ne'
    linarith
  nlinarith

end LogLogisticDistribution

end

end Papers.arxiv_2311_06041
