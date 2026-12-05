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

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_02698.ApplicationsCauchy
public import Papers.arxiv_2312_02698.ApplicationsStudentT3
public import Papers.arxiv_2312_02698.Basic
public import Papers.arxiv_2312_02698.NegativeOrder
public import Papers.arxiv_2312_02698.PositiveOrder

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.StrongLaw

/-!
# Comparison with Fractional Absolute Moments, Geometric Mean SLLN, and Errata Witnesses

Formalization of Appendix A (`main.tex:1062-1124`) of *Power means of random variables and
characterizations of distributions via fractional calculus* (`arXiv:2312.02698`), together with
compiling Lean counterexamples on intended-domain carriers for the three typographical
discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

- `cos_mul_expect_norm_rpow_le_norm_expect_cpow`,
  `expect_norm_rpow_le_norm_expect_cpow_div_cos`: sharp comparison `E[|Z|^p] ≤ |E[Z^p]| /
  cos(pπ/2)` for `|p| ≤ 1` and `\overline{\mathbb{H}}`-valued (or
  `-\overline{\mathbb{H}} \setminus (-\infty, 0)`-valued) random variables (Proposition A.1).
- `cos_mul_expect_norm_rpow_le_norm_expect_cpow_complex`,
  `expect_norm_rpow_le_norm_expect_cpow_div_cos_complex`: sharp comparison `E[|Z|^p] ≤ |E[Z^p]| /
  cos(pπ)` for `|p| < 1/2` and arbitrary complex random variables (Proposition A.2).
- `remark_A3_sharpness`, `remark_A3_zero_expect`: sharpness and vanishing witnesses from Remark A.3.
- `geomMeanMartingale`, `expect_geomMeanMartingale`, `tendsto_geomMean_ae`: the normalized
  fractional-power product martingale and strong law of large numbers for geometric means
  (`main.tex:1110-1124`).
- `erratum_cor2_7_i_counterexample`, `erratum_lem3_2_ii_counterexample`,
  `erratum_eq5_13_studentT3_counterexample`: compiling counterexamples for
  `README.md#formalization-notes`.
-/

noncomputable section

@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2312_02698

/-! ### Pointwise phase-projection inequalities for complex powers -/

private lemma cpow_ofReal_eq_norm_rpow_mul_exp_arg {z : ℂ} (hz0 : z ≠ 0) (p : ℝ) :
    z ^ (p : ℂ) = ((‖z‖ ^ p : ℝ) : ℂ) * Complex.exp (I * ((p * z.arg : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero hz0, ← Complex.re_add_im (Complex.log z),
    Complex.log_re, Complex.log_im]
  have hsplit : (((Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * I) * (p : ℂ)) =
      ((Real.log ‖z‖ * p : ℝ) : ℂ) + I * ((p * z.arg : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz0)]

private lemma cos_mul_norm_rpow_le_re_of_closedUpperHalfPlane
    {p : ℝ} (hp : |p| ≤ 1) {z : ℂ} (hz : z ∈ closedUpperHalfPlane) :
    Real.cos (p * Real.pi / 2) * ‖z‖ ^ p ≤
      (Complex.exp (-I * ((p * Real.pi / 2 : ℝ) : ℂ)) * z ^ (p : ℂ)).re := by
  by_cases hz0 : z = 0
  · subst hz0
    by_cases hp0 : p = 0
    · subst hp0; simp
    · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp0), Real.zero_rpow hp0]
  · have harg_nn : 0 ≤ z.arg := arg_nonneg_of_mem_closedUpperHalfPlane hz
    have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
    have hdiff_abs : |z.arg - Real.pi / 2| ≤ Real.pi / 2 := by
      rw [abs_le]; constructor <;> linarith
    have habs_le : |p * (z.arg - Real.pi / 2)| ≤ |p * Real.pi / 2| := by
      rw [abs_mul, show p * Real.pi / 2 = p * (Real.pi / 2) by ring, abs_mul,
        abs_of_pos Real.pi_div_two_pos]
      exact mul_le_mul_of_nonneg_left hdiff_abs (abs_nonneg p)
    have hcos_le : Real.cos (p * Real.pi / 2) ≤ Real.cos (p * (z.arg - Real.pi / 2)) := by
      rw [← Real.cos_abs (p * Real.pi / 2), ← Real.cos_abs (p * (z.arg - Real.pi / 2))]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ habs_le
      have h1 : |p * Real.pi / 2| ≤ 1 * (Real.pi / 2) := by
        rw [show p * Real.pi / 2 = p * (Real.pi / 2) by ring, abs_mul,
          abs_of_pos Real.pi_div_two_pos]
        exact mul_le_mul_of_nonneg_right hp Real.pi_div_two_pos.le
      linarith [Real.pi_pos]
    have hprod : Complex.exp (-I * ((p * Real.pi / 2 : ℝ) : ℂ)) * z ^ (p : ℂ) =
        ((‖z‖ ^ p : ℝ) : ℂ) * Complex.exp (I * ((p * (z.arg - Real.pi / 2) : ℝ) : ℂ)) := by
      rw [cpow_ofReal_eq_norm_rpow_mul_exp_arg hz0 p]
      calc
        Complex.exp (-I * ((p * Real.pi / 2 : ℝ) : ℂ)) *
            (((‖z‖ ^ p : ℝ) : ℂ) * Complex.exp (I * ((p * z.arg : ℝ) : ℂ)))
            = ((‖z‖ ^ p : ℝ) : ℂ) *
                (Complex.exp (-I * ((p * Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (I * ((p * z.arg : ℝ) : ℂ))) := by ring
        _ = ((‖z‖ ^ p : ℝ) : ℂ) *
              Complex.exp (-I * ((p * Real.pi / 2 : ℝ) : ℂ) +
                I * ((p * z.arg : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]
        _ = ((‖z‖ ^ p : ℝ) : ℂ) *
              Complex.exp (I * ((p * (z.arg - Real.pi / 2) : ℝ) : ℂ)) := by
              congr 2; push_cast; ring
    have hre : (Complex.exp (-I * ((p * Real.pi / 2 : ℝ) : ℂ)) * z ^ (p : ℂ)).re =
        ‖z‖ ^ p * Real.cos (p * (z.arg - Real.pi / 2)) := by
      rw [hprod, mul_comm I _, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
      ring
    rw [hre, mul_comm]
    exact mul_le_mul_of_nonneg_left hcos_le (Real.rpow_nonneg (norm_nonneg z) p)

private lemma cos_mul_norm_rpow_le_re_of_closedLowerHalfPlane
    {p : ℝ} (hp : |p| ≤ 1) {z : ℂ} (hz : z ∈ closedLowerHalfPlane) (hz_arg : z.arg ≠ Real.pi) :
    Real.cos (p * Real.pi / 2) * ‖z‖ ^ p ≤
      (Complex.exp (I * ((p * Real.pi / 2 : ℝ) : ℂ)) * z ^ (p : ℂ)).re := by
  by_cases hz0 : z = 0
  · subst hz0
    by_cases hp0 : p = 0
    · subst hp0; simp
    · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp0), Real.zero_rpow hp0]
  · have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    have harg_le : z.arg ≤ 0 := by
      rcases lt_or_eq_of_le (mem_closedLowerHalfPlane_iff.mp hz) with him | him
      · exact (Complex.arg_neg_iff.mpr him).le
      · by_contra hpos
        push Not at hpos
        have hsin_pos : 0 < Real.sin z.arg :=
          Real.sin_pos_of_pos_of_lt_pi hpos (lt_of_le_of_ne (Complex.arg_le_pi z) hz_arg)
        have hsin_eq : Real.sin z.arg = z.im / ‖z‖ := Complex.sin_arg z
        rw [him, zero_div] at hsin_eq
        linarith
    have hdiff_abs : |z.arg + Real.pi / 2| ≤ Real.pi / 2 := by
      rw [abs_le]; constructor <;> linarith
    have habs_le : |p * (z.arg + Real.pi / 2)| ≤ |p * Real.pi / 2| := by
      rw [abs_mul, show p * Real.pi / 2 = p * (Real.pi / 2) by ring, abs_mul,
        abs_of_pos Real.pi_div_two_pos]
      exact mul_le_mul_of_nonneg_left hdiff_abs (abs_nonneg p)
    have hcos_le : Real.cos (p * Real.pi / 2) ≤ Real.cos (p * (z.arg + Real.pi / 2)) := by
      rw [← Real.cos_abs (p * Real.pi / 2), ← Real.cos_abs (p * (z.arg + Real.pi / 2))]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ habs_le
      have h1 : |p * Real.pi / 2| ≤ 1 * (Real.pi / 2) := by
        rw [show p * Real.pi / 2 = p * (Real.pi / 2) by ring, abs_mul,
          abs_of_pos Real.pi_div_two_pos]
        exact mul_le_mul_of_nonneg_right hp Real.pi_div_two_pos.le
      linarith [Real.pi_pos]
    have hprod : Complex.exp (I * ((p * Real.pi / 2 : ℝ) : ℂ)) * z ^ (p : ℂ) =
        ((‖z‖ ^ p : ℝ) : ℂ) * Complex.exp (I * ((p * (z.arg + Real.pi / 2) : ℝ) : ℂ)) := by
      rw [cpow_ofReal_eq_norm_rpow_mul_exp_arg hz0 p]
      calc
        Complex.exp (I * ((p * Real.pi / 2 : ℝ) : ℂ)) *
            (((‖z‖ ^ p : ℝ) : ℂ) * Complex.exp (I * ((p * z.arg : ℝ) : ℂ)))
            = ((‖z‖ ^ p : ℝ) : ℂ) *
                (Complex.exp (I * ((p * Real.pi / 2 : ℝ) : ℂ)) *
                  Complex.exp (I * ((p * z.arg : ℝ) : ℂ))) := by ring
        _ = ((‖z‖ ^ p : ℝ) : ℂ) *
              Complex.exp (I * ((p * Real.pi / 2 : ℝ) : ℂ) +
                I * ((p * z.arg : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]
        _ = ((‖z‖ ^ p : ℝ) : ℂ) *
              Complex.exp (I * ((p * (z.arg + Real.pi / 2) : ℝ) : ℂ)) := by
              congr 2; push_cast; ring
    have hre : (Complex.exp (I * ((p * Real.pi / 2 : ℝ) : ℂ)) * z ^ (p : ℂ)).re =
        ‖z‖ ^ p * Real.cos (p * (z.arg + Real.pi / 2)) := by
      rw [hprod, mul_comm I _, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
      ring
    rw [hre, mul_comm]
    exact mul_le_mul_of_nonneg_left hcos_le (Real.rpow_nonneg (norm_nonneg z) p)

private lemma cos_mul_norm_rpow_le_re_complex
    {p : ℝ} (hp : |p| ≤ 1) (z : ℂ) :
    Real.cos (p * Real.pi) * ‖z‖ ^ p ≤ (z ^ (p : ℂ)).re := by
  by_cases hz0 : z = 0
  · subst hz0
    by_cases hp0 : p = 0
    · subst hp0; simp
    · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp0), Real.zero_rpow hp0]
  · have harg_abs : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
    have habs_le : |p * z.arg| ≤ |p * Real.pi| := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left harg_abs (abs_nonneg p)
    have hcos_le : Real.cos (p * Real.pi) ≤ Real.cos (p * z.arg) := by
      rw [← Real.cos_abs (p * Real.pi), ← Real.cos_abs (p * z.arg)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ habs_le
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hre : (z ^ (p : ℂ)).re = ‖z‖ ^ p * Real.cos (p * z.arg) := by
      rw [cpow_ofReal_eq_norm_rpow_mul_exp_arg hz0 p, mul_comm I _, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
      ring
    rw [hre, mul_comm]
    exact mul_le_mul_of_nonneg_left hcos_le (Real.rpow_nonneg (norm_nonneg z) p)

private lemma integrable_cpow_of_norm_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) P) :
    Integrable (fun ω ↦ Z ω ^ (p : ℂ)) P := by
  by_cases hp0 : p = 0
  · subst hp0
    have heq : (fun ω ↦ Z ω ^ ((0 : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext ω; simp
    have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := by simpa using hZ_int
    rw [heq]
    exact h1.mono' aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
  · refine hZ_int.mono'
      ((measurable_cpow_const_app (p : ℂ)).comp_aemeasurable hZ_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_cpow_ofReal hp0]

/-! ### Propositions A.1 and A.2 and Remark A.3 (`main.tex:1067-1108`) -/

/-- Proposition A.1 (`main.tex:1067-1074`, `prop:frac-abs-compare`), unnormalized form:
for `|p| ≤ 1` and an `\overline{\mathbb{H}}`-valued (or `-\overline{\mathbb{H}} \setminus
(-\infty, 0)`-valued) random variable `Z` with `E[|Z|^p] < \infty`,
`\cos(p \pi / 2) E[|Z|^p] \le |E[Z^p]|`. -/
theorem cos_mul_expect_norm_rpow_le_norm_expect_cpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp : |p| ≤ 1)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P)
    (hZ_mem : (∀ ω, Z ω ∈ closedUpperHalfPlane) ∨
      (∀ ω, Z ω ∈ closedLowerHalfPlane ∧ (Z ω).arg ≠ Real.pi))
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) P) :
    Real.cos (p * Real.pi / 2) * ∫ ω, ‖Z ω‖ ^ p ∂P ≤
      ‖∫ ω, Z ω ^ (p : ℂ) ∂P‖ := by
  have hint_cpow : Integrable (fun ω ↦ Z ω ^ (p : ℂ)) P :=
    integrable_cpow_of_norm_rpow hZ_meas hZ_int
  rcases hZ_mem with hup | hlow
  · set u : ℂ := Complex.exp (-I * ((p * Real.pi / 2 : ℝ) : ℂ))
    have hu_norm : ‖u‖ = 1 := by
      have hu' : u = Complex.exp (((-(p * Real.pi / 2) : ℝ) : ℂ) * I) := by
        dsimp [u]; congr 1; push_cast; ring
      rw [hu', Complex.norm_exp_ofReal_mul_I]
    have h_int_le :
        (∫ ω, Real.cos (p * Real.pi / 2) * ‖Z ω‖ ^ p ∂P) ≤
          ∫ ω, (u * Z ω ^ (p : ℂ)).re ∂P :=
      integral_mono (hZ_int.const_mul _) (hint_cpow.const_mul u).re
        (fun ω ↦ cos_mul_norm_rpow_le_re_of_closedUpperHalfPlane hp (hup ω))
    have hint_re : (∫ ω, (u * Z ω ^ (p : ℂ)).re ∂P) = (∫ ω, u * Z ω ^ (p : ℂ) ∂P).re :=
      integral_re (hint_cpow.const_mul u)
    rw [integral_const_mul, hint_re, integral_const_mul] at h_int_le
    calc
      Real.cos (p * Real.pi / 2) * ∫ ω, ‖Z ω‖ ^ p ∂P
          ≤ (u * ∫ ω, Z ω ^ (p : ℂ) ∂P).re := h_int_le
      _ ≤ ‖u * ∫ ω, Z ω ^ (p : ℂ) ∂P‖ := Complex.re_le_norm _
      _ = ‖∫ ω, Z ω ^ (p : ℂ) ∂P‖ := by rw [norm_mul, hu_norm, one_mul]
  · set u : ℂ := Complex.exp (I * ((p * Real.pi / 2 : ℝ) : ℂ))
    have hu_norm : ‖u‖ = 1 := by
      have hu' : u = Complex.exp (((p * Real.pi / 2 : ℝ) : ℂ) * I) := by
        dsimp [u]; congr 1; push_cast; ring
      rw [hu', Complex.norm_exp_ofReal_mul_I]
    have h_int_le :
        (∫ ω, Real.cos (p * Real.pi / 2) * ‖Z ω‖ ^ p ∂P) ≤
          ∫ ω, (u * Z ω ^ (p : ℂ)).re ∂P :=
      integral_mono (hZ_int.const_mul _) (hint_cpow.const_mul u).re
        (fun ω ↦ cos_mul_norm_rpow_le_re_of_closedLowerHalfPlane hp (hlow ω).1 (hlow ω).2)
    have hint_re : (∫ ω, (u * Z ω ^ (p : ℂ)).re ∂P) = (∫ ω, u * Z ω ^ (p : ℂ) ∂P).re :=
      integral_re (hint_cpow.const_mul u)
    rw [integral_const_mul, hint_re, integral_const_mul] at h_int_le
    calc
      Real.cos (p * Real.pi / 2) * ∫ ω, ‖Z ω‖ ^ p ∂P
          ≤ (u * ∫ ω, Z ω ^ (p : ℂ) ∂P).re := h_int_le
      _ ≤ ‖u * ∫ ω, Z ω ^ (p : ℂ) ∂P‖ := Complex.re_le_norm _
      _ = ‖∫ ω, Z ω ^ (p : ℂ) ∂P‖ := by rw [norm_mul, hu_norm, one_mul]

/-- Proposition A.1 (`main.tex:1067-1074`, `prop:frac-abs-compare`), quotient form for `|p| < 1`:
`E[|Z|^p] \le |E[Z^p]| / \cos(p \pi / 2)`. -/
theorem expect_norm_rpow_le_norm_expect_cpow_div_cos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp : |p| < 1)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P)
    (hZ_mem : (∀ ω, Z ω ∈ closedUpperHalfPlane) ∨
      (∀ ω, Z ω ∈ closedLowerHalfPlane ∧ (Z ω).arg ≠ Real.pi))
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) P) :
    ∫ ω, ‖Z ω‖ ^ p ∂P ≤
      ‖∫ ω, Z ω ^ (p : ℂ) ∂P‖ / Real.cos (p * Real.pi / 2) := by
  have hcos_pos : 0 < Real.cos (p * Real.pi / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · rw [abs_lt] at hp; nlinarith [Real.pi_pos]
    · rw [abs_lt] at hp; nlinarith [Real.pi_pos]
  rw [le_div_iff₀ hcos_pos, mul_comm]
  exact cos_mul_expect_norm_rpow_le_norm_expect_cpow hp.le hZ_meas hZ_mem hZ_int

/-- Proposition A.2 (`main.tex:1093-1098`), unnormalized form: for `|p| ≤ 1` and an arbitrary
complex-valued random variable `Z` with `E[|Z|^p] < \infty`,
`\cos(p \pi) E[|Z|^p] \le |E[Z^p]|`. -/
theorem cos_mul_expect_norm_rpow_le_norm_expect_cpow_complex
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp : |p| ≤ 1)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) P) :
    Real.cos (p * Real.pi) * ∫ ω, ‖Z ω‖ ^ p ∂P ≤
      ‖∫ ω, Z ω ^ (p : ℂ) ∂P‖ := by
  have hint_cpow : Integrable (fun ω ↦ Z ω ^ (p : ℂ)) P :=
    integrable_cpow_of_norm_rpow hZ_meas hZ_int
  have h_int_le :
      (∫ ω, Real.cos (p * Real.pi) * ‖Z ω‖ ^ p ∂P) ≤
        ∫ ω, (Z ω ^ (p : ℂ)).re ∂P :=
    integral_mono (hZ_int.const_mul _) hint_cpow.re
      (fun ω ↦ cos_mul_norm_rpow_le_re_complex hp (Z ω))
  have hint_re : (∫ ω, (Z ω ^ (p : ℂ)).re ∂P) = (∫ ω, Z ω ^ (p : ℂ) ∂P).re :=
    integral_re hint_cpow
  rw [integral_const_mul, hint_re] at h_int_le
  exact h_int_le.trans (Complex.re_le_norm _)

/-- Proposition A.2 (`main.tex:1093-1098`), quotient form for `|p| < 1/2`:
`E[|Z|^p] \le |E[Z^p]| / \cos(p \pi)`. -/
theorem expect_norm_rpow_le_norm_expect_cpow_div_cos_complex
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp : |p| < 1 / 2)
    {Z : Ω → ℂ} (hZ_meas : AEMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) P) :
    ∫ ω, ‖Z ω‖ ^ p ∂P ≤
      ‖∫ ω, Z ω ^ (p : ℂ) ∂P‖ / Real.cos (p * Real.pi) := by
  have hcos_pos : 0 < Real.cos (p * Real.pi) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · rw [abs_lt] at hp; nlinarith [Real.pi_pos]
    · rw [abs_lt] at hp; nlinarith [Real.pi_pos]
  rw [le_div_iff₀ hcos_pos, mul_comm]
  exact cos_mul_expect_norm_rpow_le_norm_expect_cpow_complex (by linarith) hZ_meas hZ_int

/-- Remark A.3 (i) (`main.tex:1102-1104`): for `|p| ≤ 1` and `P(Z = 1) = P(Z = -1) = 1/2`,
`E[|Z|^p] = 1` and `|E[Z^p]| = \cos(p\pi/2)`, proving sharpness of Proposition A.1. -/
theorem remark_A3_sharpness {p : ℝ} (hp : |p| ≤ 1) :
    let P : Measure Bool := (1 / 2 : ENNReal) • Measure.count
    let Z : Bool → ℂ := fun b ↦ if b then 1 else -1
    (∫ b, ‖Z b‖ ^ p ∂P) = 1 ∧
      ‖∫ b, Z b ^ (p : ℂ) ∂P‖ = Real.cos (p * Real.pi / 2) := by
  intro P Z
  have h_int_norm : (∫ b, ‖Z b‖ ^ p ∂P) = 1 := by
    simp [P, Z, integral_fintype]
    ring
  have h_neg_one : (-1 : ℂ) ^ (p : ℂ) = Complex.exp (((p * Real.pi : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    congr 1; push_cast; ring
  have h_int_cpow : (∫ b, Z b ^ (p : ℂ) ∂P) =
      ((1 / 2 : ℝ) : ℂ) * (1 + Complex.exp (((p * Real.pi : ℝ) : ℂ) * I)) := by
    simp [P, Z, integral_fintype, h_neg_one]
    ring
  have h_factor : (1 : ℂ) + Complex.exp (((p * Real.pi : ℝ) : ℂ) * I) =
      (2 : ℂ) * ((Real.cos (p * Real.pi / 2) : ℝ) : ℂ) *
        Complex.exp (((p * Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero]
      have h2 := Real.cos_two_mul (p * Real.pi / 2)
      have harg : 2 * (p * Real.pi / 2) = p * Real.pi := by ring
      rw [harg] at h2
      linarith
    · simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
      have h2 := Real.sin_two_mul (p * Real.pi / 2)
      have harg : 2 * (p * Real.pi / 2) = p * Real.pi := by ring
      rw [harg] at h2
      linarith
  have hcos_nn : 0 ≤ Real.cos (p * Real.pi / 2) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · rw [abs_le] at hp; nlinarith [Real.pi_pos]
    · rw [abs_le] at hp; nlinarith [Real.pi_pos]
  refine ⟨h_int_norm, ?_⟩
  rw [h_int_cpow, h_factor]
  have hsimp : ((1 / 2 : ℝ) : ℂ) * ((2 : ℂ) * ((Real.cos (p * Real.pi / 2) : ℝ) : ℂ) *
      Complex.exp (((p * Real.pi / 2 : ℝ) : ℂ) * I)) =
      ((Real.cos (p * Real.pi / 2) : ℝ) : ℂ) *
        Complex.exp (((p * Real.pi / 2 : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [hsimp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcos_nn,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Remark A.3 (ii) (`main.tex:1105-1107`): for `1/2 < |p| ≤ 1`, symmetric two-point phase
variables `P(Z = \exp(i\pi/(2p))) = P(Z = \exp(-i\pi/(2p))) = 1/2` satisfy `E[Z^p] = 0` and
`E[|Z|^p] = 1` (and at `p = \pm 1`, `Z \in \{1, -1\} \subset \overline{\mathbb{H}}`). -/
theorem remark_A3_zero_expect {p : ℝ} (hp : (1 / 2 < p ∧ p ≤ 1) ∨ (-1 ≤ p ∧ p < -1 / 2)) :
    let P : Measure Bool := (1 / 2 : ENNReal) • Measure.count
    let Z : Bool → ℂ := fun b ↦
      if b then Complex.exp ((Real.pi / (2 * p) : ℝ) * I)
      else Complex.exp ((-(Real.pi / (2 * p)) : ℝ) * I)
    (∫ b, Z b ^ (p : ℂ) ∂P) = 0 ∧
      (∫ b, ‖Z b‖ ^ p ∂P) = 1 := by
  intro P Z
  have hp_ne : p ≠ 0 := by rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hp_c : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_ne
  have hθ_lt : |Real.pi / (2 * p)| < Real.pi := by
    rw [abs_div, abs_of_pos Real.pi_pos, abs_mul, abs_of_pos two_pos,
      div_lt_iff₀ (by positivity)]
    rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [abs_of_pos (by linarith)]; nlinarith [Real.pi_pos]
    · rw [abs_of_neg (by linarith)]; nlinarith [Real.pi_pos]
  have hlog_pos : Complex.log (Complex.exp ((Real.pi / (2 * p) : ℝ) * I)) =
      ((Real.pi / (2 * p) : ℝ) : ℂ) * I := by
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith [(abs_lt.mp hθ_lt).1]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      exact (abs_lt.mp hθ_lt).2.le
  have hlog_neg : Complex.log (Complex.exp ((-(Real.pi / (2 * p)) : ℝ) * I)) =
      ((-(Real.pi / (2 * p)) : ℝ) : ℂ) * I := by
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith [(abs_lt.mp hθ_lt).2]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      linarith [(abs_lt.mp hθ_lt).1]
  have hcpow_true : (Complex.exp ((Real.pi / (2 * p) : ℝ) * I)) ^ (p : ℂ) = I := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog_pos]
    have hexp : ((Real.pi / (2 * p) : ℝ) : ℂ) * I * (p : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * I := by
      push_cast; field_simp [hp_c]
    rw [hexp, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcpow_false : (Complex.exp ((-(Real.pi / (2 * p)) : ℝ) * I)) ^ (p : ℂ) = -I := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog_neg]
    have hexp : ((-(Real.pi / (2 * p)) : ℝ) : ℂ) * I * (p : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * I := by
      push_cast; field_simp [hp_c]
    rw [hexp, Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨?_, ?_⟩
  · dsimp [P, Z]
    rw [integral_smul_measure, integral_fintype Integrable.of_finite, Fintype.univ_bool]
    simp only [Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      ↓reduceIte, Bool.false_eq_true, Finset.sum_singleton, Measure.real_def,
      Measure.count_singleton, ENNReal.toReal_one, one_smul, ENNReal.toReal_div,
      ENNReal.toReal_ofNat]
    rw [hcpow_true, hcpow_false, Complex.real_smul]
    push_cast
    ring
  · dsimp [P, Z]
    rw [integral_smul_measure, integral_fintype Integrable.of_finite, Fintype.univ_bool]
    simp only [Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      ↓reduceIte, Bool.false_eq_true, Finset.sum_singleton, Measure.real_def,
      Measure.count_singleton, ENNReal.toReal_one, ENNReal.toReal_div,
      ENNReal.toReal_ofNat, smul_eq_mul, Complex.norm_exp_ofReal_mul_I, Real.one_rpow]
    ring

/-! ### Martingale and Strong Law of Large Numbers for Geometric Means (`main.tex:1110-1124`) -/

/-- Normalized fractional-power product martingale `M_n = \prod_{j=0}^{n-1} Z_j^{1/(j+1+\ell)} /
E[Z_j^{1/(j+1+\ell)}]` (`main.tex:1113`). -/
noncomputable def geomMeanMartingale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℂ) (ℓ : ℕ) (n : ℕ) (ω : Ω) : ℂ :=
  ∏ j ∈ Finset.range n,
    (Z j ω ^ ((1 / ((j + 1 + ℓ : ℕ) : ℝ) : ℝ) : ℂ)) /
      (∫ ω', Z j ω' ^ ((1 / ((j + 1 + ℓ : ℕ) : ℝ) : ℝ) : ℂ) ∂P)

/-- Unbiasedness (`E[M_n] = 1`) of the geometric-mean product martingale `geomMeanMartingale`
(`main.tex:1113-1115`) for independent non-degenerate `\overline{\mathbb{H}}`-valued random
variables with `1 \le \ell` (`main.tex:1112`). -/
theorem expect_geomMeanMartingale
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_mem : ∀ j ω, Z j ω ∈ closedUpperHalfPlane)
    (hZ_nz : ∀ j, ∀ᵐ ω ∂P, Z j ω ≠ 0)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hZ_int : ∀ j, Integrable (fun ω ↦ ‖Z j ω‖ ^ (1 / ((j + 1 + ℓ : ℕ) : ℝ))) P) :
    ∀ n : ℕ, ∫ ω, geomMeanMartingale P Z ℓ n ω ∂P = 1 := by
  intro n
  let p : ℕ → ℝ := fun j ↦ 1 / ((j + 1 + ℓ : ℕ) : ℝ)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ by
    dsimp [p]; positivity
  have hp_lt_one : ∀ j, p j < 1 := fun j ↦ by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    have hnat : 1 < j + 1 + ℓ := by omega
    have h1 : (1 : ℝ) < ((j + 1 + ℓ : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa using h1
  have h_denom_ne : ∀ j, (∫ ω', Z j ω' ^ ((p j : ℝ) : ℂ) ∂P) ≠ 0 := by
    intro j
    have hcos_pos : 0 < Real.cos (p j * Real.pi / 2) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · nlinarith [hp_pos j, Real.pi_pos]
      · nlinarith [hp_lt_one j, Real.pi_pos]
    have h_norm_int_pos : 0 < ∫ ω', ‖Z j ω'‖ ^ p j ∂P := by
      refine (integral_pos_iff_support_of_nonneg
        (fun ω' ↦ Real.rpow_nonneg (norm_nonneg _) _) (hZ_int j)).mpr ?_
      have hae : ∀ᵐ ω' ∂P, ω' ∈ Function.support (fun ω'' ↦ ‖Z j ω''‖ ^ p j) := by
        filter_upwards [hZ_nz j] with ω' hω'
        simp only [Function.mem_support, ne_eq]
        exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hω') _).ne'
      have hcompl : P (Function.support (fun ω'' ↦ ‖Z j ω''‖ ^ p j))ᶜ = 0 :=
        ae_iff.mp hae
      by_contra hle
      rw [not_lt, nonpos_iff_eq_zero] at hle
      have huniv : P univ = 0 := nonpos_iff_eq_zero.mp <| by
        calc
          P univ = P (Function.support (fun ω'' ↦ ‖Z j ω''‖ ^ p j) ∪
              (Function.support (fun ω'' ↦ ‖Z j ω''‖ ^ p j))ᶜ) := by
            rw [union_compl_self]
          _ ≤ P (Function.support (fun ω'' ↦ ‖Z j ω''‖ ^ p j)) +
              P (Function.support (fun ω'' ↦ ‖Z j ω''‖ ^ p j))ᶜ :=
            measure_union_le _ _
          _ = 0 := by rw [hle, hcompl, add_zero]
      exact IsProbabilityMeasure.ne_zero P (Measure.measure_univ_eq_zero.mp huniv)
    have hcmp := cos_mul_expect_norm_rpow_le_norm_expect_cpow
      (by rw [abs_of_pos (hp_pos j)]; exact (hp_lt_one j).le)
      (hZ_meas j).aemeasurable (Or.inl (hZ_mem j)) (hZ_int j)
    intro hzero
    rw [hzero, norm_zero] at hcmp
    linarith [mul_pos hcos_pos h_norm_int_pos]
  let g : ℕ → ℂ → ℂ := fun j z ↦
    (z ^ ((p j : ℝ) : ℂ)) / (∫ ω', Z j ω' ^ ((p j : ℝ) : ℂ) ∂P)
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    (measurable_cpow_const_app ((p j : ℝ) : ℂ)).div_const _
  have hZ_fin_indep : iIndepFun (fun i : Fin n ↦ Z i.1) P :=
    ProbabilityTheory.iIndepFun.precomp (g := Fin.val) Fin.val_injective hZ_indep
  have hprod_fin :
      (∫ ω, ∏ i : Fin n, g i.1 (Z i.1 ω) ∂P) = ∏ i : Fin n, ∫ ω, g i.1 (Z i.1 ω) ∂P :=
    ProbabilityTheory.iIndepFun.integral_fun_prod_comp hZ_fin_indep
      (fun i ↦ (hZ_meas i.1).aemeasurable) (fun i ↦ (hg_meas i.1).aestronglyMeasurable)
  change (∫ ω, ∏ j ∈ Finset.range n, g j (Z j ω) ∂P) = 1
  simp only [← Fin.prod_univ_eq_prod_range]
  rw [hprod_fin]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  dsimp [g]
  rw [integral_div, div_self (h_denom_ne i.1)]

/-- Strong law of large numbers for geometric means (`main.tex:1123`): for i.i.d. complex
random variables `(Z_n)_{n \ge 0}` (in particular `\overline{\mathbb{H}}`-valued) with
`Z_0 \ne 0` a.s. and `\log |Z_0| \in L^1(P)`, `\prod_{j=0}^{n-1} Z_j^{1/n} \to \exp(E[\log Z_0])`
almost surely as `n \to \infty`. -/
theorem tendsto_geomMean_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_pair : Pairwise (Function.onFun (IndepFun · · P) Z))
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hZ_nz : ∀ᵐ ω ∂P, Z 0 ω ≠ 0)
    (hZ_log_int : Integrable (fun ω ↦ |Real.log ‖Z 0 ω‖|) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (Z j ω) ^ ((1 / (n : ℝ) : ℝ) : ℂ))
      atTop (nhds (Complex.exp (∫ ω', Complex.log (Z 0 ω') ∂P))) := by
  let W : ℕ → Ω → ℂ := fun j ω ↦ Complex.log (Z j ω)
  have hW_meas : ∀ j, Measurable (W j) := fun j ↦
    Complex.measurable_log.comp (hZ_meas j)
  have hW_re_pair : Pairwise (Function.onFun (IndepFun · · P) (fun j ω ↦ (W j ω).re)) :=
    hZ_pair.mono fun i j hij ↦ hij.comp (Complex.measurable_re.comp Complex.measurable_log)
      (Complex.measurable_re.comp Complex.measurable_log)
  have hW_im_pair : Pairwise (Function.onFun (IndepFun · · P) (fun j ω ↦ (W j ω).im)) :=
    hZ_pair.mono fun i j hij ↦ hij.comp (Complex.measurable_im.comp Complex.measurable_log)
      (Complex.measurable_im.comp Complex.measurable_log)
  have hW_re_ident : ∀ j, IdentDistrib (fun ω ↦ (W j ω).re) (fun ω ↦ (W 0 ω).re) P P :=
    fun j ↦ (hZ_ident j).comp (Complex.measurable_re.comp Complex.measurable_log)
  have hW_im_ident : ∀ j, IdentDistrib (fun ω ↦ (W j ω).im) (fun ω ↦ (W 0 ω).im) P P :=
    fun j ↦ (hZ_ident j).comp (Complex.measurable_im.comp Complex.measurable_log)
  have hW_re_int : Integrable (fun ω ↦ (W 0 ω).re) P := by
    refine hZ_log_int.mono'
      ((Complex.measurable_re.comp Complex.measurable_log).comp (hZ_meas 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp [W, Complex.log_re]
  have hW_im_int : Integrable (fun ω ↦ (W 0 ω).im) P := by
    refine (integrable_const Real.pi).mono'
      ((Complex.measurable_im.comp Complex.measurable_log).comp (hZ_meas 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simpa [W, Complex.log_im] using Complex.abs_arg_le_pi (Z 0 ω)
  have hW_int : Integrable (W 0) P := by
    refine (hZ_log_int.add (integrable_const Real.pi)).mono'
      ((hW_meas 0).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    dsimp [W]
    calc
      ‖Complex.log (Z 0 ω)‖ ≤ |(Complex.log (Z 0 ω)).re| + |(Complex.log (Z 0 ω)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ |Real.log ‖Z 0 ω‖| + Real.pi := by
        rw [Complex.log_re, Complex.log_im]
        gcongr
        exact Complex.abs_arg_le_pi (Z 0 ω)
  have hslln_re := strong_law_ae (fun j ω ↦ (W j ω).re) hW_re_int hW_re_pair hW_re_ident
  have hslln_im := strong_law_ae (fun j ω ↦ (W j ω).im) hW_im_int hW_im_pair hW_im_ident
  have hZ_nz_all : ∀ᵐ ω ∂P, ∀ j : ℕ, Z j ω ≠ 0 := by
    rw [ae_all_iff]
    intro j
    have hmap : Measure.map (Z j) P = Measure.map (Z 0) P := (hZ_ident j).map_eq
    have h0_set : P {ω | Z 0 ω = 0} = 0 := by
      simpa only [ae_iff, Classical.not_not] using hZ_nz
    have hj_set : P {ω | Z j ω = 0} = 0 := by
      have hpre0 : {ω | Z 0 ω = 0} = Z 0 ⁻¹' {(0 : ℂ)} := rfl
      have hprej : {ω | Z j ω = 0} = Z j ⁻¹' {(0 : ℂ)} := rfl
      rw [hprej, ← Measure.map_apply (hZ_meas j) (measurableSet_singleton 0), hmap,
        Measure.map_apply (hZ_meas 0) (measurableSet_singleton 0), ← hpre0, h0_set]
    simpa only [ae_iff, Classical.not_not] using hj_set
  have hint_re : (∫ ω', W 0 ω' ∂P).re = ∫ ω', (W 0 ω').re ∂P := (integral_re hW_int).symm
  have hint_im : (∫ ω', W 0 ω' ∂P).im = ∫ ω', (W 0 ω').im ∂P := (integral_im hW_int).symm
  filter_upwards [hslln_re, hslln_im, hZ_nz_all] with ω hre_lim him_lim hnz_ω
  have h_sum_lim :
      Tendsto (fun n : ℕ ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n, W j ω)
        atTop (nhds (∫ ω', W 0 ω' ∂P)) := by
    have hre_c :
        Tendsto (fun n : ℕ ↦
          ((((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n, W j ω).re : ℂ))
          atTop (nhds ((∫ ω', W 0 ω' ∂P).re : ℂ)) := by
      rw [hint_re]
      refine (Complex.continuous_ofReal.tendsto _).comp ?_
      have hre_eq : (fun n : ℕ ↦ (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n, W j ω).re) =
          fun n : ℕ ↦ ((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, (W j ω).re) := by
        ext n
        simp [Complex.mul_re, Complex.re_sum, smul_eq_mul]
      rw [hre_eq]
      exact hre_lim
    have him_c :
        Tendsto (fun n : ℕ ↦
          ((((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n, W j ω).im : ℂ) * I)
          atTop (nhds (((∫ ω', W 0 ω' ∂P).im : ℂ) * I)) := by
      rw [hint_im]
      refine ((Complex.continuous_ofReal.tendsto _).comp ?_).mul_const I
      have him_eq : (fun n : ℕ ↦ (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n, W j ω).im) =
          fun n : ℕ ↦ ((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, (W j ω).im) := by
        ext n
        simp [Complex.mul_im, Complex.im_sum, smul_eq_mul]
      rw [him_eq]
      exact him_lim
    have hsum_split :
        (fun n : ℕ ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n, W j ω) =
        fun n : ℕ ↦
          ((((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n, W j ω).re : ℂ) +
            ((((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n, W j ω).im : ℂ) * I := by
      ext n; exact (Complex.re_add_im _).symm
    rw [hsum_split, ← Complex.re_add_im (∫ ω', W 0 ω' ∂P)]
    exact hre_c.add him_c
  have hexp_lim :
      Tendsto (fun n : ℕ ↦ Complex.exp (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n, W j ω))
        atTop (nhds (Complex.exp (∫ ω', W 0 ω' ∂P))) :=
    (Complex.continuous_exp.tendsto _).comp h_sum_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hprod_eq :
      (∏ j ∈ Finset.range n, (Z j ω) ^ ((1 / (n : ℝ) : ℝ) : ℂ)) =
        ∏ j ∈ Finset.range n, Complex.exp (((1 / (n : ℝ) : ℝ) : ℂ) * W j ω) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.cpow_def_of_ne_zero (hnz_ω j), mul_comm]
  rw [hprod_eq, ← Complex.exp_sum, Finset.mul_sum]

/-! ### Compiling Counterexamples for `README.md#formalization-notes` -/

/-- Counterexample for Erratum 1 (`cor:neg-gen-real` (i), `main.tex:344`): for `p = -1`, `n = 2`,
`\alpha = i \in \mathbb{H}`, and deterministic i.i.d. `X_1 = X_2 = 0`, the left-hand fractional
derivative evaluates to `1`, whereas the printed right-hand side with prefactor `(-i)^{1/p}`
equals `-1`. -/
theorem erratum_cor2_7_i_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let p : ℝ := -1
    let n : ℕ := 2
    let α : ℂ := I
    let X : Fin n → Unit → ℝ := fun _ _ ↦ 0
    leftFracDerivNeg ((1 / p : ℝ) : ℂ)
        (fun t : ℝ ↦
          (∫ ω, Complex.exp (I * ((t / (n : ℝ) : ℝ) : ℂ) *
            ((X ⟨0, by omega⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P) ^ n) ≠
      (-I : ℂ) ^ ((1 / p : ℝ) : ℂ) *
        ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P := by
  intro P p n α X
  have hp : p = -1 := rfl
  have hn : n = 2 := rfl
  have h_char :
      (fun t : ℝ ↦
        (∫ ω, Complex.exp (I * ((t / (n : ℝ) : ℝ) : ℂ) *
          ((X ⟨0, by omega⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P) ^ n) =
      fun t : ℝ ↦ Complex.exp (t : ℂ) := by
    ext t
    simp only [P, X, α, hp, hn, integral_dirac, Complex.ofReal_zero, zero_add]
    have hpow : (I : ℂ) ^ ((-1 : ℝ) : ℂ) = -I := by simp [Complex.cpow_neg_one]
    rw [hpow, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    calc
      (2 : ℂ) * (I * ((t : ℂ) / 2) * -I) = -(I * I) * (t : ℂ) := by ring
      _ = (t : ℂ) := by rw [I_mul_I]; ring
  have hlhs :
      leftFracDerivNeg ((1 / p : ℝ) : ℂ)
        (fun t : ℝ ↦
          (∫ ω, Complex.exp (I * ((t / (n : ℝ) : ℝ) : ℂ) *
            ((X ⟨0, by omega⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P) ^ n) = 1 := by
    rw [h_char, leftFracDerivNeg_def]
    have harg : -((1 / p : ℝ) : ℂ) = 1 := by simp [hp]
    rw [harg, Complex.Gamma_one, inv_one, one_mul]
    have hint_eq :
        (∫ u : ℝ in Ioi (0 : ℝ), (u : ℂ) ^ ((1 : ℂ) - 1) * Complex.exp ((-u : ℝ) : ℂ)) =
        ∫ u : ℝ in Ioi (0 : ℝ), (u : ℂ) ^ (-(-1 : ℂ) - 1) * Complex.exp (I * (u : ℂ) * I) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      congr 1
      · congr 1; norm_num
      · congr 1; push_cast; rw [show I * (u : ℂ) * I = (I * I) * (u : ℂ) by ring, I_mul_I]; ring
    rw [hint_eq, integral_cpow_mul_exp_I_mul_upperHalfPlane (lam := -1) (z := I)
      (by simp [mem_leftHalfPlane_iff]) (by simp [mem_upperHalfPlane_iff])]
    simp [Complex.cpow_neg_one]
  have hrhs :
      (-I : ℂ) ^ ((1 / p : ℝ) : ℂ) *
        ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P = -1 := by
    have hmean :
        (∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P) = I := by
      simp only [P, X, α, hp, hn, integral_dirac,
        complexPowerMean_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0),
        Complex.ofReal_zero, zero_add]
      rw [Fin.sum_univ_two]
      have hpow : (I : ℂ) ^ ((-1 : ℝ) : ℂ) = -I := by simp [Complex.cpow_neg_one]
      rw [hpow, show ((1 / ((2 : ℕ) : ℝ) : ℝ) : ℂ) * (-I + -I) = -I by push_cast; ring,
        show ((1 / (-1 : ℝ) : ℝ) : ℂ) = (-1 : ℂ) by norm_num]
      simp [Complex.cpow_neg_one]
    rw [hmean]
    have hpre : (-I : ℂ) ^ ((1 / p : ℝ) : ℂ) = I := by
      have hinv : ((1 / p : ℝ) : ℂ) = -1 := by simp [hp]
      rw [hinv, Complex.cpow_neg_one]
      have hprod : (-I : ℂ) * I = 1 := by
        calc
          (-I : ℂ) * I = -(I * I) := by ring
          _ = 1 := by rw [I_mul_I]; ring
      exact inv_eq_of_mul_eq_one_right hprod
    rw [hpre, I_mul_I]
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample for Erratum 2 (`lem:positive-basic-1` (ii), `main.tex:407-410`): for
`\lambda = 1/2 + i \in V` (`\mathrm{Re}(\lambda) = 1/2 \notin \mathbb{N}`) and the constant
`-\overline{\mathbb{H}}`-valued random variable `Z \equiv -1` on the negative real branch cut
`(-\infty, 0)`, `\left|\left.\frac{\partial^\lambda}{\partial t^\lambda} E[\exp(i t Z)]
\right|_{t=0}\right| = |(-i)^\lambda| = e^{\pi/2} \ne e^{-3\pi/2} = |i^\lambda E[Z^\lambda]|`. -/
theorem erratum_lem3_2_ii_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let lam : ℂ := ((1 / 2 : ℝ) : ℂ) + I
    let Z : Unit → ℂ := fun _ ↦ -1
    marchaudDerivPos lam (fun t : ℝ ↦ ∫ ω, Complex.exp (I * (t : ℂ) * Z ω) ∂P) ≠
      (I : ℂ) ^ lam * ∫ ω, Z ω ^ lam ∂P := by
  intro P lam Z
  have hlam_mem : lam ∈ rightHalfPlane := by
    simp [lam, mem_rightHalfPlane_iff]
  have hlam_re : lam.re = 1 / 2 := by simp [lam]
  have h_char :
      (fun t : ℝ ↦ ∫ ω, Complex.exp (I * (t : ℂ) * Z ω) ∂P) =
      fun t : ℝ ↦ Complex.exp (-I * (t : ℂ) * (1 : ℂ)) := by
    ext t
    simp only [P, Z, integral_dirac]
    congr 1; ring
  have h1_mem : (1 : ℂ) ∈ closedUpperHalfPlane := by simp [mem_closedUpperHalfPlane_iff]
  have hlhs :
      marchaudDerivPos lam (fun t : ℝ ↦ ∫ ω, Complex.exp (I * (t : ℂ) * Z ω) ∂P) =
        (-I : ℂ) ^ lam := by
    rw [h_char]
    have h := marchaudDerivPos_charFun_closedUpperHalfPlane (P := Measure.dirac ()) hlam_mem
      (fun m hm ↦ by
        rw [hlam_re] at hm
        rcases m with _ | m
        · norm_num at hm
        · push_cast at hm
          linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
      (Z := fun _ : Unit ↦ (1 : ℂ)) measurable_const (fun _ ↦ h1_mem) (integrable_const _)
    simpa [P] using h
  have hrhs :
      (I : ℂ) ^ lam * ∫ ω, Z ω ^ lam ∂P = (I : ℂ) ^ lam * (-1 : ℂ) ^ lam := by
    simp [P, Z]
  have hnorm_neg_I : ‖(-I : ℂ) ^ lam‖ = Real.exp (Real.pi / 2) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), Complex.norm_exp,
      Complex.log_neg_I]
    congr 1
    simp [lam, Complex.mul_re]
  have hnorm_I : ‖(I : ℂ) ^ lam‖ = Real.exp (-Real.pi / 2) := by
    rw [Complex.cpow_def_of_ne_zero I_ne_zero, Complex.norm_exp, Complex.log_I]
    congr 1
    simp [lam, Complex.mul_re]
    ring
  have hnorm_neg_one : ‖(-1 : ℂ) ^ lam‖ = Real.exp (-Real.pi) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.norm_exp, Complex.log_neg_one]
    congr 1
    simp [lam, Complex.mul_re]
  intro heq
  have hnorm_eq := congrArg norm heq
  rw [hlhs, hrhs, norm_mul, hnorm_neg_I, hnorm_I, hnorm_neg_one, ← Real.exp_add] at hnorm_eq
  have harg_eq := Real.exp_injective hnorm_eq
  linarith [Real.pi_pos]

/-- Counterexample for Erratum 3 (`eq:t3`, `main.tex:888` and `893`): for `\mu = 0`, `\sigma = 2`,
`\alpha = i \in \mathbb{H}`, `p = -1`, and `n = 2` on the canonical product space of two i.i.d.
Student-`t_3(0, 2)` random variables, the true expectation of the power mean equals
`\frac{5}{3} i`, whereas the printed formula `(5.7)` omitting the scale factor `\sigma^k`
evaluates to `\frac{13}{6} i`. -/
theorem erratum_eq5_13_studentT3_counterexample :
    let hσ : (0 : ℝ) < 2 := by norm_num
    let μ₀ : Measure ℝ := (studentT3Measure 0 2 hσ : Measure ℝ)
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μ₀)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω ↦ ω j
    let γ : ℂ := (0 : ℂ) + (2 : ℂ) * I
    let α : ℂ := I
    let p : ℝ := -1
    let n : ℕ := 2
    (∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P) ≠
      ((γ + α) / Complex.Gamma (-1 / (p : ℂ))) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) *
            ((I * (p : ℂ)) / ((n : ℂ) * (γ + α))) ^ k *
              Complex.Gamma ((k : ℂ) - 1 / (p : ℂ)) := by
  intro hσ μ₀ P X γ α p n
  have hX_indep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hX_law : ∀ j : Fin 2, Measure.map (X j) P = μ₀ := fun j ↦
    MeasurePreserving.map_eq (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) j)
  have htrue := expect_powerMean_studentT3 (μ := 0) (σ := 2) hσ
    (α := I) (by simp [mem_upperHalfPlane_iff]) (p := -1) (by norm_num) (by norm_num)
    (n := 2) le_rfl hX_indep hX_law
  have hγ : γ + α = (3 : ℂ) * I := by
    dsimp [γ, α]; ring
  have hG2 : Complex.Gamma ((1 : ℂ) + 1) = 1 := by
    rw [Complex.Gamma_add_one _ one_ne_zero, Complex.Gamma_one, mul_one]
  have hG3 : Complex.Gamma ((2 : ℂ) + 1) = 2 := by
    rw [Complex.Gamma_add_one _ (by norm_num),
      show (2 : ℂ) = (1 : ℂ) + 1 by norm_num, hG2, mul_one]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have h_true_val :
      (∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P) = (5 / 3 : ℂ) * I := by
    dsimp [p, n]
    rw [htrue, show ((0 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * I + I = (3 : ℂ) * I by push_cast; ring]
    have h_neg_one : (-1 / ((-1 : ℝ) : ℂ)) = (1 : ℂ) := by norm_num
    rw [h_neg_one, Complex.Gamma_one, div_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_zero, zero_sub, mul_one, one_mul]
    rw [show -(1 / ((-1 : ℝ) : ℂ)) = (1 : ℂ) by norm_num,
      show (1 : ℂ) - 1 / ((-1 : ℝ) : ℂ) = (1 : ℂ) + 1 by norm_num,
      show (2 : ℂ) - 1 / ((-1 : ℝ) : ℂ) = (2 : ℂ) + 1 by norm_num,
      Complex.Gamma_one, hG2, hG3]
    have hratio : I * ((-1 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) / (2 * (3 * I)) =
        -(1 / 3 : ℂ) := by
      push_cast; field_simp [hI]
    rw [hratio]
    ring
  have h_printed_val :
      ((γ + α) / Complex.Gamma (-1 / (p : ℂ))) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) *
            ((I * (p : ℂ)) / ((n : ℂ) * (γ + α))) ^ k *
              Complex.Gamma ((k : ℂ) - 1 / (p : ℂ)) = (13 / 6 : ℂ) * I := by
    dsimp [p, n]
    rw [hγ]
    have h_neg_one : (-1 / ((-1 : ℝ) : ℂ)) = (1 : ℂ) := by norm_num
    rw [h_neg_one, Complex.Gamma_one, div_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, Nat.cast_zero, zero_sub, mul_one, one_mul]
    rw [show -(1 / ((-1 : ℝ) : ℂ)) = (1 : ℂ) by norm_num,
      show (1 : ℂ) - 1 / ((-1 : ℝ) : ℂ) = (1 : ℂ) + 1 by norm_num,
      show (2 : ℂ) - 1 / ((-1 : ℝ) : ℂ) = (2 : ℂ) + 1 by norm_num,
      Complex.Gamma_one, hG2, hG3]
    have hratio : I * ((-1 : ℝ) : ℂ) / (2 * (3 * I)) = -(1 / 6 : ℂ) := by
      push_cast; field_simp [hI]; norm_num
    rw [hratio]
    ring
  rw [h_true_val, h_printed_val]
  intro heq
  have him := congrArg Complex.im heq
  simp at him
  norm_num at him

end Papers.arxiv_2312_02698
