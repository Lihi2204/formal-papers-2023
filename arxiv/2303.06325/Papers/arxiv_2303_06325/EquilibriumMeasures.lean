module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2303_06325.Defs
public import Papers.arxiv_2303_06325.GaussianInitialData
public import Papers.arxiv_2303_06325.MicrocanonicalMeasures
public import Papers.arxiv_2303_06325.GibbsMeasures
public import Papers.arxiv_2303_06325.GibbsIntegrationByParts

import Mathlib.Basic.Countable.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.Compactness.Compact

/-!
# Grand Canonical Gibbs Limits and Full Almost-Sure Initial Data Theorem

Uniform-in-`L` fourth-moment and arbitrary even-moment bounds for finite-box grand canonical Gibbs
measures, definition and Prokhorov compactness existence of infinite-lattice grand canonical Gibbs
measures (`Definition 7.5`), almost-sure `X_{1/2 - c}` initial data for grand canonical Gibbs
measures (`Theorem 7.3(3)`), and the unified `Theorem 7.3` (`almost_sure_initial_data`) covering
Gaussian, microcanonical, and grand canonical Gibbs initial distributions under standard Lean
axioms.

## Source correspondence

* `arXiv:2303.06325v1`, Section 7 (`sec:random-initial-data`), lines 925–999:
  Definition 7.5 (`eq:def-gibbs-measure`) and `Theorem 7.3` (`thm:almost-sure-initial-data`)
  parts (1), (2), and (3).

## Formalization Notes

* `L925–933, L996`: in `Theorem 7.3(2)` (`d = 1`), the uniform fourth-moment bound (`ξ < 4`)
  yields `X_{1/2 - c}` almost surely for `c ∈ (0, 1/4)`, whereas parts (1) and (3) hold for all
  `c ∈ (0, 1/2)`.
-/

public section

open scoped BigOperators ComplexConjugate ENNReal NNReal
open Complex Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2303_06325

private lemma quartic_moment_quad_ineq {a b m2 m4 : ℝ} (ha : 0 < a) (hm2_sq : m2 ^ 2 ≤ m4)
    (hbound : a * m4 ≤ 1 + b * m2) : m4 ≤ 2 / a + (b / a) ^ 2 := by
  have hdiv : m4 ≤ 1 / a + (b / a) * m2 := by
    rw [← div_le_div_iff_of_pos_right ha] at hbound
    have hl : (a * m4) / a = m4 := by field_simp [ha.ne']
    have hr : (1 + b * m2) / a = 1 / a + (b / a) * m2 := by field_simp [ha.ne']
    linarith
  have hquad : 2 * ((b / a) * m2) ≤ m4 + (b / a) ^ 2 := by
    have hsq : 0 ≤ (m2 - b / a) ^ 2 := sq_nonneg _
    nlinarith
  have hle : m4 ≤ 2 * (1 / a) + (b / a) ^ 2 := by linarith
  exact hle.trans_eq (by ring)

/-- Uniform-in-`L` fourth-moment estimate for finite-box grand canonical Gibbs measures
(`Definition 7.5`): for all `L : ℕ` and `x : Λ_L`,
`∫ ‖ψ x‖^4 dν_{L,β,ν} ≤ 2/(βλ) + ((|ν| + ∑_{|z|_∞ ≤ ℓ} |α(z)|)/λ)^2`. -/
theorem finiteGibbsMeasure_fourth_moment_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L : ℕ) (x : PeriodicBox d L) :
    Integrable (fun ψ ↦ ‖ψ x‖ ^ 4) (finiteGibbsMeasure α lam beta nu L) ∧
      (∫ ψ, ‖ψ x‖ ^ 4 ∂finiteGibbsMeasure α lam beta nu L) ≤
        2 / (beta * lam) + ((|nu| + ∑ w ∈ latticeBall d 0 ℓ, |α w|) / lam) ^ 2 := by
  let μL := finiteGibbsMeasure α lam beta nu L
  have : IsProbabilityMeasure μL := isProbabilityMeasure_finiteGibbsMeasure hα_range hlam hbeta nu L
  have hint_m : ∀ (y : PeriodicBox d L) (m : ℕ), Integrable (fun ψ ↦ ‖ψ y‖ ^ m) μL := fun y m ↦
    integrable_finiteGibbsMeasure α lam beta nu L
      (by simpa only [mul_comm] using
        integrable_norm_pow_mul_finiteGibbsWeight hα_range hlam hbeta nu L m y)
  have htrans := isTorusTranslationInvariant_finiteGibbsMeasure α lam beta nu L
  have heq_m : ∀ (m : ℕ) (y : PeriodicBox d L), (∫ ψ, ‖ψ y‖ ^ m ∂μL) = ∫ ψ, ‖ψ 0‖ ^ m ∂μL :=
    fun m y ↦ htrans.integral_eval_eq (continuous_norm.pow m).stronglyMeasurable y
  rw [heq_m 4 x]
  refine ⟨hint_m x 4, ?_⟩
  let m2 : ℝ := ∫ ψ, ‖ψ 0‖ ^ 2 ∂μL
  let m4 : ℝ := ∫ ψ, ‖ψ 0‖ ^ 4 ∂μL
  have hm2_sq : m2 ^ 2 ≤ m4 := by
    have hnn : 0 ≤ ∫ ψ, (‖ψ 0‖ ^ 2 - m2) ^ 2 ∂μL := integral_nonneg fun _ ↦ sq_nonneg _
    have heq : (fun ψ : PeriodicBox d L → ℂ ↦ (‖ψ 0‖ ^ 2 - m2) ^ 2) =
        fun ψ ↦ (‖ψ 0‖ ^ 4 - (2 * m2) * ‖ψ 0‖ ^ 2) + m2 ^ 2 := by ext ψ; ring
    have h12 : Integrable (fun ψ : PeriodicBox d L → ℂ ↦ ‖ψ 0‖ ^ 4 - (2 * m2) * ‖ψ 0‖ ^ 2) μL :=
      (hint_m 0 4).sub ((hint_m 0 2).const_mul (2 * m2))
    rw [heq, integral_add h12 (integrable_const (m2 ^ 2)),
      integral_sub (hint_m 0 4) ((hint_m 0 2).const_mul (2 * m2)), integral_const_mul] at hnn
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at hnn
    dsimp [m2, m4] at hnn ⊢; linarith
  have hid := finiteGibbs_even_moment_identity hα_range hlam hbeta nu L 0
  simp only [Nat.mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at hid
  let S' := Finset.univ.erase (0 : PeriodicBox d L)
  have hcross_le : ∀ y : PeriodicBox d L, |∫ ψ, (ψ 0 * conj (ψ y)).re ∂μL| ≤ m2 := fun y ↦ by
    have hpt : ∀ ψ : PeriodicBox d L → ℂ, |(ψ 0 * conj (ψ y)).re| ≤
        (‖ψ 0‖ ^ 2 + ‖ψ y‖ ^ 2) / 2 := fun ψ ↦ by
      have hre : |(ψ 0 * conj (ψ y)).re| ≤ ‖ψ 0‖ * ‖ψ y‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_conj])
      exact hre.trans (by nlinarith [sq_nonneg (‖ψ 0‖ - ‖ψ y‖)])
    have hcont : Continuous fun ψ : PeriodicBox d L → ℂ ↦ (ψ 0 * conj (ψ y)).re :=
      Complex.continuous_re.comp ((continuous_apply 0).mul
        (Complex.continuous_conj.comp (continuous_apply y)))
    have hdom : Integrable (fun ψ : PeriodicBox d L → ℂ ↦ (‖ψ 0‖ ^ 2 + ‖ψ y‖ ^ 2) / 2) μL :=
      ((hint_m 0 2).add (hint_m y 2)).div_const 2
    have hint_c : Integrable (fun ψ : PeriodicBox d L → ℂ ↦ (ψ 0 * conj (ψ y)).re) μL :=
      hdom.mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ψ ↦ by simpa [Real.norm_eq_abs] using hpt ψ)
    calc |∫ ψ, (ψ 0 * conj (ψ y)).re ∂μL|
        ≤ ∫ ψ, |(ψ 0 * conj (ψ y)).re| ∂μL := abs_integral_le_integral_abs
      _ ≤ ∫ ψ, (‖ψ 0‖ ^ 2 + ‖ψ y‖ ^ 2) / 2 ∂μL := integral_mono hint_c.abs hdom hpt
      _ = ((∫ ψ, ‖ψ 0‖ ^ 2 ∂μL) + ∫ ψ, ‖ψ y‖ ^ 2 ∂μL) / 2 := by
          rw [integral_div, integral_add (hint_m 0 2) (hint_m y 2)]
      _ = m2 := by rw [heq_m 2 y]; dsimp [m2]; ring
  let L1 : ℝ := ∑ w ∈ latticeBall d 0 ℓ, |α w|
  have hhop_sum : 2 * |periodicHopping α L 0 - nu| +
      ∑ y ∈ S', |periodicHopping α L (-y) + periodicHopping α L y| ≤ 2 * (|nu| + L1) := by
    have h0_tri : 2 * |periodicHopping α L 0 - nu| ≤
        2 * |nu| + |periodicHopping α L (-0) + periodicHopping α L 0| := by
      have hsub : |periodicHopping α L 0 - nu| ≤ |periodicHopping α L 0| + |nu| := by
        simpa [sub_eq_add_neg] using abs_add_le (periodicHopping α L 0) (-nu)
      rw [neg_zero, ← two_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
    have hfull := Finset.add_sum_erase Finset.univ
      (fun y ↦ |periodicHopping α L (-y) + periodicHopping α L y|)
      (Finset.mem_univ (0 : PeriodicBox d L))
    have h2L1 : ∑ y : PeriodicBox d L, |periodicHopping α L (-y) + periodicHopping α L y| ≤
        2 * L1 := sum_abs_periodicHopping_symm_le hα_range L
    dsimp [S']; linarith
  have hm2_nn : 0 ≤ m2 := integral_nonneg fun _ ↦ sq_nonneg _
  have ha0 : -(2 * beta * (periodicHopping α L 0 - nu) * m2) ≤
      2 * beta * |periodicHopping α L 0 - nu| * m2 := by
    nlinarith [neg_le_abs (periodicHopping α L 0 - nu), mul_nonneg hbeta.le hm2_nn]
  have hsum_y : -(beta * ∑ y ∈ S', (periodicHopping α L (-y) + periodicHopping α L y) *
      ∫ ψ, (ψ 0 * conj (ψ y)).re ∂μL) ≤
      beta * (∑ y ∈ S', |periodicHopping α L (-y) + periodicHopping α L y|) * m2 := by
    calc _ = beta * ∑ y ∈ S', -((periodicHopping α L (-y) + periodicHopping α L y) *
            ∫ ψ, (ψ 0 * conj (ψ y)).re ∂μL) := by rw [← mul_neg, ← Finset.sum_neg_distrib]
      _ ≤ beta * ∑ y ∈ S', |periodicHopping α L (-y) + periodicHopping α L y| * m2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
            (neg_le_abs _).trans ((abs_mul _ _).trans_le
              (mul_le_mul_of_nonneg_left (hcross_le y) (abs_nonneg _)))) hbeta.le
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hid_eq : 2 * beta * lam * m4 = 2 - 2 * beta * (periodicHopping α L 0 - nu) * m2 -
      beta * ∑ y ∈ S', (periodicHopping α L (-y) + periodicHopping α L y) *
        ∫ ψ, (ψ 0 * conj (ψ y)).re ∂μL := hid
  have hbound : (beta * lam) * m4 ≤ 1 + (beta * (|nu| + L1)) * m2 := by
    have hcomb : 2 * beta * |periodicHopping α L 0 - nu| +
        beta * ∑ y ∈ S', |periodicHopping α L (-y) + periodicHopping α L y| ≤
        2 * beta * (|nu| + L1) := by
      have hmul := mul_le_mul_of_nonneg_left hhop_sum hbeta.le
      linarith
    have hm := mul_le_mul_of_nonneg_right hcomb hm2_nn
    linarith [hid_eq, ha0, hsum_y]
  refine (quartic_moment_quad_ineq (mul_pos hbeta hlam) hm2_sq hbound).trans_eq ?_
  dsimp [L1]; field_simp [hbeta.ne']

/-- Uniform-in-`L` moment estimates of every even order `2n` (`n : ℕ`) for finite-box grand
canonical Gibbs measures (`Definition 7.5`). -/
theorem finiteGibbsMeasure_even_moment_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ (L : ℕ) (x : PeriodicBox d L),
      Integrable (fun ψ ↦ ‖ψ x‖ ^ (2 * n)) (finiteGibbsMeasure α lam beta nu L) ∧
        (∫ ψ, ‖ψ x‖ ^ (2 * n) ∂finiteGibbsMeasure α lam beta nu L) ≤ C := by
  have hint : ∀ (L m : ℕ) (x : PeriodicBox d L),
      Integrable (fun ψ ↦ ‖ψ x‖ ^ m) (finiteGibbsMeasure α lam beta nu L) := fun L m x ↦
    integrable_finiteGibbsMeasure α lam beta nu L
      (by simpa only [mul_comm] using
        integrable_norm_pow_mul_finiteGibbsWeight hα_range hlam hbeta nu L m x)
  suffices hstrong : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (x : PeriodicBox d L),
      (∫ ψ, ‖ψ x‖ ^ (2 * m) ∂finiteGibbsMeasure α lam beta nu L) ≤ C by
    obtain ⟨C, _, hC⟩ := hstrong n; exact ⟨C, fun L x ↦ ⟨hint L (2 * n) x, hC L x⟩⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · refine ⟨1, zero_le_one, fun L _ ↦ ?_⟩
      have := isProbabilityMeasure_finiteGibbsMeasure hα_range hlam hbeta nu L; simp
    · let C4 : ℝ := 2 / (beta * lam) + ((|nu| + ∑ w ∈ latticeBall d 0 ℓ, |α w|) / lam) ^ 2
      refine ⟨1 + C4, by positivity, fun L x ↦ ?_⟩
      let μL := finiteGibbsMeasure α lam beta nu L
      have hprobL : IsProbabilityMeasure μL :=
        isProbabilityMeasure_finiteGibbsMeasure hα_range hlam hbeta nu L
      have hle4 : (∫ ψ, ‖ψ x‖ ^ 4 ∂μL) ≤ C4 :=
        (finiteGibbsMeasure_fourth_moment_le hα_range hlam hbeta nu L x).2
      have hpt : ∀ ψ : PeriodicBox d L → ℂ, ‖ψ x‖ ^ 2 ≤ (1 : ℝ) + ‖ψ x‖ ^ 4 := fun ψ ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (ψ x))] using
          abs_pow_le_one_add (by omega : 2 ≤ 4) ‖ψ x‖
      have h14 : Integrable (fun ψ : PeriodicBox d L → ℂ ↦ (1 : ℝ) + ‖ψ x‖ ^ 4) μL :=
        (integrable_const (1 : ℝ)).add (hint L 4 x)
      rw [show 2 * (0 + 1) = 2 by rfl]
      calc (∫ ψ, ‖ψ x‖ ^ 2 ∂μL)
          ≤ ∫ ψ, ((1 : ℝ) + ‖ψ x‖ ^ 4) ∂μL := integral_mono (hint L 2 x) h14 hpt
        _ = 1 + ∫ ψ, ‖ψ x‖ ^ 4 ∂μL := by
            have := hprobL
            rw [integral_add (integrable_const (1 : ℝ)) (hint L 4 x), integral_const,
              measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
        _ ≤ 1 + C4 := add_le_add_right hle4 1
    · obtain ⟨C0, hC0_nn, hC0⟩ := ih k (by omega)
      obtain ⟨C2, hC2_nn, hC2⟩ := ih (k + 1) (by omega)
      let L1 : ℝ := ∑ w ∈ latticeBall d 0 ℓ, |α w|
      let Cnext : ℝ := (((k : ℝ) + 1) / (beta * lam)) * C0 + ((|nu| + 2 * L1) / lam) * C2
      refine ⟨Cnext, by positivity, fun L x ↦ ?_⟩
      let μL := finiteGibbsMeasure α lam beta nu L
      have : IsProbabilityMeasure μL :=
        isProbabilityMeasure_finiteGibbsMeasure hα_range hlam hbeta nu L
      have htrans := isTorusTranslationInvariant_finiteGibbsMeasure α lam beta nu L
      have heq_m : ∀ (j : ℕ) (y : PeriodicBox d L), (∫ ψ, ‖ψ y‖ ^ j ∂μL) = ∫ ψ, ‖ψ 0‖ ^ j ∂μL :=
        fun j y ↦ htrans.integral_eval_eq (continuous_norm.pow j).stronglyMeasurable y
      rw [heq_m (2 * (k + 2)) x, show 2 * (k + 2) = 2 * k + 4 by omega]
      let m0 : ℝ := ∫ ψ, ‖ψ 0‖ ^ (2 * k) ∂μL
      let m2 : ℝ := ∫ ψ, ‖ψ 0‖ ^ (2 * k + 2) ∂μL
      let m4 : ℝ := ∫ ψ, ‖ψ 0‖ ^ (2 * k + 4) ∂μL
      have hm0_le : m0 ≤ C0 := hC0 L 0
      have hm2_le : m2 ≤ C2 := by
        simpa [m2, show 2 * (k + 1) = 2 * k + 2 by omega] using hC2 L 0
      have hid_eq : 2 * beta * lam * m4 = 2 * ((k : ℝ) + 1) * m0 -
          2 * beta * (periodicHopping α L 0 - nu) * m2 -
          beta * ∑ y ∈ Finset.univ.erase (0 : PeriodicBox d L),
            (periodicHopping α L (-y) + periodicHopping α L y) *
              ∫ ψ, ‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re ∂μL :=
        finiteGibbs_even_moment_identity hα_range hlam hbeta nu L k
      let S' := Finset.univ.erase (0 : PeriodicBox d L)
      have hcross := gibbs_cross_moment_le hα_range hlam hbeta nu L k (fun y ↦ hC2 L y)
      have hhop_sum : 2 * |periodicHopping α L 0 - nu| +
          2 * ∑ y ∈ S', |periodicHopping α L (-y) + periodicHopping α L y| ≤
            2 * (|nu| + 2 * L1) := by
        have h0_le : |periodicHopping α L 0 - nu| ≤ |nu| + |periodicHopping α L 0| := by
          simpa [sub_eq_add_neg, add_comm] using abs_add_le (periodicHopping α L 0) (-nu)
        have hfull := Finset.add_sum_erase Finset.univ
          (fun y ↦ |periodicHopping α L (-y) + periodicHopping α L y|)
          (Finset.mem_univ (0 : PeriodicBox d L))
        have h0_eq : |periodicHopping α L (-0) + periodicHopping α L 0| =
            2 * |periodicHopping α L 0| := by
          rw [neg_zero, ← two_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have h2L1 : ∑ y : PeriodicBox d L, |periodicHopping α L (-y) + periodicHopping α L y| ≤
            2 * L1 := sum_abs_periodicHopping_symm_le hα_range L
        have h0_nn : 0 ≤ |periodicHopping α L 0| := abs_nonneg _
        dsimp [S']; linarith [hfull, h0_eq]
      have ha0 : -(2 * beta * (periodicHopping α L 0 - nu) * m2) ≤
          2 * beta * |periodicHopping α L 0 - nu| * C2 := by
        have hm2_nn : 0 ≤ m2 := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
        have h1 : |2 * beta * (periodicHopping α L 0 - nu) * m2| =
            2 * beta * |periodicHopping α L 0 - nu| * m2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hbeta,
            abs_of_nonneg hm2_nn]
        exact (neg_le_abs _).trans_eq h1 |>.trans (mul_le_mul_of_nonneg_left hm2_le (by positivity))
      have hsy : -(beta * ∑ y ∈ S', (periodicHopping α L (-y) + periodicHopping α L y) *
          ∫ ψ, ‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re ∂μL) ≤
          2 * beta * (∑ y ∈ S', |periodicHopping α L (-y) + periodicHopping α L y|) * C2 := by
        calc _ = beta * ∑ y ∈ S', -((periodicHopping α L (-y) + periodicHopping α L y) *
                ∫ ψ, ‖ψ 0‖ ^ (2 * k) * (ψ 0 * conj (ψ y)).re ∂μL) := by
              rw [← mul_neg, ← Finset.sum_neg_distrib]
          _ ≤ beta * ∑ y ∈ S', |periodicHopping α L (-y) + periodicHopping α L y| * (2 * C2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
                (neg_le_abs _).trans ((abs_mul _ _).trans_le
                  (mul_le_mul_of_nonneg_left (hcross y) (abs_nonneg _)))) hbeta.le
          _ = _ := by rw [← Finset.sum_mul]; ring
      have hk0 : 2 * ((k : ℝ) + 1) * m0 ≤ 2 * ((k : ℝ) + 1) * C0 :=
        mul_le_mul_of_nonneg_left hm0_le (by positivity)
      have h4_bound : 2 * beta * lam * m4 ≤
          2 * ((k : ℝ) + 1) * C0 + 2 * beta * (|nu| + 2 * L1) * C2 := by
        have hcomb : (2 * beta * |periodicHopping α L 0 - nu| +
            2 * beta * ∑ y ∈ S', |periodicHopping α L (-y) + periodicHopping α L y|) * C2 ≤
            2 * beta * (|nu| + 2 * L1) * C2 := by
          have hbeta_mul : 2 * beta * |periodicHopping α L 0 - nu| +
              2 * beta * ∑ y ∈ S', |periodicHopping α L (-y) + periodicHopping α L y| ≤
              2 * beta * (|nu| + 2 * L1) := by
            have h1 := mul_le_mul_of_nonneg_left hhop_sum hbeta.le
            linarith
          exact mul_le_mul_of_nonneg_right hbeta_mul hC2_nn
        linarith [hid_eq, ha0, hsy, hk0]
      rw [← div_le_div_iff_of_pos_right (by positivity : 0 < 2 * beta * lam)] at h4_bound
      have hl : (2 * beta * lam * m4) / (2 * beta * lam) = m4 := by field_simp [hbeta.ne', hlam.ne']
      have hr : (2 * ((k : ℝ) + 1) * C0 + 2 * beta * (|nu| + 2 * L1) * C2) / (2 * beta * lam) =
          Cnext := by dsimp [Cnext, L1]; field_simp [hbeta.ne', hlam.ne']
      change m4 ≤ Cnext; linarith

/-- Infinite-lattice grand canonical Gibbs measure (`Definition 7.5`) on `ℂ^{ℤ^d}`: a weak
cluster point of periodic extensions of the finite-box grand canonical Gibbs measures
`ν_{L, β, ν}` as `L → ∞` in the defocusing positive-temperature regime `λ > 0`, `β > 0`. -/
def IsGrandCanonicalGibbsMeasure {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ)) : Prop :=
  0 < lam ∧ 0 < beta ∧
    ∃ hprob : ∀ L : ℕ, IsProbabilityMeasure (finiteGibbsMeasure α lam beta nu L),
      MapClusterPt μ atTop
        (fun L ↦ embedMeasure d L ⟨finiteGibbsMeasure α lam beta nu L, hprob L⟩)

@[simp]
theorem isGrandCanonicalGibbsMeasure_iff {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ)) :
    IsGrandCanonicalGibbsMeasure α lam beta nu μ ↔
      0 < lam ∧ 0 < beta ∧
        ∃ hprob : ∀ L : ℕ, IsProbabilityMeasure (finiteGibbsMeasure α lam beta nu L),
          MapClusterPt μ atTop
            (fun L ↦ embedMeasure d L ⟨finiteGibbsMeasure α lam beta nu L, hprob L⟩) := by rfl

/-- Prokhorov compactness existence of grand canonical Gibbs measures on `ℂ^{ℤ^d}`: for any
finite-range `α`, `λ > 0`, `β > 0`, and `ν : ℝ`, there exists at least one grand canonical Gibbs
measure `μ` satisfying `IsGrandCanonicalGibbsMeasure α lam beta nu μ`. -/
theorem exists_isGrandCanonicalGibbsMeasure {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) :
    ∃ μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ), IsGrandCanonicalGibbsMeasure α lam beta nu μ := by
  let hprob := isProbabilityMeasure_finiteGibbsMeasure hα_range hlam hbeta nu
  let seq : ℕ → ProbabilityMeasure ((Fin d → ℤ) → ℂ) :=
    fun L ↦ embedMeasure d L ⟨finiteGibbsMeasure α lam beta nu L, hprob L⟩
  let S : Set (ProbabilityMeasure ((Fin d → ℤ) → ℂ)) := Set.range seq
  let C4 : ℝ := 2 / (beta * lam) + ((|nu| + ∑ w ∈ latticeBall d 0 ℓ, |α w|) / lam) ^ 2
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (Fin d → ℤ)
  have htight : IsTightMeasureSet {(μ : Measure ((Fin d → ℤ) → ℂ)) |
      ∃ μp ∈ S, μp.toMeasure = μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    let δ : ℝ := if ε = ⊤ then 1 else ε.toReal
    have hδ_pos : 0 < δ := by
      by_cases htop : ε = ⊤
      · simp [δ, htop]
      · simp only [δ, htop, ↓reduceIte]; exact ENNReal.toReal_pos hε.ne' htop
    have hδ_le : ENNReal.ofReal δ ≤ ε := by by_cases htop : ε = ⊤ <;> simp [δ, htop]
    let M : (Fin d → ℤ) → ℝ := fun x ↦ (C4 + 1) * (2 : ℝ) ^ (enc x + 1) / δ
    let R : (Fin d → ℤ) → ℝ := fun x ↦ Real.sqrt (Real.sqrt (M x))
    let K : Set ((Fin d → ℤ) → ℂ) := Set.pi Set.univ fun x ↦ Metric.closedBall (0 : ℂ) (R x)
    refine ⟨K, isCompact_univ_pi fun x ↦ isCompact_closedBall 0 (R x), ?_⟩
    rintro _ ⟨μp, ⟨L, rfl⟩, rfl⟩
    have hsub : Kᶜ ⊆ ⋃ x : Fin d → ℤ, {ψ : (Fin d → ℤ) → ℂ | M x ≤ ‖ψ x‖ ^ 4} := by
      intro ψ hψ
      simp only [K, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall,
        Metric.mem_closedBall, dist_zero_right, not_le] at hψ
      rcases hψ with ⟨x, hx⟩
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      have h1 : Real.sqrt (M x) < ‖ψ x‖ ^ 2 := by
        calc Real.sqrt (M x) = (R x) ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
          _ < ‖ψ x‖ ^ 2 := pow_lt_pow_left₀ hx (Real.sqrt_nonneg _) (by norm_num)
      have h2 : M x < ‖ψ x‖ ^ 4 := by
        calc M x = (Real.sqrt (M x)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ < (‖ψ x‖ ^ 2) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num)
          _ = ‖ψ x‖ ^ 4 := by ring
      exact h2.le
    have hmarkov : ∀ x : Fin d → ℤ,
        (seq L).toMeasure {ψ : (Fin d → ℤ) → ℂ | M x ≤ ‖ψ x‖ ^ 4} ≤
          ENNReal.ofReal (δ * (1 / 2 : ℝ) ^ (enc x + 1)) := fun x ↦ by
      have hmeas : StronglyMeasurable fun z : (Fin d → ℤ) → ℂ ↦ ‖z x‖ ^ 4 :=
        ((continuous_apply x).norm.pow 4).stronglyMeasurable
      have hμL : (seq L).toMeasure =
          (finiteGibbsMeasure α lam beta nu L).map (embedPeriodic d L) := coe_embedMeasure d L _
      have hintL : Integrable (fun ψ : (Fin d → ℤ) → ℂ ↦ ‖ψ x‖ ^ 4) (seq L).toMeasure := by
        rw [hμL, integrable_map_measure hmeas.aestronglyMeasurable
          (measurable_embedPeriodic d L).aemeasurable]
        simpa [Function.comp_def, embedPeriodic_apply] using
          (finiteGibbsMeasure_fourth_moment_le hα_range hlam hbeta nu L (torusProj L x)).1
      have hint_le : (∫ ψ : (Fin d → ℤ) → ℂ, ‖ψ x‖ ^ 4 ∂(seq L).toMeasure) ≤ C4 := by
        rw [hμL, integral_map_of_stronglyMeasurable (measurable_embedPeriodic d L) hmeas]
        simpa [embedPeriodic_apply] using
          (finiteGibbsMeasure_fourth_moment_le hα_range hlam hbeta nu L (torusProj L x)).2
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun ψ : (Fin d → ℤ) → ℂ ↦ pow_nonneg (norm_nonneg _) 4)
        hintL (M x)
      have hM_pos : 0 < M x := by positivity
      have hpow : (2 : ℝ) ^ (enc x + 1) * (1 / 2 : ℝ) ^ (enc x + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have hreal : (seq L).toMeasure.real {ψ : (Fin d → ℤ) → ℂ | M x ≤ ‖ψ x‖ ^ 4} ≤
          δ * (1 / 2 : ℝ) ^ (enc x + 1) := by
        have h1 : (seq L).toMeasure.real {ψ | M x ≤ ‖ψ x‖ ^ 4} ≤ C4 / M x :=
          (le_div_iff₀ hM_pos).mpr (by rw [mul_comm]; exact hmk.trans hint_le)
        have h2 : (C4 + 1) / M x = δ * (1 / 2 : ℝ) ^ (enc x + 1) := by
          dsimp [M]; rw [div_div_eq_mul_div, div_eq_iff (by positivity)]
          calc (C4 + 1) * δ = (C4 + 1) * δ * 1 := (mul_one _).symm
            _ = (C4 + 1) * δ * ((2 : ℝ) ^ (enc x + 1) * (1 / 2 : ℝ) ^ (enc x + 1)) := by
                rw [hpow]
            _ = δ * (1 / 2 : ℝ) ^ (enc x + 1) * ((C4 + 1) * (2 : ℝ) ^ (enc x + 1)) := by ring
        exact h1.trans ((div_le_div_of_nonneg_right (by linarith) hM_pos.le).trans_eq h2)
      rw [← ofReal_measureReal (measure_ne_top (seq L).toMeasure _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsum_half : Summable fun n : ℕ ↦ δ * (1 / 2 : ℝ) ^ (n + 1) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        Nat.succ_injective).mul_left δ
    have hsum_x : Summable fun x : Fin d → ℤ ↦ δ * (1 / 2 : ℝ) ^ (enc x + 1) :=
      hsum_half.comp_injective henc
    have htsum_le : (∑' x : Fin d → ℤ, δ * (1 / 2 : ℝ) ^ (enc x + 1)) ≤ δ := by
      have h1 := hsum_x.tsum_le_tsum_of_inj enc henc
        (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum_half
      have hgeom : (∑' n : ℕ, δ * (1 / 2 : ℝ) ^ (n + 1)) = δ := by
        have heq : (fun n : ℕ ↦ δ * (1 / 2 : ℝ) ^ (n + 1)) =
            fun n ↦ (δ / 2) * (1 / 2 : ℝ) ^ n := funext fun n ↦ by rw [pow_succ]; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      exact h1.trans_eq hgeom
    calc (seq L).toMeasure Kᶜ
        ≤ (seq L).toMeasure (⋃ x : Fin d → ℤ, {ψ | M x ≤ ‖ψ x‖ ^ 4}) := measure_mono hsub
      _ ≤ ∑' x : Fin d → ℤ, (seq L).toMeasure {ψ | M x ≤ ‖ψ x‖ ^ 4} := measure_iUnion_le _
      _ ≤ ∑' x : Fin d → ℤ, ENNReal.ofReal (δ * (1 / 2 : ℝ) ^ (enc x + 1)) := tsum_le_tsum hmarkov
      _ = ENNReal.ofReal (∑' x : Fin d → ℤ, δ * (1 / 2 : ℝ) ^ (enc x + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_x).symm
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal htsum_le
      _ ≤ ε := hδ_le
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
  have hmap_le : Filter.map seq atTop ≤ 𝓟 (closure S) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun L ↦ subset_closure ⟨L, rfl⟩)
  obtain ⟨μ, _, hclust⟩ := hcomp.exists_mapClusterPt hmap_le
  exact ⟨μ, hlam, hbeta, hprob, hclust⟩

/-- Almost-sure `X_{1/2 - c}` initial data for grand canonical Gibbs measures in dimension `d = 1`
(`Theorem 7.3(3)`): for finite-range `α`, any grand canonical Gibbs measure `μ` on `ℂ^ℤ`, and
every `c ∈ (0, 1/2)`, `μ`-almost every sample lies in `X_{1/2 - c}`. -/
theorem almost_sure_initial_data_gibbs {ℓ : ℕ} {α : (Fin 1 → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta nu : ℝ}
    {μ : ProbabilityMeasure ((Fin 1 → ℤ) → ℂ)}
    (hgibbs : IsGrandCanonicalGibbsMeasure α lam beta nu μ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᵐ ψ ∂μ.toMeasure, ψ ∈ powerLawSpace 1 (1 / 2 - c) := by
  rcases hgibbs with ⟨hlam, hbeta, hprob, hclust⟩
  have hsub : 0 < 1 / 2 - c := sub_pos.mpr hc.2
  let a : ℝ := (1 / 2 - c)⁻¹
  have ha : 0 < a := inv_pos.mpr hsub
  let n : ℕ := Nat.floor (a / 2) + 1
  have hn_gt : a * ((1 : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have hlt : a / 2 < (Nat.floor (a / 2) : ℝ) + 1 := Nat.lt_floor_add_one (a / 2)
    push_cast [n]; linarith
  obtain ⟨C, hC⟩ := finiteGibbsMeasure_even_moment_le hα_range hlam hbeta nu n
  let seq : ℕ → ProbabilityMeasure ((Fin 1 → ℤ) → ℂ) :=
    fun L ↦ embedMeasure 1 L ⟨finiteGibbsMeasure α lam beta nu L, hprob L⟩
  have hmeas : ∀ x : Fin 1 → ℤ,
      StronglyMeasurable fun z : (Fin 1 → ℤ) → ℂ ↦ ‖z x‖ ^ ((2 * n : ℕ) : ℝ) := fun x ↦
    ((continuous_apply (A := fun _ : Fin 1 → ℤ ↦ ℂ) x).norm.rpow_const
      fun _ ↦ Or.inr (Nat.cast_nonneg _)).stronglyMeasurable
  have hmom_seq : ∀ᶠ L in atTop,
      (∀ x : Fin 1 → ℤ, Integrable (fun ψ : (Fin 1 → ℤ) → ℂ ↦ ‖ψ x‖ ^ ((2 * n : ℕ) : ℝ))
        (seq L).toMeasure) ∧
      (∀ x : Fin 1 → ℤ,
        (∫ ψ : (Fin 1 → ℤ) → ℂ, ‖ψ x‖ ^ ((2 * n : ℕ) : ℝ) ∂(seq L).toMeasure) ≤ C) := by
    refine Filter.Eventually.of_forall fun L ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have hμL : (seq L).toMeasure =
          (finiteGibbsMeasure α lam beta nu L).map (embedPeriodic 1 L) := coe_embedMeasure 1 L _
      rw [hμL, integrable_map_measure (hmeas x).aestronglyMeasurable
        (measurable_embedPeriodic 1 L).aemeasurable]
      simpa only [Function.comp_def, embedPeriodic_apply, Real.rpow_natCast] using
        (hC L (torusProj L x)).1
    · have hμL : (seq L).toMeasure =
          (finiteGibbsMeasure α lam beta nu L).map (embedPeriodic 1 L) := coe_embedMeasure 1 L _
      rw [hμL, integral_map_of_stronglyMeasurable (measurable_embedPeriodic 1 L) (hmeas x)]
      simpa only [embedPeriodic_apply, Real.rpow_natCast] using (hC L (torusProj L x)).2
  have hmom := (uniform_moment_of_mapClusterPt hclust (Nat.cast_nonneg _) hmom_seq).1
  have hae := ae_mem_powerLawSpace_of_uniform_moment (d := 1) ha hn_gt hmom
  rwa [show 1 / a = 1 / 2 - c by dsimp [a]; rw [one_div, inv_inv]] at hae

/-! ### Unified almost-sure initial data theorem (`Theorem 7.3`) -/

/-- Almost-sure `X_{1/2 - c}` initial data (`Theorem 7.3`): if `μ` on `ℂ^{ℤ^d}` (`d ≥ 1`) is
either (1) a centered translation-invariant Gaussian process on `ℤ^d`, (2) a microcanonical measure
for the defocusing finite-range DNLS on `ℤ` (`d = 1`), or (3) a grand canonical Gibbs measure for
the defocusing finite-range DNLS on `ℤ` (`d = 1`), then `μ`-almost every configuration belongs to
`X_{1/2 - c}` (for every `c ∈ (0, 1/4)`, and for classes (1) and (3) for every `c ∈ (0, 1/2)`). -/
theorem almost_sure_initial_data {d : ℕ} [NeZero d]
    {μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ)} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 4))
    (hμ : IsCenteredTranslationInvariantGaussian μ.toMeasure ∨
      (∃ (hd : d = 1) (ℓ : ℕ) (α : (Fin 1 → ℤ) → ℝ) (lam ρE ρN : ℝ),
        0 < lam ∧ HasInteractionRange ℓ α ∧ IsMicrocanonicalMeasure α lam ρE ρN (hd ▸ μ)) ∨
      (∃ (hd : d = 1) (ℓ : ℕ) (α : (Fin 1 → ℤ) → ℝ) (lam beta nu : ℝ),
        HasInteractionRange ℓ α ∧ IsGrandCanonicalGibbsMeasure α lam beta nu (hd ▸ μ))) :
    ∀ᵐ ψ ∂μ.toMeasure, ψ ∈ powerLawSpace d (1 / 2 - c) := by
  rcases hμ with hgauss | ⟨hd, ℓ, α, lam, ρE, ρN, hlam, hα, hmicro⟩ |
      ⟨hd, ℓ, α, lam, beta, nu, hα, hgibbs⟩
  · exact almost_sure_initial_data_centered_gaussian hgauss ⟨hc.1, hc.2.trans (by norm_num)⟩
  · subst hd; exact almost_sure_initial_data_microcanonical hlam hα hmicro hc
  · subst hd; exact almost_sure_initial_data_gibbs hα hgibbs ⟨hc.1, hc.2.trans (by norm_num)⟩

end Papers.arxiv_2303_06325
