module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2302_06343.Brusselator

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Ginzburg--Landau Modulation Equations for the Dynamic Brusselator

Formalization of Section 5.2 (`(M2)` Modulation equations, Theorem 5.5, chart specializations, and
Remark 5.7) and the complex Ginzburg--Landau coefficients `\eqref{eq:nu_i}` of Samuel Jelbart and
Christian Kuehn, *A Formal Geometric Blow-up Method for Pattern Forming Systems*
(`arXiv:2302.06343v1`), in arbitrary spatial dimension `n`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_06343.brusselatorC1`, `brusselatorC2`, `brusselatorC3`: complex
  Ginzburg--Landau coefficients `\eqref{eq:nu_i}` and their real/imaginary part formulas.
- `Papers.arxiv_2302_06343.brusselatorPsi0`, `solvesMatchingEqn_brusselator_order0`,
  `brusselatorNonlin1`, `brusselatorV`, `brusselatorV0`, `brusselatorPsi1`,
  `solvesMatchingEqn_brusselator_order1`: order-`0` and order-`1` matching hierarchy and closed-form
  solutions.
- `Papers.arxiv_2302_06343.brusselator_nonlin1_printed_coeff_ne`,
  `brusselator_printed_V_fails_order1`, `brusselator_omitted_cubic_ne_c3`: formal witnesses for
  three algebraic discrepancies in Section 5.2 of `arXiv:2302.06343v1`.
- `Papers.arxiv_2302_06343.brusselatorLaplacian`, `brusselatorNonlin2`,
  `brusselatorOrder2Harmonic1`, `IsComplexGLModulation`, `isComplexGLModulation_static_iff`,
  `thm_modulation_equations_b`: Theorem 5.5 four-way equivalence between integral Fredholm
  solvability, `e^{iat}` harmonic solvability, existence of a `2π / a`-periodic `C¹` order-`2`
  solution, and the complex Ginzburg--Landau modulation equation.
- `Papers.arxiv_2302_06343.complexGL_chartK1`, `complexGL_chartK2`, `complexGL_chartK3`,
  `brusselatorChartK1Dispersion`, `brusselatorChartK1_spectralGap`,
  `exists_nonzero_brusselator_hierarchy`: chart `K₁`/`K₂`/`K₃` equations, entry-chart uniform
  spectral gap, and joint non-vacuity witness via a Stuart--Landau wave.

## Source correspondence

- `\eqref{eq:nu_i}` (`arXiv_version.tex` L600--608): `brusselatorC1`--`brusselatorC3`.
- `\label{thm:modulation_equations_b}` (Theorem 5.5), `\eqref{eq:modulation_eqn_global_iv}`--
  `\eqref{eq:solvability_b}`, `\label{rem:hyperbolicity_2}` (Remark 5.7) (L1658--1773):
  `brusselatorPsi0`, `solvesMatchingEqn_brusselator_order0`, `brusselatorPsi1`,
  `solvesMatchingEqn_brusselator_order1`, `IsComplexGLModulation`, `thm_modulation_equations_b`,
  `complexGL_chartK1`--`complexGL_chartK3`, `brusselatorChartK1_spectralGap`.

## Formalization Notes

- `arXiv_version.tex` L1696 prints `(1 + a^2) / a^2` for the `(\psi_1^{(0)})^2` coefficient in
  `\mathcal{N}^{(1)}`, whereas expanding `brusselatorReaction a (r u) (r v) (r^2 μbar)` at `O(r^2)`
  gives `(1 + a^2) / a` (`brusselator_nonlin1_printed_coeff_ne`).
- `arXiv_version.tex` L1708 prints `(1 + i a)^3 / (3 a^3)` in the second-harmonic amplitude `V`,
  whereas `(2 i a I - M) V = N^{(1,2)}` requires `(1 + i a)^2 / (3 a^3)`
  (`brusselator_printed_V_fails_order1`).
- `arXiv_version.tex` L1737 omits the cubic reaction term `(\psi_1^{(0)})^2 \psi_2^{(0)}` from
  `\mathcal{N}^{(2)}`; omitting it shifts the `e^{i a t}` cubic coefficient away from `c_3` by
  `3/2 - i / (2 a) ≠ 0` (`brusselator_omitted_cubic_ne_c3`).
-/

public section

namespace Papers.arxiv_2302_06343

open Filter Finset MeasureTheory Metric Real Set Topology
open scoped ContDiff

section GLCoefficients

/-- Complex diffusion coefficient `c₁ = ((d₁ + d₂) - i a (d₁ - d₂)) / 2`. -/
noncomputable def brusselatorC1 (d₁ d₂ a : ℝ) : ℂ :=
  (((d₁ + d₂ : ℝ) : ℂ) - Complex.I * (a : ℂ) * ((d₁ - d₂ : ℝ) : ℂ)) / 2

/-- Linear growth coefficient `c₂ = (1 + a^2) / 2`. -/
noncomputable def brusselatorC2 (a : ℝ) : ℂ := ((1 + a ^ 2 : ℝ) : ℂ) / 2

/-- Complex cubic Landau coefficient `c₃ = (1/2) ((2 + a^2)/a^2 + i (4 - 7a^2 + 4a^4)/(3a^3))`. -/
noncomputable def brusselatorC3 (a : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (((2 + a ^ 2 : ℝ) : ℂ) / ((a : ℂ) ^ 2) +
    Complex.I * ((4 - 7 * a ^ 2 + 4 * a ^ 4 : ℝ) : ℂ) / (3 * (a : ℂ) ^ 3))

theorem brusselatorC1_def (d₁ d₂ a : ℝ) : brusselatorC1 d₁ d₂ a =
    (((d₁ + d₂ : ℝ) : ℂ) - Complex.I * (a : ℂ) * ((d₁ - d₂ : ℝ) : ℂ)) / 2 := by rfl

theorem brusselatorC2_def (a : ℝ) : brusselatorC2 a = ((1 + a ^ 2 : ℝ) : ℂ) / 2 := by rfl

theorem brusselatorC3_def (a : ℝ) : brusselatorC3 a =
    (1 / 2 : ℂ) * (((2 + a ^ 2 : ℝ) : ℂ) / ((a : ℂ) ^ 2) +
      Complex.I * ((4 - 7 * a ^ 2 + 4 * a ^ 4 : ℝ) : ℂ) / (3 * (a : ℂ) ^ 3)) := by rfl

@[simp] theorem brusselatorC1_re (d₁ d₂ a : ℝ) :
    (brusselatorC1 d₁ d₂ a).re = (d₁ + d₂) / 2 := by
  rw [brusselatorC1_def, ← Complex.ofReal_ofNat, Complex.div_ofReal_re]; simp [mul_assoc]

@[simp] theorem brusselatorC1_im (d₁ d₂ a : ℝ) :
    (brusselatorC1 d₁ d₂ a).im = -(a * (d₁ - d₂)) / 2 := by
  rw [brusselatorC1_def, ← Complex.ofReal_ofNat, Complex.div_ofReal_im]; simp [mul_assoc]

@[simp] theorem brusselatorC2_re (a : ℝ) : (brusselatorC2 a).re = (1 + a ^ 2) / 2 := by
  rw [brusselatorC2_def, ← Complex.ofReal_ofNat, Complex.div_ofReal_re, Complex.ofReal_re]

@[simp] theorem brusselatorC2_im (a : ℝ) : (brusselatorC2 a).im = 0 := by
  rw [brusselatorC2_def, ← Complex.ofReal_ofNat, Complex.div_ofReal_im, Complex.ofReal_im, zero_div]

@[simp] theorem brusselatorC3_re (a : ℝ) :
    (brusselatorC3 a).re = (2 + a ^ 2) / (2 * a ^ 2) := by
  rw [brusselatorC3_def, mul_div_assoc,
    show ((2 + a ^ 2 : ℝ) : ℂ) / (a : ℂ) ^ 2 = (((2 + a ^ 2) / a ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show Complex.I * (((4 - 7 * a ^ 2 + 4 * a ^ 4 : ℝ) : ℂ) / (3 * (a : ℂ) ^ 3)) =
      Complex.I * (((4 - 7 * a ^ 2 + 4 * a ^ 4) / (3 * a ^ 3) : ℝ) : ℂ) by push_cast; rfl]
  simp only [one_div, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
    Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, zero_mul, sub_zero, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, one_mul, Complex.ofReal_im, sub_self, add_zero]
  ring

@[simp] theorem brusselatorC3_im (a : ℝ) :
    (brusselatorC3 a).im = (4 - 7 * a ^ 2 + 4 * a ^ 4) / (6 * a ^ 3) := by
  rw [brusselatorC3_def, mul_div_assoc,
    show ((2 + a ^ 2 : ℝ) : ℂ) / (a : ℂ) ^ 2 = (((2 + a ^ 2) / a ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show Complex.I * (((4 - 7 * a ^ 2 + 4 * a ^ 4 : ℝ) : ℂ) / (3 * (a : ℂ) ^ 3)) =
      Complex.I * (((4 - 7 * a ^ 2 + 4 * a ^ 4) / (3 * a ^ 3) : ℝ) : ℂ) by push_cast; rfl]
  simp only [one_div, Complex.mul_im, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
    Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, zero_mul, add_zero, Complex.add_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul, Complex.ofReal_re]
  ring

/-- Supercriticality of the Brusselator Hopf bifurcation: `Re(c₃) > 0` for every `a ≠ 0`. -/
theorem brusselatorC3_re_pos {a : ℝ} (ha : a ≠ 0) : 0 < (brusselatorC3 a).re := by
  rw [brusselatorC3_re]; exact div_pos (by positivity) (mul_pos two_pos (sq_pos_of_ne_zero ha))

end GLCoefficients

section HarmonicHelpers

private noncomputable def bMode (a : ℝ) (k : ℤ) (z : ℂ) (t : ℝ) : ℝ :=
  2 * (z * Complex.exp (Complex.I * ((k : ℂ) * (a : ℂ) * (t : ℂ)))).re

private noncomputable def bModeCLM (a : ℝ) (k : ℤ) (t : ℝ) : ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • Complex.reCLM.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight
    (Complex.exp (Complex.I * ((k : ℂ) * (a : ℂ) * (t : ℂ))))).restrictScalars ℝ)

private lemma bModeCLM_apply (a : ℝ) (k : ℤ) (t : ℝ) (z : ℂ) :
    bModeCLM a k t z = bMode a k z t := by simp [bModeCLM, bMode]

private lemma bMode_add (a : ℝ) (k : ℤ) (z₁ z₂ : ℂ) (t : ℝ) :
    bMode a k (z₁ + z₂) t = bMode a k z₁ t + bMode a k z₂ t := by simp [bMode, add_mul]; ring

private lemma bMode_sub (a : ℝ) (k : ℤ) (z₁ z₂ : ℂ) (t : ℝ) :
    bMode a k (z₁ - z₂) t = bMode a k z₁ t - bMode a k z₂ t := by simp [bMode, sub_mul]; ring

private lemma bMode_neg (a : ℝ) (k : ℤ) (z : ℂ) (t : ℝ) :
    bMode a k (-z) t = -bMode a k z t := by simp [bMode]; ring

private lemma bMode_real_mul (a : ℝ) (k : ℤ) (r : ℝ) (z : ℂ) (t : ℝ) :
    bMode a k ((r : ℂ) * z) t = r * bMode a k z t := by simp [bMode, mul_assoc]; ring

private lemma bMode_zero_coeff (a : ℝ) (k : ℤ) (t : ℝ) : bMode a k 0 t = 0 := by simp [bMode]

private lemma bMode_zero_freq (a : ℝ) (z : ℂ) (t : ℝ) : bMode a 0 z t = 2 * z.re := by simp [bMode]

private lemma bMode_ofReal (a : ℝ) (k : ℤ) (z : ℂ) (t : ℝ) :
    (bMode a k z t : ℂ) =
      z * Complex.exp (Complex.I * ((k : ℂ) * (a : ℂ) * (t : ℂ))) +
      starRingEnd ℂ z * Complex.exp (Complex.I * (((-k : ℤ) : ℂ) * (a : ℂ) * (t : ℂ))) := by
  have h2re (w : ℂ) : ((2 * w.re : ℝ) : ℂ) = w + starRingEnd ℂ w :=
    Complex.ext (by simp; ring) (by simp)
  rw [bMode, h2re, map_mul, ← Complex.exp_conj]; congr 2; simp [mul_assoc]

private lemma bMode_mul (a : ℝ) (k₁ k₂ : ℤ) (z₁ z₂ : ℂ) (t : ℝ) :
    bMode a k₁ z₁ t * bMode a k₂ z₂ t =
      bMode a (k₁ + k₂) (z₁ * z₂) t + bMode a (k₁ - k₂) (z₁ * starRingEnd ℂ z₂) t := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_add, bMode_ofReal, bMode_ofReal, bMode_ofReal,
    bMode_ofReal]
  have he (m₁ m₂ : ℤ) :
      Complex.exp (Complex.I * ((m₁ : ℂ) * (a : ℂ) * (t : ℂ))) *
        Complex.exp (Complex.I * ((m₂ : ℂ) * (a : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * (((m₁ + m₂ : ℤ) : ℂ) * (a : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hring :
      (z₁ * Complex.exp (Complex.I * ((k₁ : ℂ) * (a : ℂ) * (t : ℂ))) +
        starRingEnd ℂ z₁ * Complex.exp (Complex.I * (((-k₁ : ℤ) : ℂ) * (a : ℂ) * (t : ℂ)))) *
      (z₂ * Complex.exp (Complex.I * ((k₂ : ℂ) * (a : ℂ) * (t : ℂ))) +
        starRingEnd ℂ z₂ * Complex.exp (Complex.I * (((-k₂ : ℤ) : ℂ) * (a : ℂ) * (t : ℂ)))) =
      (z₁ * z₂) * (Complex.exp (Complex.I * ((k₁ : ℂ) * (a : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * ((k₂ : ℂ) * (a : ℂ) * (t : ℂ)))) +
      (starRingEnd ℂ z₁ * starRingEnd ℂ z₂) *
          (Complex.exp (Complex.I * (((-k₁ : ℤ) : ℂ) * (a : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * (((-k₂ : ℤ) : ℂ) * (a : ℂ) * (t : ℂ)))) +
      ((z₁ * starRingEnd ℂ z₂) * (Complex.exp (Complex.I * ((k₁ : ℂ) * (a : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (((-k₂ : ℤ) : ℂ) * (a : ℂ) * (t : ℂ)))) +
      (starRingEnd ℂ z₁ * z₂) *
          (Complex.exp (Complex.I * (((-k₁ : ℤ) : ℂ) * (a : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * ((k₂ : ℂ) * (a : ℂ) * (t : ℂ))))) := by ring
  rw [hring, he, he, he, he, map_mul, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm (starRingEnd ℂ z₁) z₂,
    show (-k₁ + -k₂ : ℤ) = -(k₁ + k₂) by omega, show (k₁ + -k₂ : ℤ) = k₁ - k₂ by omega,
    show (-k₁ + k₂ : ℤ) = -(k₁ - k₂) by omega]

private lemma hasDerivAt_bMode (a : ℝ) (k : ℤ) (z : ℂ) (t : ℝ) :
    HasDerivAt (bMode a k z) (bMode a k (Complex.I * (k : ℂ) * (a : ℂ) * z) t) t := by
  have hp : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((k : ℂ) * (a : ℂ) * (τ : ℂ)))
      (Complex.I * (k : ℂ) * (a : ℂ)) t := by
    simpa [mul_assoc] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul
      ((k : ℂ) * (a : ℂ))).const_mul Complex.I
  exact ((2 : ℝ) • Complex.reCLM).hasFDerivAt.comp_hasDerivAt t
    (((Complex.hasDerivAt_exp _).comp t hp).const_mul z |>.congr_deriv (by ring))

private lemma contDiff_bMode (a : ℝ) (k : ℤ) (z : ℂ) (N : WithTop ℕ∞) :
    ContDiff ℝ N (bMode a k z) :=
  ((2 : ℝ) • Complex.reCLM).contDiff.comp (contDiff_const.mul
    (((Complex.contDiff_exp (𝕜 := ℂ) (n := N)).restrict_scalars ℝ).comp
      (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff))))

private lemma bMode_periodic {a : ℝ} (ha : a ≠ 0) (k : ℤ) (z : ℂ) (t : ℝ) :
    bMode a k z (t + 2 * Real.pi / a) = bMode a k z t := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  dsimp only [bMode]
  rw [show Complex.I * ((k : ℂ) * (a : ℂ) * ((t + 2 * Real.pi / a : ℝ) : ℂ)) =
      Complex.I * ((k : ℂ) * (a : ℂ) * (t : ℂ)) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; field_simp [haC],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma brusselator_integral_exp_period {a : ℝ} (ha : a ≠ 0) (m : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / a),
      Complex.exp (Complex.I * ((m : ℂ) * (a : ℂ) * (t : ℂ))) =
      if m = 0 then ((2 * Real.pi / a : ℝ) : ℂ) else 0 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hc : Complex.I * (m : ℂ) * (a : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)) haC
    rw [show (fun t : ℝ ↦ Complex.exp (Complex.I * ((m : ℂ) * (a : ℂ) * (t : ℂ)))) =
        fun t : ℝ ↦ Complex.exp ((Complex.I * (m : ℂ) * (a : ℂ)) * (t : ℂ)) from
          funext fun _ ↦ by congr 1; ring,
      integral_exp_mul_complex hc, show (Complex.I * (m : ℂ) * (a : ℂ)) *
        ((2 * Real.pi / a : ℝ) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; field_simp [haC],
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, zero_div]

private lemma brusselator_intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) (u v : ℝ) :
    ∫ t in u..v, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in u..v, f i t := by
  classical
  have hcont : ∀ (t : Finset ι), (∀ i ∈ t, Continuous (f i)) →
      Continuous (fun x ↦ ∑ i ∈ t, f i x) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | insert j s' hj ih =>
      intro hfs; simp_rw [Finset.sum_insert hj]
      exact (hfs j (Finset.mem_insert_self j s')).add
        (ih fun i hi ↦ hfs i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i s)).intervalIntegrable u v)
      ((hcont s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable u v),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma brusselator_integral_fourier_sum {a : ℝ} (ha : a ≠ 0) (s : Finset ℤ) (c : ℤ → ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / a),
      (∑ k ∈ s, c k * Complex.exp (Complex.I * ((k : ℂ) * (a : ℂ) * (t : ℂ)))) *
        Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) =
      if (1 : ℤ) ∈ s then ((2 * Real.pi / a : ℝ) : ℂ) * c 1 else 0 := by
  have hterm (k : ℤ) (t : ℝ) :
      c k * Complex.exp (Complex.I * ((k : ℂ) * (a : ℂ) * (t : ℂ))) *
        Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) =
      c k * Complex.exp (Complex.I * (((k - 1 : ℤ) : ℂ) * (a : ℂ) * (t : ℂ))) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [Finset.sum_mul, hterm]
  have hfc : ∀ k ∈ s, Continuous (fun t : ℝ ↦
      c k * Complex.exp (Complex.I * (((k - 1 : ℤ) : ℂ) * (a : ℂ) * (t : ℂ)))) := fun k _ ↦
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))
  rw [brusselator_intervalIntegral_finset_sum s hfc]
  simp_rw [intervalIntegral.integral_const_mul, brusselator_integral_exp_period ha, sub_eq_zero]
  by_cases h1 : (1 : ℤ) ∈ s
  · simp only [h1, ↓reduceIte]
    rw [Finset.sum_eq_single 1 (fun k _ hk1 ↦ by simp [hk1]) (fun h ↦ (h h1).elim), mul_comm]
    simp
  · simp only [h1, ↓reduceIte]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ 1 from fun h ↦ h1 (h ▸ hk)]

end HarmonicHelpers

section Order0And1

/-- Order-`0` neutral Brusselator profile `ψ^(0)(t, x̄, t̄) = A(x̄, t̄) φ e^{i a t} + c.c.`,
independent of fast `x`. -/
noncomputable def brusselatorPsi0 {n : ℕ} (a : ℝ)
    (A : TauCeti.CoordinateSpace n → ℝ → ℂ) : TwoScaleField n n 2 :=
  fun _ t xbar tbar j ↦ bMode a 1 (A xbar tbar * brusselatorPhi a j) t

theorem brusselatorPsi0_def {n : ℕ} (a : ℝ) (A : TauCeti.CoordinateSpace n → ℝ → ℂ) :
    brusselatorPsi0 a A =
      fun (_ : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n)
        (tbar : ℝ) (j : Fin 2) ↦
        2 * (A xbar tbar * brusselatorPhi a j *
          Complex.exp (Complex.I * ((a : ℂ) * (t : ℂ)))).re := by
  ext x t xbar tbar j; simp [brusselatorPsi0, bMode]

private lemma brusselatorPsi0_bMode {n : ℕ} (a : ℝ) (A : TauCeti.CoordinateSpace n → ℝ → ℂ)
    (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ)
    (j : Fin 2) :
    brusselatorPsi0 a A x t xbar tbar j = bMode a 1 (A xbar tbar * brusselatorPhi a j) t := rfl

@[simp] theorem brusselatorPsi0_apply {n : ℕ} (a : ℝ) (A : TauCeti.CoordinateSpace n → ℝ → ℂ)
    (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ)
    (j : Fin 2) :
    brusselatorPsi0 a A x t xbar tbar j =
      2 * (A xbar tbar * brusselatorPhi a j *
        Complex.exp (Complex.I * ((a : ℂ) * (t : ℂ)))).re := by
  simp [brusselatorPsi0, bMode]

private lemma brusselatorConstMat_mulVec_bMode (a : ℝ) (k : ℤ) (v : Fin 2 → ℂ) (t : ℝ)
    (j : Fin 2) :
    (brusselatorConstMat a).mulVec (fun i ↦ bMode a k (v i) t) j =
      bMode a k (((brusselatorConstMat a).map Complex.ofReal).mulVec v j) t := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  rw [bMode_add, bMode_real_mul, bMode_real_mul]

/-- Order-`0` matching equation: `brusselatorPsi0 a A` solves `(∂_t - M - L^(0)) ψ^(0) = 0` for
`a ≠ 0`. -/
theorem solvesMatchingEqn_brusselator_order0 {n : ℕ} (d₁ d₂ : ℝ) {a : ℝ} (ha : a ≠ 0)
    (A : TauCeti.CoordinateSpace n → ℝ → ℂ) (inv_r_dr : ℝ → ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n n 2) (hψ0 : ψ 0 = brusselatorPsi0 a A) :
    SolvesMatchingEqn (brusselatorConstMat a) (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 inv_r_dr
      ψ nonlinTerm 0 := by
  intro x t xbar tbar; ext j
  have hL0 : multiScaleDiffOp (diagLaplacianOp n ![d₁, d₂]) le_rfl 0
      (fun y yb ↦ brusselatorPsi0 a A y t yb tbar) x xbar = 0 := by
    have hfun : (fun y yb ↦ brusselatorPsi0 a A y t yb tbar) =
        fun _ yb ↦ brusselatorPsi0 a A x t yb tbar := funext fun _ ↦ funext fun _ ↦ rfl
    rw [hfun, multiScaleDiffOp_diagLaplacianOp]; simp
  rw [matchingRHS_zero, Pi.zero_apply, hψ0, matchingLHS_def, hL0, sub_zero]
  have hd : HasDerivAt (fun τ ↦ brusselatorPsi0 a A x τ xbar tbar)
      (fun i ↦ bMode a 1 (Complex.I * (1 : ℂ) * (a : ℂ) * (A xbar tbar * brusselatorPhi a i)) t)
      t := hasDerivAt_pi.mpr fun i ↦
    (hasDerivAt_bMode a 1 (A xbar tbar * brusselatorPhi a i) t).congr_deriv (by simp)
  have hmvec : (brusselatorConstMat a).mulVec (brusselatorPsi0 a A x t xbar tbar) j =
      bMode a 1 (((brusselatorConstMat a).map Complex.ofReal).mulVec
        (fun i ↦ A xbar tbar * brusselatorPhi a i) j) t :=
    brusselatorConstMat_mulVec_bMode a 1 (fun i ↦ A xbar tbar * brusselatorPhi a i) t j
  rw [hd.deriv, Pi.sub_apply, hmvec, ← bMode_sub]
  have hmul : ((brusselatorConstMat a).map Complex.ofReal).mulVec
      (fun i ↦ A xbar tbar * brusselatorPhi a i) =
      A xbar tbar • ((brusselatorConstMat a).map Complex.ofReal).mulVec (brusselatorPhi a) := by
    simpa [Pi.smul_def, smul_eq_mul] using Matrix.mulVec_smul
      ((brusselatorConstMat a).map Complex.ofReal) (A xbar tbar) (brusselatorPhi a)
  rw [hmul, brusselatorConstMat_mulVec_phi ha]
  simp only [Pi.smul_apply, smul_eq_mul]
  convert bMode_zero_coeff a 1 t using 2; ring

/-- Quadratic order-`1` nonlinear reaction term `N^(1)` from expanding
`brusselatorReaction a (r u) (r v) (r^2 μbar)` at `O(r^2)`. -/
noncomputable def brusselatorNonlin1 {n : ℕ} (a : ℝ) (ψ₀ : TwoScaleField n n 2) :
    TwoScaleField n n 2 :=
  fun x t xbar tbar ↦
    (((1 + a ^ 2) / a) * (ψ₀ x t xbar tbar 0) ^ 2 +
      2 * a * ψ₀ x t xbar tbar 0 * ψ₀ x t xbar tbar 1) • ![1, -1]

theorem brusselatorNonlin1_def {n : ℕ} (a : ℝ) (ψ₀ : TwoScaleField n n 2)
    (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) :
    brusselatorNonlin1 a ψ₀ x t xbar tbar =
      (((1 + a ^ 2) / a) * (ψ₀ x t xbar tbar 0) ^ 2 +
        2 * a * ψ₀ x t xbar tbar 0 * ψ₀ x t xbar tbar 1) • ![1, -1] := by rfl

@[simp] theorem brusselatorNonlin1_apply_zero {n : ℕ} (a : ℝ) (ψ₀ : TwoScaleField n n 2)
    (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) :
    brusselatorNonlin1 a ψ₀ x t xbar tbar 0 =
      ((1 + a ^ 2) / a) * (ψ₀ x t xbar tbar 0) ^ 2 +
        2 * a * ψ₀ x t xbar tbar 0 * ψ₀ x t xbar tbar 1 := by simp [brusselatorNonlin1]

@[simp] theorem brusselatorNonlin1_apply_one {n : ℕ} (a : ℝ) (ψ₀ : TwoScaleField n n 2)
    (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) :
    brusselatorNonlin1 a ψ₀ x t xbar tbar 1 =
      -(((1 + a ^ 2) / a) * (ψ₀ x t xbar tbar 0) ^ 2 +
        2 * a * ψ₀ x t xbar tbar 0 * ψ₀ x t xbar tbar 1) := by simp [brusselatorNonlin1]

/-- Second-harmonic order-`1` amplitude `V = ((1 + i a)^2 / (3 a^3)) (-2 i a, 1 + 2 i a)^⊤`. -/
noncomputable def brusselatorV (a : ℝ) : Fin 2 → ℂ :=
  ((1 + Complex.I * (a : ℂ)) ^ 2 / (3 * (a : ℂ) ^ 3)) •
    ![-2 * Complex.I * (a : ℂ), 1 + 2 * Complex.I * (a : ℂ)]

/-- Zero-harmonic order-`1` amplitude `V₀ = (2 (a^2 - 1) / a^3) (0, 1)^⊤`. -/
noncomputable def brusselatorV0 (a : ℝ) : Fin 2 → ℝ := (2 * (a ^ 2 - 1) / a ^ 3) • ![0, 1]

theorem brusselatorV_def (a : ℝ) : brusselatorV a =
    ((1 + Complex.I * (a : ℂ)) ^ 2 / (3 * (a : ℂ) ^ 3)) •
      ![-2 * Complex.I * (a : ℂ), 1 + 2 * Complex.I * (a : ℂ)] := by rfl

theorem brusselatorV0_def (a : ℝ) : brusselatorV0 a =
    (2 * (a ^ 2 - 1) / a ^ 3) • ![0, 1] := by rfl

/-- Order-`1` correction field `ψ^(1) = A^2 V e^{2 i a t} + c.c. + |A|^2 V₀ + C ψ^(0)`. -/
noncomputable def brusselatorPsi1 {n : ℕ} (a C : ℝ)
    (A : TauCeti.CoordinateSpace n → ℝ → ℂ) : TwoScaleField n n 2 :=
  fun x t xbar tbar j ↦
    bMode a 2 (A xbar tbar ^ 2 * brusselatorV a j) t +
      Complex.normSq (A xbar tbar) * brusselatorV0 a j +
      C * brusselatorPsi0 a A x t xbar tbar j

theorem brusselatorPsi1_def {n : ℕ} (a C : ℝ) (A : TauCeti.CoordinateSpace n → ℝ → ℂ) :
    brusselatorPsi1 a C A =
      fun (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n)
        (tbar : ℝ) (j : Fin 2) ↦
        2 * (A xbar tbar ^ 2 * brusselatorV a j *
            Complex.exp (Complex.I * (2 * (a : ℂ) * (t : ℂ)))).re +
          Complex.normSq (A xbar tbar) * brusselatorV0 a j +
          C * brusselatorPsi0 a A x t xbar tbar j := by
  ext x t xbar tbar j; simp [brusselatorPsi1, bMode]

private lemma brusselatorPsi1_bMode {n : ℕ} (a C : ℝ) (A : TauCeti.CoordinateSpace n → ℝ → ℂ)
    (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ)
    (j : Fin 2) :
    brusselatorPsi1 a C A x t xbar tbar j =
      bMode a 2 (A xbar tbar ^ 2 * brusselatorV a j) t +
        Complex.normSq (A xbar tbar) * brusselatorV0 a j +
        C * brusselatorPsi0 a A x t xbar tbar j := rfl

@[simp] theorem brusselatorPsi1_apply {n : ℕ} (a C : ℝ)
    (A : TauCeti.CoordinateSpace n → ℝ → ℂ) (x : TauCeti.CoordinateSpace n) (t : ℝ)
    (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) (j : Fin 2) :
    brusselatorPsi1 a C A x t xbar tbar j =
      2 * (A xbar tbar ^ 2 * brusselatorV a j *
          Complex.exp (Complex.I * (2 * (a : ℂ) * (t : ℂ)))).re +
        Complex.normSq (A xbar tbar) * brusselatorV0 a j +
        C * brusselatorPsi0 a A x t xbar tbar j := by simp [brusselatorPsi1, bMode]

private lemma brusselatorV_linear_eqn {a : ℝ} (ha : a ≠ 0) :
    (2 * Complex.I * (a : ℂ)) • brusselatorV a -
        ((brusselatorConstMat a).map Complex.ofReal).mulVec (brusselatorV a) =
      (((1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ)) • (![1, -1] : Fin 2 → ℂ)) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  ext j; fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, brusselatorV, brusselatorConstMat_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] <;>
    · push_cast; field_simp [haC]; ring_nf; simp [Complex.I_sq]; ring

private lemma brusselatorV0_linear_eqn {a : ℝ} (ha : a ≠ 0) :
    -((brusselatorConstMat a).mulVec (brusselatorV0 a)) =
      (2 * (1 - a ^ 2) / a) • (![1, -1] : Fin 2 → ℝ) := by
  ext j; fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, brusselatorV0, brusselatorConstMat_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;>
    · field_simp [ha]; ring

private lemma brusselatorNonlin1_psi0_scalar {a : ℝ} (ha : a ≠ 0) (z : ℂ) (t : ℝ) :
    ((1 + a ^ 2) / a) * (bMode a 1 (z * brusselatorPhi a 0) t) ^ 2 +
      2 * a * bMode a 1 (z * brusselatorPhi a 0) t * bMode a 1 (z * brusselatorPhi a 1) t =
      bMode a 2 (z ^ 2 * ((1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ))) t +
        Complex.normSq z * (2 * (1 - a ^ 2) / a) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hphi0 : brusselatorPhi a 0 = 1 := rfl
  have hphi1 : brusselatorPhi a 1 = -1 + Complex.I / (a : ℂ) := rfl
  rw [hphi0, hphi1, mul_one, mul_assoc (2 * a), sq (bMode a 1 z t), bMode_mul, bMode_mul]
  simp only [show (1 : ℤ) + 1 = 2 from rfl, sub_self, bMode_zero_freq]
  have h2coeff : (((1 + a ^ 2) / a : ℝ) : ℂ) * (z * z) +
      ((2 * a : ℝ) : ℂ) * (z * (z * (-1 + Complex.I / (a : ℂ)))) =
      z ^ 2 * ((1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ)) := by
    push_cast; field_simp [haC]; ring_nf; rw [Complex.I_sq]; ring
  have h0re1 : (z * starRingEnd ℂ z).re = Complex.normSq z := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  have h0re2 : (z * starRingEnd ℂ (z * (-1 + Complex.I / (a : ℂ)))).re = -Complex.normSq z := by
    rw [map_mul, ← mul_assoc, Complex.mul_conj]
    have hconj : starRingEnd ℂ (-1 + Complex.I / (a : ℂ)) = -1 - Complex.I / (a : ℂ) := by
      simp [sub_eq_add_neg, neg_div]
    rw [hconj, Complex.re_ofReal_mul]
    have hre : (-1 - Complex.I / (a : ℂ)).re = -1 := by
      rw [Complex.sub_re, Complex.div_ofReal_re]; simp
    rw [hre]; ring
  have hconst : ((1 + a ^ 2) / a) * (2 * (z * starRingEnd ℂ z).re) +
      2 * a * (2 * (z * starRingEnd ℂ (z * (-1 + Complex.I / (a : ℂ)))).re) =
      Complex.normSq z * (2 * (1 - a ^ 2) / a) := by rw [h0re1, h0re2]; field_simp [ha]; ring
  have hcomb :
      (1 + a ^ 2) / a * bMode a 2 (z * z) t +
        2 * a * bMode a 2 (z * (z * (-1 + Complex.I / (a : ℂ)))) t =
      bMode a 2 (z ^ 2 * ((1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ))) t := by
    rw [← bMode_real_mul, ← bMode_real_mul, ← bMode_add, h2coeff]
  linarith [hcomb, hconst]

/-- Order-`1` matching equation: `L^(1) ψ^(0) = 0`, so `B^(1) = N^(1)`, and
`ψ^(1) = brusselatorPsi1 a C A` solves `(∂_t - M - L^(0)) ψ^(1) = N^(1)` for every `a ≠ 0` and
`C : ℝ`. -/
theorem solvesMatchingEqn_brusselator_order1 {n : ℕ} (d₁ d₂ : ℝ) {a : ℝ} (ha : a ≠ 0) (C : ℝ)
    (A : TauCeti.CoordinateSpace n → ℝ → ℂ) (inv_r_dr : ℝ → ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n n 2)
    (hψ0 : ψ 0 = brusselatorPsi0 a A) (hψ1 : ψ 1 = brusselatorPsi1 a C A)
    (hN1 : nonlinTerm 1 = brusselatorNonlin1 a (brusselatorPsi0 a A)) :
    (∀ x t xbar tbar,
      matchingRHS (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 1
        x t xbar tbar = brusselatorNonlin1 a (brusselatorPsi0 a A) x t xbar tbar) ∧
    SolvesMatchingEqn (brusselatorConstMat a) (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 inv_r_dr
      ψ nonlinTerm 1 := by
  have hB1 (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) :
      matchingRHS (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 1
        x t xbar tbar = brusselatorNonlin1 a (brusselatorPsi0 a A) x t xbar tbar := by
    rw [matchingRHS_of_pos_of_lt _ _ le_rfl (by omega), show Finset.Icc 1 1 = {1} by decide,
      Finset.sum_singleton, Nat.sub_self, hψ0, hN1]
    have hfun : (fun y yb ↦ brusselatorPsi0 a A y t yb tbar) =
        fun _ yb ↦ brusselatorPsi0 a A x t yb tbar := funext fun _ ↦ funext fun _ ↦ rfl
    rw [hfun, multiScaleDiffOp_diagLaplacianOp]; simp
  refine ⟨hB1, fun x t xbar tbar ↦ ?_⟩
  rw [hB1, hψ1, matchingLHS_def]
  have hL0 : multiScaleDiffOp (diagLaplacianOp n ![d₁, d₂]) le_rfl 0
      (fun y yb ↦ brusselatorPsi1 a C A y t yb tbar) x xbar = 0 := by
    have hfun : (fun y yb ↦ brusselatorPsi1 a C A y t yb tbar) =
        fun _ yb ↦ brusselatorPsi1 a C A x t yb tbar := funext fun _ ↦ funext fun _ ↦ rfl
    rw [hfun, multiScaleDiffOp_diagLaplacianOp]; simp
  rw [hL0, sub_zero]
  set z : ℂ := A xbar tbar
  have hd : HasDerivAt (fun τ ↦ brusselatorPsi1 a C A x τ xbar tbar)
      (fun i ↦ bMode a 2 (Complex.I * (2 : ℂ) * (a : ℂ) * (z ^ 2 * brusselatorV a i)) t +
        C * bMode a 1 (Complex.I * (1 : ℂ) * (a : ℂ) * (z * brusselatorPhi a i)) t) t := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have h1 := hasDerivAt_bMode a 2 (z ^ 2 * brusselatorV a i) t
    have h2 := hasDerivAt_const t (Complex.normSq z * brusselatorV0 a i)
    have h3 := (hasDerivAt_bMode a 1 (z * brusselatorPhi a i) t).const_mul C
    have hfn : (fun τ ↦ brusselatorPsi1 a C A x τ xbar tbar i) =
        fun τ ↦ (bMode a 2 (z ^ 2 * brusselatorV a i) τ +
          Complex.normSq z * brusselatorV0 a i) + C * bMode a 1 (z * brusselatorPhi a i) τ := rfl
    rw [hfn]; simpa using (h1.fun_add h2).fun_add h3
  rw [hd.deriv]
  have h0eq := solvesMatchingEqn_brusselator_order0 d₁ d₂ ha A inv_r_dr
    (fun _ ↦ brusselatorPsi0 a A) nonlinTerm rfl x t xbar tbar
  have hL0_psi0 : multiScaleDiffOp (diagLaplacianOp n ![d₁, d₂]) le_rfl 0
      (fun y yb ↦ brusselatorPsi0 a A y t yb tbar) x xbar = 0 := by
    have hfun : (fun y yb ↦ brusselatorPsi0 a A y t yb tbar) =
        fun _ yb ↦ brusselatorPsi0 a A x t yb tbar := funext fun _ ↦ funext fun _ ↦ rfl
    rw [hfun, multiScaleDiffOp_diagLaplacianOp]; simp
  rw [matchingRHS_zero, matchingLHS_def] at h0eq
  dsimp only at h0eq
  rw [hL0_psi0, sub_zero] at h0eq
  have hd0 : deriv (fun τ ↦ brusselatorPsi0 a A x τ xbar tbar) t =
      fun i ↦ bMode a 1 (Complex.I * (1 : ℂ) * (a : ℂ) * (z * brusselatorPhi a i)) t := by
    have hpi : HasDerivAt (fun τ ↦ brusselatorPsi0 a A x τ xbar tbar)
        (fun i ↦ bMode a 1 (Complex.I * (1 : ℂ) * (a : ℂ) * (z * brusselatorPhi a i)) t) t :=
      hasDerivAt_pi.mpr fun i ↦ (hasDerivAt_bMode a 1 (z * brusselatorPhi a i) t).congr_deriv
        (by simp)
    simpa using hpi.deriv
  rw [hd0] at h0eq
  have hM1 : (brusselatorConstMat a).mulVec (brusselatorPsi1 a C A x t xbar tbar) =
      (fun j ↦ bMode a 2 (((brusselatorConstMat a).map Complex.ofReal).mulVec
          (fun i ↦ z ^ 2 * brusselatorV a i) j) t) +
      Complex.normSq z • (brusselatorConstMat a).mulVec (brusselatorV0 a) +
      C • (brusselatorConstMat a).mulVec (brusselatorPsi0 a A x t xbar tbar) := by
    have hdecomp : brusselatorPsi1 a C A x t xbar tbar =
        (fun i ↦ bMode a 2 (z ^ 2 * brusselatorV a i) t) +
        Complex.normSq z • brusselatorV0 a + C • brusselatorPsi0 a A x t xbar tbar :=
      funext fun i ↦ brusselatorPsi1_bMode a C A x t xbar tbar i
    rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    congr 2; ext j
    exact brusselatorConstMat_mulVec_bMode a 2 (fun i ↦ z ^ 2 * brusselatorV a i) t j
  have hV := congrArg (z ^ 2 • ·) (brusselatorV_linear_eqn ha)
  rw [smul_sub, smul_smul, ← Matrix.mulVec_smul] at hV
  have hV0 := brusselatorV0_linear_eqn ha
  ext j
  have h0j : bMode a 1 (Complex.I * (1 : ℂ) * (a : ℂ) * (z * brusselatorPhi a j)) t -
      (brusselatorConstMat a).mulVec (brusselatorPsi0 a A x t xbar tbar) j = 0 := congrFun h0eq j
  have hVj := congrFun hV j
  have hV0j := congrFun hV0 j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hVj hV0j
  rw [Pi.sub_apply, hM1, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have hstep :
      bMode a 2 (Complex.I * 2 * (a : ℂ) * (z ^ 2 * brusselatorV a j)) t +
        C * bMode a 1 (Complex.I * 1 * (a : ℂ) * (z * brusselatorPhi a j)) t -
        (bMode a 2 (((brusselatorConstMat a).map Complex.ofReal).mulVec
            (fun i ↦ z ^ 2 * brusselatorV a i) j) t +
          Complex.normSq z * (brusselatorConstMat a).mulVec (brusselatorV0 a) j +
          C * (brusselatorConstMat a).mulVec (brusselatorPsi0 a A x t xbar tbar) j) =
      bMode a 2 ((Complex.I * 2 * (a : ℂ) * (z ^ 2 * brusselatorV a j)) -
          ((brusselatorConstMat a).map Complex.ofReal).mulVec
            (fun i ↦ z ^ 2 * brusselatorV a i) j) t +
        Complex.normSq z * (-(brusselatorConstMat a).mulVec (brusselatorV0 a) j) +
        C * (bMode a 1 (Complex.I * 1 * (a : ℂ) * (z * brusselatorPhi a j)) t -
          (brusselatorConstMat a).mulVec (brusselatorPsi0 a A x t xbar tbar) j) := by
    rw [bMode_sub]; ring
  rw [hstep, h0j, mul_zero, add_zero, hV0j]
  have hVarg : Complex.I * 2 * (a : ℂ) * (z ^ 2 * brusselatorV a j) -
      ((brusselatorConstMat a).map Complex.ofReal).mulVec (fun i ↦ z ^ 2 * brusselatorV a i) j =
      z ^ 2 * ((1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ)) * (![1, -1] : Fin 2 → ℂ) j := by
    have hsm : (fun i ↦ z ^ 2 * brusselatorV a i) = z ^ 2 • brusselatorV a := rfl
    rw [hsm]; linear_combination hVj
  rw [hVarg, brusselatorNonlin1_def, Pi.smul_apply, smul_eq_mul,
    brusselatorPsi0_bMode, brusselatorPsi0_bMode]
  have hsc := brusselatorNonlin1_psi0_scalar ha z t
  have hscz : ((1 + a ^ 2) / a) * (bMode a 1 (A xbar tbar * brusselatorPhi a 0) t) ^ 2 +
      2 * a * bMode a 1 (A xbar tbar * brusselatorPhi a 0) t *
        bMode a 1 (A xbar tbar * brusselatorPhi a 1) t =
      bMode a 2 (z ^ 2 * ((1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ))) t +
        Complex.normSq z * (2 * (1 - a ^ 2) / a) := hsc
  rw [hscz]
  fin_cases j
  · simp [bMode]
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg,
      mul_one, bMode_neg]; ring

/-- Expanding `brusselatorReaction a (r u) (r v) (r^2 μbar)` at `O(r^2)` yields `(1 + a^2) / a` as
the coefficient of `u^2`, which differs from `(1 + a^2) / a^2` for every `a ≠ 0`, `a ≠ 1`. -/
theorem brusselator_nonlin1_printed_coeff_ne {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (u v μbar r : ℝ) :
    brusselatorReaction a (r * u) (r * v) (r ^ 2 * μbar) =
      r ^ 2 * (((1 + a ^ 2) / a) * u ^ 2 + 2 * a * u * v) +
        r ^ 3 * (u ^ 2 * v) + r ^ 4 * (((1 + a ^ 2) * μbar / a) * u ^ 2) ∧
    (1 + a ^ 2) / a ^ 2 ≠ (1 + a ^ 2) / a := by
  refine ⟨by rw [brusselatorReaction_def]; field_simp [ha0]; ring, fun heq ↦ ?_⟩
  have hpos : 1 + a ^ 2 ≠ 0 := by positivity
  have h1 : (1 + a ^ 2) * a = (1 + a ^ 2) * a ^ 2 := by
    have h := congrArg (· * (a ^ 2 * a)) heq
    have hl : (1 + a ^ 2) / a ^ 2 * (a ^ 2 * a) = (1 + a ^ 2) * a := by field_simp [ha0]
    have hr : (1 + a ^ 2) / a * (a ^ 2 * a) = (1 + a ^ 2) * a ^ 2 := by field_simp [ha0]
    linarith
  have h2 : a = a ^ 2 := mul_left_cancel₀ hpos h1
  exact ha1 (mul_left_cancel₀ ha0 (by linarith)).symm

/-- Replacing `(1 + i a)^2` by `(1 + i a)^3` in `V` fails the second-harmonic order-`1` equation
`(2 i a I - M) V = N^(1,2)` for every `a ≠ 0`. -/
theorem brusselator_printed_V_fails_order1 {a : ℝ} (ha : a ≠ 0) :
    let V_printed : Fin 2 → ℂ :=
      ((1 + Complex.I * (a : ℂ)) ^ 3 / (3 * (a : ℂ) ^ 3)) •
        ![-2 * Complex.I * (a : ℂ), 1 + 2 * Complex.I * (a : ℂ)]
    (2 * Complex.I * (a : ℂ)) • V_printed -
        ((brusselatorConstMat a).map Complex.ofReal).mulVec V_printed ≠
      (((1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ)) • (![1, -1] : Fin 2 → ℂ)) := by
  intro V_printed heq
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hrel : V_printed = (1 + Complex.I * (a : ℂ)) • brusselatorV a := by
    ext j; dsimp only [V_printed]; rw [brusselatorV_def]; simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrel, smul_comm, Matrix.mulVec_smul, ← smul_sub, brusselatorV_linear_eqn ha] at heq
  have h0 := congrFun heq 0
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
  have hfac : (1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 fun hzero ↦ by have := congrArg Complex.re hzero; simp at this) haC
  exact (mul_ne_zero (mul_ne_zero Complex.I_ne_zero haC) hfac) (by linear_combination h0)

end Order0And1

section Order2AndTheorem54

/-- Complex spatial Laplacian `Δ_{x̄} A = ∑_{j=1}^n ∂_{x̄_j}^2 A` matching `diagLaplacianOp`. -/
noncomputable def brusselatorLaplacian {n : ℕ}
    (A : TauCeti.CoordinateSpace n → ℝ → ℂ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) : ℂ :=
  ∑ j : Fin n, multiIndexDeriv (Pi.single j 2) (fun y ↦ A y tbar) xbar

theorem brusselatorLaplacian_def {n : ℕ} (A : TauCeti.CoordinateSpace n → ℝ → ℂ)
    (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) :
    brusselatorLaplacian A xbar tbar =
      ∑ j : Fin n, multiIndexDeriv (Pi.single j 2) (fun y ↦ A y tbar) xbar := by rfl

/-- Exact `O(r^3)` nonlinear reaction term `N^(2)` of the Brusselator including the cubic
`(ψ₁^(0))^2 ψ₂^(0)` contribution. -/
noncomputable def brusselatorNonlin2 {n : ℕ} (a : ℝ) (μbar : ℝ → ℝ)
    (ψ₀ ψ₁ : TwoScaleField n n 2) : TwoScaleField n n 2 :=
  fun x t xbar tbar ↦
    ((1 + a ^ 2) * μbar tbar * ψ₀ x t xbar tbar 0 +
      2 * ((1 + a ^ 2) / a) * ψ₀ x t xbar tbar 0 * ψ₁ x t xbar tbar 0 +
      2 * a * (ψ₀ x t xbar tbar 0 * ψ₁ x t xbar tbar 1 +
        ψ₁ x t xbar tbar 0 * ψ₀ x t xbar tbar 1) +
      (ψ₀ x t xbar tbar 0) ^ 2 * ψ₀ x t xbar tbar 1) • ![1, -1]

theorem brusselatorNonlin2_def {n : ℕ} (a : ℝ) (μbar : ℝ → ℝ)
    (ψ₀ ψ₁ : TwoScaleField n n 2) (x : TauCeti.CoordinateSpace n) (t : ℝ)
    (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) :
    brusselatorNonlin2 a μbar ψ₀ ψ₁ x t xbar tbar =
      ((1 + a ^ 2) * μbar tbar * ψ₀ x t xbar tbar 0 +
        2 * ((1 + a ^ 2) / a) * ψ₀ x t xbar tbar 0 * ψ₁ x t xbar tbar 0 +
        2 * a * (ψ₀ x t xbar tbar 0 * ψ₁ x t xbar tbar 1 +
          ψ₁ x t xbar tbar 0 * ψ₀ x t xbar tbar 1) +
        (ψ₀ x t xbar tbar 0) ^ 2 * ψ₀ x t xbar tbar 1) • ![1, -1] := by rfl

/-- Order-`2` nonlinear expansion of `brusselatorNonlin` along `r ψ₀ + r^2 ψ₁`, confirming the exact
`O(r^3)` scalar coefficient in `brusselatorNonlin2`. -/
theorem brusselator_nonlin_expansion_order3 {a : ℝ} (ha : a ≠ 0) (u₀ v₀ u₁ v₁ μbar r : ℝ) :
    (1 + a ^ 2) * (r * u₀ + r ^ 2 * u₁) * (r ^ 2 * μbar) +
      brusselatorReaction a (r * u₀ + r ^ 2 * u₁) (r * v₀ + r ^ 2 * v₁) (r ^ 2 * μbar) =
      r ^ 2 * (((1 + a ^ 2) / a) * u₀ ^ 2 + 2 * a * u₀ * v₀) +
      r ^ 3 * ((1 + a ^ 2) * μbar * u₀ + 2 * ((1 + a ^ 2) / a) * u₀ * u₁ +
        2 * a * (u₀ * v₁ + u₁ * v₀) + u₀ ^ 2 * v₀) +
      r ^ 4 * ((1 + a ^ 2) * μbar * u₁ + ((1 + a ^ 2) / a) * u₁ ^ 2 +
        ((1 + a ^ 2) * μbar / a) * u₀ ^ 2 + 2 * a * u₁ * v₁ +
        u₀ ^ 2 * v₁ + 2 * u₀ * u₁ * v₀) +
      r ^ 5 * (2 * ((1 + a ^ 2) * μbar / a) * u₀ * u₁ + u₁ ^ 2 * v₀ + 2 * u₀ * u₁ * v₁) +
      r ^ 6 * (((1 + a ^ 2) * μbar / a) * u₁ ^ 2 + u₁ ^ 2 * v₁) := by
  rw [brusselatorReaction_def]; field_simp [ha]; ring

/-- Global blown-up complex Ginzburg--Landau modulation equation on spatially `C^2` and temporally
`C^1` complex envelopes `A`. -/
def IsComplexGLModulation {n : ℕ} (d₁ d₂ a : ℝ) (μbar inv_r_dr : ℝ → ℝ)
    (A : TauCeti.CoordinateSpace n → ℝ → ℂ) : Prop :=
  (∀ tbar, ContDiff ℝ 2 (fun y ↦ A y tbar)) ∧
    (∀ xbar, ContDiff ℝ 1 (fun s ↦ A xbar s)) ∧
    ∀ xbar tbar, deriv (fun s ↦ A xbar s) tbar =
      brusselatorC1 d₁ d₂ a * brusselatorLaplacian A xbar tbar +
        (brusselatorC2 a * (μbar tbar : ℂ) - (inv_r_dr tbar : ℂ)) * A xbar tbar -
        brusselatorC3 a * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ)

@[simp, grind =] theorem isComplexGLModulation_iff {n : ℕ} (d₁ d₂ a : ℝ)
    (μbar inv_r_dr : ℝ → ℝ) (A : TauCeti.CoordinateSpace n → ℝ → ℂ) :
    IsComplexGLModulation d₁ d₂ a μbar inv_r_dr A ↔
      (∀ tbar, ContDiff ℝ 2 (fun y ↦ A y tbar)) ∧
        (∀ xbar, ContDiff ℝ 1 (fun s ↦ A xbar s)) ∧
        ∀ xbar tbar, deriv (fun s ↦ A xbar s) tbar =
          brusselatorC1 d₁ d₂ a * brusselatorLaplacian A xbar tbar +
            (brusselatorC2 a * (μbar tbar : ℂ) - (inv_r_dr tbar : ℂ)) * A xbar tbar -
            brusselatorC3 a * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ) := Iff.rfl

/-- Static specialization `(μ̄ ≡ 1, r⁻¹ ∂_{t̄} r ≡ 0)` of `IsComplexGLModulation` recovers the
static complex Ginzburg--Landau equation. -/
theorem isComplexGLModulation_static_iff {n : ℕ} (d₁ d₂ a : ℝ)
    (A : TauCeti.CoordinateSpace n → ℝ → ℂ) :
    IsComplexGLModulation d₁ d₂ a (fun _ ↦ 1) (fun _ ↦ 0) A ↔
      (∀ T, ContDiff ℝ 2 (fun X ↦ A X T)) ∧
        (∀ X, ContDiff ℝ 1 (fun T ↦ A X T)) ∧
        ∀ X T, deriv (fun s ↦ A X s) T =
          brusselatorC1 d₁ d₂ a * brusselatorLaplacian A X T + brusselatorC2 a * A X T -
            brusselatorC3 a * A X T * (Complex.normSq (A X T) : ℂ) := by
  simp [IsComplexGLModulation]

/-- The `e^{i a t}` harmonic vector `B^(2,1)` in the Fourier expansion of `B^(2)`. -/
noncomputable def brusselatorOrder2Harmonic1 {n : ℕ} (d₁ d₂ a : ℝ) (μbar inv_r_dr : ℝ → ℝ)
    (A : TauCeti.CoordinateSpace n → ℝ → ℂ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) :
    Fin 2 → ℂ :=
  let z := A xbar tbar
  let dz := deriv (fun s ↦ A xbar s) tbar
  let lapA := brusselatorLaplacian A xbar tbar
  fun j ↦
    -(dz + (inv_r_dr tbar : ℂ) * z) * brusselatorPhi a j +
      ((![d₁, d₂] j : ℝ) : ℂ) * lapA * brusselatorPhi a j +
      (((1 + a ^ 2 : ℝ) : ℂ) * (μbar tbar : ℂ) * z -
        2 * brusselatorC3 a * z * (Complex.normSq z : ℂ)) * (![1, -1] : Fin 2 → ℂ) j

private noncomputable def brusselatorOrder2Harm2Scalar (a C : ℝ) (z : ℂ) : ℂ :=
  (2 * C : ℂ) * z ^ 2 * ((1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ))

private noncomputable def brusselatorOrder2Harm3Scalar (a : ℝ) (z : ℂ) : ℂ :=
  z ^ 3 * (2 * (((1 + a ^ 2) / a : ℝ) : ℂ) * brusselatorV a 0 +
    2 * (a : ℂ) * (brusselatorV a 1 + brusselatorV a 0 * brusselatorPhi a 1) +
    brusselatorPhi a 1)

private noncomputable def brusselatorOrder2Harm0Scalar (a C : ℝ) (z : ℂ) : ℝ :=
  2 * C * Complex.normSq z * (2 * (1 - a ^ 2) / a)

private lemma brusselator_cubic_coeff_eq {a : ℝ} (ha : a ≠ 0) :
    2 * (((1 + a ^ 2) / a : ℝ) : ℂ) * (brusselatorV a 0 + (brusselatorV0 a 0 : ℂ)) +
      2 * (a : ℂ) * (brusselatorV a 1 + (brusselatorV0 a 1 : ℂ) +
        brusselatorV a 0 * starRingEnd ℂ (brusselatorPhi a 1) +
        (brusselatorV0 a 0 : ℂ) * brusselatorPhi a 1) +
      (2 * brusselatorPhi a 1 + starRingEnd ℂ (brusselatorPhi a 1)) =
    -2 * brusselatorC3 a := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hconj : starRingEnd ℂ (brusselatorPhi a 1) = -1 - Complex.I / (a : ℂ) := by
    simp [brusselatorPhi_def, sub_eq_add_neg, neg_div]
  rw [hconj, brusselatorC3_def, brusselatorV_def, brusselatorV0_def, brusselatorPhi_def]
  simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, Complex.ofReal_zero, add_zero, zero_mul]
  push_cast; field_simp [haC]; ring_nf; simp [Complex.I_sq]; ring

/-- Omitting `(ψ₁^(0))^2 ψ₂^(0)` from `N^(2)` shifts the `e^{i a t}` cubic coefficient (after
pairing with `φ*`) away from `brusselatorC3 a` by `3 / 2 - i / (2 a) ≠ 0` (whose real part is
`3 / 2 ≠ 0` for all `a ≠ 0`). -/
theorem brusselator_omitted_cubic_ne_c3 {a : ℝ} (ha : a ≠ 0) :
    let printedCubicCoeff : ℂ :=
      -(1 / 2 : ℂ) *
        (2 * (((1 + a ^ 2) / a : ℝ) : ℂ) * (brusselatorV a 0 + (brusselatorV0 a 0 : ℂ)) +
          2 * (a : ℂ) * (brusselatorV a 1 + (brusselatorV0 a 1 : ℂ) +
            brusselatorV a 0 * starRingEnd ℂ (brusselatorPhi a 1) +
            (brusselatorV0 a 0 : ℂ) * brusselatorPhi a 1))
    brusselatorC3 a - printedCubicCoeff = (3 / 2 : ℂ) - Complex.I / (2 * (a : ℂ)) ∧
      (brusselatorC3 a - printedCubicCoeff).re = 3 / 2 ∧
      printedCubicCoeff ≠ brusselatorC3 a := by
  intro printedCubicCoeff
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hconj : starRingEnd ℂ (brusselatorPhi a 1) = -1 - Complex.I / (a : ℂ) := by
    simp [brusselatorPhi_def, sub_eq_add_neg, neg_div]
  have hdiff : brusselatorC3 a - printedCubicCoeff = (3 / 2 : ℂ) - Complex.I / (2 * (a : ℂ)) := by
    have hfull := brusselator_cubic_coeff_eq ha
    have hcube : (1 / 2 : ℂ) * (2 * brusselatorPhi a 1 + starRingEnd ℂ (brusselatorPhi a 1)) =
        -(3 / 2 : ℂ) + Complex.I / (2 * (a : ℂ)) := by
      have hphi1 : brusselatorPhi a 1 = -1 + Complex.I / (a : ℂ) := rfl
      rw [hconj, hphi1]; field_simp [haC]; ring
    dsimp only [printedCubicCoeff]
    linear_combination (1 / 2 : ℂ) * hfull - hcube
  have hre : (brusselatorC3 a - printedCubicCoeff).re = 3 / 2 := by
    rw [hdiff, show Complex.I / (2 * (a : ℂ)) = Complex.I / ((2 * a : ℝ) : ℂ) by push_cast; rfl,
      Complex.sub_re, Complex.div_ofReal_re, Complex.I_re, zero_div, sub_zero]
    norm_num
  refine ⟨hdiff, hre, fun heq ↦ ?_⟩
  rw [heq, sub_self, Complex.zero_re] at hre; norm_num at hre

/-- Pairing `φ* · B^(2,1)` equals the negative residual of the complex Ginzburg--Landau equation. -/
theorem brusselatorPair_order2Harmonic1 {n : ℕ} (d₁ d₂ : ℝ) {a : ℝ} (ha : a ≠ 0)
    (μbar inv_r_dr : ℝ → ℝ) (A : TauCeti.CoordinateSpace n → ℝ → ℂ)
    (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) :
    brusselatorPair (brusselatorPhiStar a)
        (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar) =
      -(deriv (fun s ↦ A xbar s) tbar) +
        brusselatorC1 d₁ d₂ a * brusselatorLaplacian A xbar tbar +
        (brusselatorC2 a * (μbar tbar : ℂ) - (inv_r_dr tbar : ℂ)) * A xbar tbar -
        brusselatorC3 a * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hpair_d : brusselatorPair (brusselatorPhiStar a)
      (fun j ↦ ((![d₁, d₂] j : ℝ) : ℂ) * brusselatorPhi a j) = brusselatorC1 d₁ d₂ a := by
    simp only [brusselatorPair_def, brusselatorPhiStar_def, brusselatorPhi_def, brusselatorC1_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; field_simp [haC]; ring_nf; rw [Complex.I_sq]; ring
  have hpair_phi := brusselatorPair_phiStar_phi ha
  have hpair_r := brusselatorPair_phiStar_reactionDir a
  simp only [brusselatorPair_def, brusselatorOrder2Harmonic1, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hpair_d hpair_phi hpair_r ⊢
  rw [brusselatorC2_def]; push_cast
  linear_combination -(deriv (fun s ↦ A xbar s) tbar + (inv_r_dr tbar : ℂ) * A xbar tbar) *
      hpair_phi +
    brusselatorLaplacian A xbar tbar * hpair_d +
    (((1 + (a : ℂ) ^ 2) * (μbar tbar : ℂ) * A xbar tbar -
      2 * brusselatorC3 a * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ))) * hpair_r

private lemma brusselatorNonlin2_harmonic_eq {n : ℕ} {a : ℝ} (ha : a ≠ 0) (C : ℝ)
    (μbar : ℝ → ℝ) (A : TauCeti.CoordinateSpace n → ℝ → ℂ)
    (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ)
    (j : Fin 2) :
    brusselatorNonlin2 a μbar (brusselatorPsi0 a A) (brusselatorPsi1 a C A) x t xbar tbar j =
      (bMode a 1 (((1 + a ^ 2 : ℝ) : ℂ) * (μbar tbar : ℂ) * A xbar tbar -
          2 * brusselatorC3 a * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ)) t +
        bMode a 2 (brusselatorOrder2Harm2Scalar a C (A xbar tbar)) t +
        bMode a 3 (brusselatorOrder2Harm3Scalar a (A xbar tbar)) t +
        brusselatorOrder2Harm0Scalar a C (A xbar tbar)) * (![1, -1] : Fin 2 → ℝ) j := by
  set z : ℂ := A xbar tbar
  set φ₁ : ℂ := brusselatorPhi a 1
  set v₀ : ℂ := brusselatorV a 0
  set v₁ : ℂ := brusselatorV a 1
  set w₀ : ℝ := brusselatorV0 a 0
  set w₁ : ℝ := brusselatorV0 a 1
  rw [brusselatorNonlin2_def, Pi.smul_apply, smul_eq_mul]; congr 1
  have hphi0 : brusselatorPhi a 0 = 1 := rfl
  have hψ00 : brusselatorPsi0 a A x t xbar tbar 0 = bMode a 1 z t := by
    rw [brusselatorPsi0_bMode, hphi0, mul_one]
  have hψ01 : brusselatorPsi0 a A x t xbar tbar 1 = bMode a 1 (z * φ₁) t :=
    brusselatorPsi0_bMode a A x t xbar tbar 1
  have hψ10 : brusselatorPsi1 a C A x t xbar tbar 0 =
      bMode a 2 (z ^ 2 * v₀) t + Complex.normSq z * w₀ + C * bMode a 1 z t := by
    rw [brusselatorPsi1_bMode, hψ00]
  have hψ11 : brusselatorPsi1 a C A x t xbar tbar 1 =
      bMode a 2 (z ^ 2 * v₁) t + Complex.normSq z * w₁ + C * bMode a 1 (z * φ₁) t := by
    rw [brusselatorPsi1_bMode, hψ01]
  rw [hψ00, hψ01, hψ10, hψ11]
  have hCpart : 2 * ((1 + a ^ 2) / a) * bMode a 1 z t * (C * bMode a 1 z t) +
      2 * a * (bMode a 1 z t * (C * bMode a 1 (z * φ₁) t) +
        C * bMode a 1 z t * bMode a 1 (z * φ₁) t) =
      bMode a 2 (brusselatorOrder2Harm2Scalar a C z) t + brusselatorOrder2Harm0Scalar a C z := by
    have hsc' : ((1 + a ^ 2) / a) * (bMode a 1 z t) ^ 2 +
        2 * a * bMode a 1 z t * bMode a 1 (z * φ₁) t =
        bMode a 2 (z ^ 2 * ((1 + Complex.I * (a : ℂ)) ^ 2 / (a : ℂ))) t +
          Complex.normSq z * (2 * (1 - a ^ 2) / a) := by
      simpa [brusselatorPhi_def, φ₁] using brusselatorNonlin1_psi0_scalar ha z t
    rw [show 2 * ((1 + a ^ 2) / a) * bMode a 1 z t * (C * bMode a 1 z t) +
        2 * a * (bMode a 1 z t * (C * bMode a 1 (z * φ₁) t) +
          C * bMode a 1 z t * bMode a 1 (z * φ₁) t) =
      (2 * C) * (((1 + a ^ 2) / a) * (bMode a 1 z t) ^ 2 +
        2 * a * bMode a 1 z t * bMode a 1 (z * φ₁) t) by ring,
      hsc', mul_add, ← bMode_real_mul]
    simp only [brusselatorOrder2Harm2Scalar, brusselatorOrder2Harm0Scalar]; push_cast; ring_nf
  have h12 (u : ℂ) : bMode a 1 z t * bMode a 2 (z ^ 2 * u) t =
      bMode a 3 (z ^ 3 * u) t + bMode a 1 (z * (Complex.normSq z : ℂ) * u) t := by
    rw [mul_comm, bMode_mul, show (2 : ℤ) + 1 = 3 from rfl, show (2 : ℤ) - 1 = 1 from rfl,
      show z ^ 2 * u * z = z ^ 3 * u by ring,
      show z ^ 2 * u * starRingEnd ℂ z = z * (z * starRingEnd ℂ z) * u by ring, Complex.mul_conj]
  have h12φ (u : ℂ) : bMode a 2 (z ^ 2 * u) t * bMode a 1 (z * φ₁) t =
      bMode a 3 (z ^ 3 * (u * φ₁)) t +
        bMode a 1 (z * (Complex.normSq z : ℂ) * (u * starRingEnd ℂ φ₁)) t := by
    rw [bMode_mul, show (2 : ℤ) + 1 = 3 from rfl, show (2 : ℤ) - 1 = 1 from rfl, map_mul,
      show z ^ 2 * u * (z * φ₁) = z ^ 3 * (u * φ₁) by ring,
      show z ^ 2 * u * (starRingEnd ℂ z * starRingEnd ℂ φ₁) =
        z * (z * starRingEnd ℂ z) * (u * starRingEnd ℂ φ₁) by ring, Complex.mul_conj]
  have hcube : (bMode a 1 z t) ^ 2 * bMode a 1 (z * φ₁) t =
      bMode a 3 (z ^ 3 * φ₁) t +
        bMode a 1 (z * (Complex.normSq z : ℂ) * (2 * φ₁ + starRingEnd ℂ φ₁)) t := by
    rw [sq, bMode_mul, show (1 : ℤ) + 1 = 2 from rfl, sub_self, bMode_zero_freq, Complex.mul_conj,
      Complex.ofReal_re, add_mul,
      show bMode a 2 (z * z) t = bMode a 2 (z ^ 2 * 1) t by rw [sq, mul_one], h12φ 1, one_mul,
      one_mul, show 2 * Complex.normSq z * bMode a 1 (z * φ₁) t =
        bMode a 1 (z * (Complex.normSq z : ℂ) * (2 * φ₁)) t by
          rw [← bMode_real_mul]; congr 1; push_cast; ring,
      add_assoc, ← bMode_add]
    congr 2; ring
  have hlin0 (c : ℝ) : c * Complex.normSq z * bMode a 1 z t =
      bMode a 1 (z * (Complex.normSq z : ℂ) * (c : ℂ)) t := by
    rw [← bMode_real_mul]; congr 1; push_cast; ring
  have hlin1 (c : ℝ) : c * Complex.normSq z * bMode a 1 (z * φ₁) t =
      bMode a 1 (z * (Complex.normSq z : ℂ) * ((c : ℂ) * φ₁)) t := by
    rw [← bMode_real_mul]; congr 1; push_cast; ring
  have hsplit :
      (1 + a ^ 2) * μbar tbar * bMode a 1 z t +
        2 * ((1 + a ^ 2) / a) * bMode a 1 z t *
          (bMode a 2 (z ^ 2 * v₀) t + Complex.normSq z * w₀ + C * bMode a 1 z t) +
        2 * a * (bMode a 1 z t *
            (bMode a 2 (z ^ 2 * v₁) t + Complex.normSq z * w₁ + C * bMode a 1 (z * φ₁) t) +
          (bMode a 2 (z ^ 2 * v₀) t + Complex.normSq z * w₀ + C * bMode a 1 z t) *
            bMode a 1 (z * φ₁) t) +
        (bMode a 1 z t) ^ 2 * bMode a 1 (z * φ₁) t =
      (1 + a ^ 2) * μbar tbar * bMode a 1 z t +
        2 * ((1 + a ^ 2) / a) * (bMode a 1 z t * bMode a 2 (z ^ 2 * v₀) t) +
        (2 * ((1 + a ^ 2) / a) * w₀) * Complex.normSq z * bMode a 1 z t +
        2 * a * (bMode a 1 z t * bMode a 2 (z ^ 2 * v₁) t) +
        (2 * a * w₁) * Complex.normSq z * bMode a 1 z t +
        2 * a * (bMode a 2 (z ^ 2 * v₀) t * bMode a 1 (z * φ₁) t) +
        (2 * a * w₀) * Complex.normSq z * bMode a 1 (z * φ₁) t +
        (bMode a 1 z t) ^ 2 * bMode a 1 (z * φ₁) t +
        (2 * ((1 + a ^ 2) / a) * bMode a 1 z t * (C * bMode a 1 z t) +
          2 * a * (bMode a 1 z t * (C * bMode a 1 (z * φ₁) t) +
            C * bMode a 1 z t * bMode a 1 (z * φ₁) t)) := by ring
  rw [hsplit, hCpart, h12 v₀, h12 v₁, h12φ v₀, hcube, hlin0, hlin0, hlin1]
  have h1comb :
      (1 + a ^ 2) * μbar tbar * bMode a 1 z t +
        2 * ((1 + a ^ 2) / a) * bMode a 1 (z * (Complex.normSq z : ℂ) * v₀) t +
        bMode a 1 (z * (Complex.normSq z : ℂ) * ((2 * ((1 + a ^ 2) / a) * w₀ : ℝ) : ℂ)) t +
        2 * a * bMode a 1 (z * (Complex.normSq z : ℂ) * v₁) t +
        bMode a 1 (z * (Complex.normSq z : ℂ) * ((2 * a * w₁ : ℝ) : ℂ)) t +
        2 * a * bMode a 1 (z * (Complex.normSq z : ℂ) * (v₀ * starRingEnd ℂ φ₁)) t +
        bMode a 1 (z * (Complex.normSq z : ℂ) * (((2 * a * w₀ : ℝ) : ℂ) * φ₁)) t +
        bMode a 1 (z * (Complex.normSq z : ℂ) * (2 * φ₁ + starRingEnd ℂ φ₁)) t =
      bMode a 1 (((1 + a ^ 2 : ℝ) : ℂ) * (μbar tbar : ℂ) * z -
        2 * brusselatorC3 a * z * (Complex.normSq z : ℂ)) t := by
    rw [← bMode_real_mul, ← bMode_real_mul, ← bMode_real_mul, ← bMode_real_mul,
      ← bMode_add, ← bMode_add, ← bMode_add, ← bMode_add, ← bMode_add, ← bMode_add, ← bMode_add]
    congr 1
    have hc3 := brusselator_cubic_coeff_eq ha
    push_cast at hc3 ⊢
    linear_combination z * (Complex.normSq z : ℂ) * hc3
  have h3comb :
      2 * ((1 + a ^ 2) / a) * bMode a 3 (z ^ 3 * v₀) t +
        2 * a * bMode a 3 (z ^ 3 * v₁) t +
        2 * a * bMode a 3 (z ^ 3 * (v₀ * φ₁)) t +
        bMode a 3 (z ^ 3 * φ₁) t =
      bMode a 3 (brusselatorOrder2Harm3Scalar a z) t := by
    rw [← bMode_real_mul, ← bMode_real_mul, ← bMode_real_mul,
      ← bMode_add, ← bMode_add, ← bMode_add]
    congr 1; simp only [brusselatorOrder2Harm3Scalar, v₀, v₁, φ₁]; push_cast; ring
  linarith [h1comb, h3comb]

private lemma brusselator_matchingRHS_order2_eq {n : ℕ} (d₁ d₂ : ℝ) {a : ℝ} (ha : a ≠ 0) (C : ℝ)
    (μbar inv_r_dr : ℝ → ℝ) {A : TauCeti.CoordinateSpace n → ℝ → ℂ}
    (hAx : ∀ tbar, ContDiff ℝ 2 (fun y ↦ A y tbar))
    (hAt : ∀ xbar, ContDiff ℝ 1 (fun s ↦ A xbar s))
    {ψ nonlinTerm : ℕ → TwoScaleField n n 2}
    (hψ0 : ψ 0 = brusselatorPsi0 a A) (hψ1 : ψ 1 = brusselatorPsi1 a C A)
    (hN2 : nonlinTerm 2 = brusselatorNonlin2 a μbar (brusselatorPsi0 a A) (brusselatorPsi1 a C A))
    (x : TauCeti.CoordinateSpace n) (t : ℝ) (xbar : TauCeti.CoordinateSpace n) (tbar : ℝ)
    (j : Fin 2) :
    matchingRHS (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 2
        x t xbar tbar j =
      bMode a 1 (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar j) t +
        bMode a 2 (brusselatorOrder2Harm2Scalar a C (A xbar tbar) * (![1, -1] : Fin 2 → ℂ) j) t +
        bMode a 3 (brusselatorOrder2Harm3Scalar a (A xbar tbar) * (![1, -1] : Fin 2 → ℂ) j) t +
        brusselatorOrder2Harm0Scalar a C (A xbar tbar) * (![1, -1] : Fin 2 → ℝ) j := by
  rw [matchingRHS_beta _ _ (by omega), show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, hψ0, hψ1, hN2]
  have hL1 : multiScaleDiffOp (diagLaplacianOp n ![d₁, d₂]) le_rfl 1
      (fun y yb ↦ brusselatorPsi1 a C A y t yb tbar) x xbar = 0 := by
    have hfun : (fun y yb ↦ brusselatorPsi1 a C A y t yb tbar) =
        fun _ yb ↦ brusselatorPsi1 a C A x t yb tbar := funext fun _ ↦ funext fun _ ↦ rfl
    rw [hfun, multiScaleDiffOp_diagLaplacianOp]; simp
  have hL2 : multiScaleDiffOp (diagLaplacianOp n ![d₁, d₂]) le_rfl 2
      (fun y yb ↦ brusselatorPsi0 a A y t yb tbar) x xbar j =
      bMode a 1 (((![d₁, d₂] j : ℝ) : ℂ) * brusselatorLaplacian A xbar tbar *
        brusselatorPhi a j) t := by
    have hfun : (fun y yb ↦ brusselatorPsi0 a A y t yb tbar) =
        fun _ yb ↦ brusselatorPsi0 a A x t yb tbar := funext fun _ ↦ funext fun _ ↦ rfl
    rw [hfun, multiScaleDiffOp_diagLaplacianOp]
    simp only [↓reduceIte, diagLaplacianOp_apply]
    let T : ℂ →L[ℝ] ℝ := (bModeCLM a 1 t).comp
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (brusselatorPhi a j)).restrictScalars ℝ)
    have hT (z : ℂ) : T z = bMode a 1 (z * brusselatorPhi a j) t := by simp [T, bModeCLM_apply]
    have hderiv (i : Fin n) :
        multiIndexDeriv (Pi.single i 2) (fun y ↦ brusselatorPsi0 a A x t y tbar j) xbar =
          T (multiIndexDeriv (Pi.single i 2) (fun y ↦ A y tbar) xbar) := by
      have hf : (fun y ↦ brusselatorPsi0 a A x t y tbar j) = T ∘ (fun y ↦ A y tbar) :=
        funext fun y ↦ (hT (A y tbar)).symm
      rw [hf]
      exact multiIndexDeriv_comp_left T (Pi.single i 2)
        (by simpa [MultiIndex.degree_single] using hAx tbar) xbar
    simp_rw [hderiv, ← map_sum]
    rw [← brusselatorLaplacian_def, hT, ← bMode_real_mul]; congr 1; ring
  have hdt : deriv (fun s ↦ brusselatorPsi0 a A x t xbar s) tbar j =
      bMode a 1 (deriv (fun s ↦ A xbar s) tbar * brusselatorPhi a j) t := by
    have hpi : HasDerivAt (fun s ↦ brusselatorPsi0 a A x t xbar s)
        (fun i ↦ bMode a 1 (deriv (fun s ↦ A xbar s) tbar * brusselatorPhi a i) t) tbar := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      let Ti : ℂ →L[ℝ] ℝ := (bModeCLM a 1 t).comp
        (((ContinuousLinearMap.id ℂ ℂ).smulRight (brusselatorPhi a i)).restrictScalars ℝ)
      have hTi (z : ℂ) : Ti z = bMode a 1 (z * brusselatorPhi a i) t := by simp [Ti, bModeCLM_apply]
      have hfn : (fun s ↦ brusselatorPsi0 a A x t xbar s i) = Ti ∘ (fun s ↦ A xbar s) :=
        funext fun s ↦ (hTi (A xbar s)).symm
      rw [hfn]
      simpa [hTi] using Ti.hasFDerivAt.comp_hasDerivAt tbar
        ((hAt xbar).differentiable one_ne_zero tbar).hasDerivAt
    exact congrFun hpi.deriv j
  rw [hL1, zero_add, Pi.add_apply, Pi.add_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hdt, hL2, brusselatorNonlin2_harmonic_eq ha C μbar A x t xbar tbar j,
    brusselatorPsi0_bMode]
  have hrm (k : ℤ) (z : ℂ) : bMode a k z t * (![1, -1] : Fin 2 → ℝ) j =
      bMode a k (z * (![1, -1] : Fin 2 → ℂ) j) t := by
    fin_cases j
    · simp [bMode]
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg,
        mul_one, bMode_neg]
  rw [add_mul, add_mul, add_mul, hrm 1, hrm 2, hrm 3]
  have h1sum :
      -(bMode a 1 (deriv (fun s ↦ A xbar s) tbar * brusselatorPhi a j) t +
          inv_r_dr tbar * bMode a 1 (A xbar tbar * brusselatorPhi a j) t) +
        bMode a 1 (((![d₁, d₂] j : ℝ) : ℂ) * brusselatorLaplacian A xbar tbar *
          brusselatorPhi a j) t +
        bMode a 1 ((((1 + a ^ 2 : ℝ) : ℂ) * (μbar tbar : ℂ) * A xbar tbar -
          2 * brusselatorC3 a * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ)) *
          (![1, -1] : Fin 2 → ℂ) j) t =
      bMode a 1 (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar j) t := by
    rw [← bMode_real_mul, ← bMode_add, ← bMode_neg, ← bMode_add, ← bMode_add]
    congr 1; simp only [brusselatorOrder2Harmonic1]; ring
  linarith [h1sum]

private noncomputable def brusselatorHarmonicInv (a : ℝ) (k : ℤ) (b : Fin 2 → ℂ) : Fin 2 → ℂ :=
  let det : ℂ := (a : ℂ) ^ 2 * (1 - (k : ℂ) ^ 2)
  ![((Complex.I * (k : ℂ) * (a : ℂ) + (a : ℂ) ^ 2) * b 0 + (a : ℂ) ^ 2 * b 1) / det,
    (-(1 + (a : ℂ) ^ 2) * b 0 + (Complex.I * (k : ℂ) * (a : ℂ) - (a : ℂ) ^ 2) * b 1) / det]

private lemma brusselatorHarmonicInv_spec {a : ℝ} (ha : a ≠ 0) {k : ℤ} (hk1 : k ≠ 1)
    (hkm1 : k ≠ -1) (b : Fin 2 → ℂ) :
    (Complex.I * (k : ℂ) * (a : ℂ)) • brusselatorHarmonicInv a k b -
        ((brusselatorConstMat a).map Complex.ofReal).mulVec (brusselatorHarmonicInv a k b) = b := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hkC : 1 - (k : ℂ) ^ 2 ≠ 0 := by
    rw [show 1 - (k : ℂ) ^ 2 = (1 - (k : ℂ)) * (1 + (k : ℂ)) by ring]
    exact mul_ne_zero (fun h ↦ hk1 (by exact_mod_cast (sub_eq_zero.mp h).symm))
      (fun h ↦ hkm1 (by exact_mod_cast (eq_neg_of_add_eq_zero_right h)))
  have hdet : (a : ℂ) ^ 2 * (1 - (k : ℂ) ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 haC) hkC
  ext j; fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, brusselatorHarmonicInv,
      brusselatorConstMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    · push_cast; field_simp [hdet]; ring_nf; rw [Complex.I_sq]; ring

private noncomputable def brusselatorHarmonic1Inv (a : ℝ) (b : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![0, -b 0 / (a : ℂ) ^ 2]

private lemma brusselatorHarmonic1Inv_spec {a : ℝ} (ha : a ≠ 0) {b : Fin 2 → ℂ}
    (horth : brusselatorPair (brusselatorPhiStar a) b = 0) :
    (Complex.I * (1 : ℂ) * (a : ℂ)) • brusselatorHarmonic1Inv a b -
        ((brusselatorConstMat a).map Complex.ofReal).mulVec (brusselatorHarmonic1Inv a b) = b := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp only [brusselatorPair_def, brusselatorPhiStar_def, Matrix.cons_val_zero,
    Matrix.cons_val_one] at horth
  ext j; fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, brusselatorHarmonic1Inv,
      brusselatorConstMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · push_cast; field_simp [haC]; ring
  · have hb1 : Complex.I * (a : ℂ) * b 1 = (1 - Complex.I * (a : ℂ)) * b 0 := by
      linear_combination -2 * horth
    push_cast
    rw [show (Complex.I * 1 * (a : ℂ)) * (-b 0 / (a : ℂ) ^ 2) -
        (-(1 + (a : ℂ) ^ 2) * 0 + -(a : ℂ) ^ 2 * (-b 0 / (a : ℂ) ^ 2)) =
        (-1 - Complex.I / (a : ℂ)) * b 0 by field_simp [haC]; ring]
    exact mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero haC)
      (by rw [hb1]; field_simp [haC]; ring_nf; rw [Complex.I_sq]; ring)

/-- For `0 < a` and smooth `A` (`C²` in `x̄`, `C¹` in `t̄`), the following four conditions are
equivalent:
1. Integral Fredholm solvability over `[0, 2π / a]` for `B^(2)`,
2. Harmonic solvability `φ* · B^(2,1) = 0`,
3. Existence at every `(x̄, t̄)` of a `2π / a`-periodic `C¹` solution `w : ℝ → ℝ²` of
   `(∂_t - M) w(t) = B^(2)(t, x̄, t̄)`,
4. The complex Ginzburg--Landau modulation equation `IsComplexGLModulation d₁ d₂ a μbar inv_r_dr A`.
-/
theorem thm_modulation_equations_b {n : ℕ} (d₁ d₂ : ℝ) {a : ℝ} (ha : 0 < a) (C : ℝ)
    (μbar inv_r_dr : ℝ → ℝ) {A : TauCeti.CoordinateSpace n → ℝ → ℂ}
    (hAx : ∀ tbar, ContDiff ℝ 2 (fun y ↦ A y tbar))
    (hAt : ∀ xbar, ContDiff ℝ 1 (fun s ↦ A xbar s))
    {ψ nonlinTerm : ℕ → TwoScaleField n n 2}
    (hψ0 : ψ 0 = brusselatorPsi0 a A) (hψ1 : ψ 1 = brusselatorPsi1 a C A)
    (hN2 : nonlinTerm 2 = brusselatorNonlin2 a μbar (brusselatorPsi0 a A) (brusselatorPsi1 a C A)) :
    let B2 := matchingRHS (diagLaplacianOp n ![d₁, d₂]) le_rfl 2
    ((∀ x xbar tbar,
        ∫ t in (0 : ℝ)..(2 * Real.pi / a),
          brusselatorPair (brusselatorPhiStar a) (fun j ↦ (B2 (inv_r_dr tbar) ψ nonlinTerm 2
            x t xbar tbar j : ℂ)) * Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) = 0) ↔
      (∀ xbar tbar,
        brusselatorPair (brusselatorPhiStar a)
          (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar) = 0)) ∧
    ((∀ xbar tbar,
        brusselatorPair (brusselatorPhiStar a)
          (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar) = 0) ↔
      IsComplexGLModulation d₁ d₂ a μbar inv_r_dr A) ∧
    ((∀ x xbar tbar, ∃ w : ℝ → Fin 2 → ℝ,
        ContDiff ℝ 1 w ∧ Function.Periodic w (2 * Real.pi / a) ∧
        ∀ t, deriv (fun τ ↦ w τ) t - (brusselatorConstMat a).mulVec (w t) =
          B2 (inv_r_dr tbar) ψ nonlinTerm 2 x t xbar tbar) ↔
      IsComplexGLModulation d₁ d₂ a μbar inv_r_dr A) := by
  intro B2
  have ha0 : a ≠ 0 := ha.ne'
  have hint_eq (x xbar : TauCeti.CoordinateSpace n) (tbar : ℝ) :
      ∫ t in (0 : ℝ)..(2 * Real.pi / a),
        brusselatorPair (brusselatorPhiStar a)
          (fun j ↦ (B2 (inv_r_dr tbar) ψ nonlinTerm 2 x t xbar tbar j : ℂ)) *
          Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) =
        ((2 * Real.pi / a : ℝ) : ℂ) *
          brusselatorPair (brusselatorPhiStar a)
            (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar) := by
    let p1 := brusselatorPair (brusselatorPhiStar a)
      (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar)
    let p2 := brusselatorPair (brusselatorPhiStar a)
      (fun j ↦ brusselatorOrder2Harm2Scalar a C (A xbar tbar) * (![1, -1] : Fin 2 → ℂ) j)
    let p3 := brusselatorPair (brusselatorPhiStar a)
      (fun j ↦ brusselatorOrder2Harm3Scalar a (A xbar tbar) * (![1, -1] : Fin 2 → ℂ) j)
    let p0 := brusselatorPair (brusselatorPhiStar a)
      (fun j ↦ (brusselatorOrder2Harm0Scalar a C (A xbar tbar) : ℂ) * (![1, -1] : Fin 2 → ℂ) j)
    let pm1 := brusselatorPair (brusselatorPhiStar a)
      (fun j ↦ starRingEnd ℂ (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar j))
    let pm2 := brusselatorPair (brusselatorPhiStar a)
      (fun j ↦ starRingEnd ℂ
        (brusselatorOrder2Harm2Scalar a C (A xbar tbar) * (![1, -1] : Fin 2 → ℂ) j))
    let pm3 := brusselatorPair (brusselatorPhiStar a)
      (fun j ↦ starRingEnd ℂ
        (brusselatorOrder2Harm3Scalar a (A xbar tbar) * (![1, -1] : Fin 2 → ℂ) j))
    let c : ℤ → ℂ := fun k ↦
      if k = 1 then p1 else if k = -1 then pm1 else if k = 2 then p2 else if k = -2 then pm2
      else if k = 3 then p3 else if k = -3 then pm3 else if k = 0 then p0 else 0
    have hsum (t : ℝ) :
        brusselatorPair (brusselatorPhiStar a)
          (fun j ↦ (B2 (inv_r_dr tbar) ψ nonlinTerm 2 x t xbar tbar j : ℂ)) =
        ∑ k ∈ ({1, -1, 2, -2, 3, -3, 0} : Finset ℤ),
          c k * Complex.exp (Complex.I * ((k : ℂ) * (a : ℂ) * (t : ℂ))) := by
      have hB0 := brusselator_matchingRHS_order2_eq d₁ d₂ ha0 C μbar inv_r_dr hAx hAt
        hψ0 hψ1 hN2 x t xbar tbar 0
      have hB1 := brusselator_matchingRHS_order2_eq d₁ d₂ ha0 C μbar inv_r_dr hAx hAt
        hψ0 hψ1 hN2 x t xbar tbar 1
      change brusselatorPhiStar a 0 *
          (matchingRHS (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 2
            x t xbar tbar 0 : ℂ) +
        brusselatorPhiStar a 1 *
          (matchingRHS (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 2
            x t xbar tbar 1 : ℂ) = _
      rw [hB0, hB1]
      simp only [Complex.ofReal_add, bMode_ofReal, Complex.ofReal_mul, c, Finset.sum_insert,
        Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg, Int.reduceEq, not_false_eq_true,
        or_self, Finset.sum_singleton, ↓reduceIte, Int.cast_zero, zero_mul, mul_zero,
        Complex.exp_zero, mul_one]
      dsimp only [p1, pm1, p2, pm2, p3, pm3, p0]
      simp only [brusselatorPair_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_one, Complex.ofReal_neg]
      ring
    simp_rw [hsum]
    simpa [c, p1] using
      brusselator_integral_fourier_sum ha0 ({1, -1, 2, -2, 3, -3, 0} : Finset ℤ) c
  have h12 :
      (∀ x xbar tbar,
        ∫ t in (0 : ℝ)..(2 * Real.pi / a),
          brusselatorPair (brusselatorPhiStar a) (fun j ↦ (B2 (inv_r_dr tbar) ψ nonlinTerm 2
            x t xbar tbar j : ℂ)) * Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) = 0) ↔
      (∀ xbar tbar,
        brusselatorPair (brusselatorPhiStar a)
          (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar) = 0) := by
    have hper_ne : ((2 * Real.pi / a : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos (mul_pos two_pos Real.pi_pos) ha).ne'
    simp_rw [hint_eq, mul_eq_zero, or_iff_right hper_ne]
    exact ⟨fun h xbar tbar ↦ h 0 xbar tbar, fun h _ xbar tbar ↦ h xbar tbar⟩
  have h24 :
      (∀ xbar tbar,
        brusselatorPair (brusselatorPhiStar a)
          (brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar) = 0) ↔
      IsComplexGLModulation d₁ d₂ a μbar inv_r_dr A := by
    simp_rw [brusselatorPair_order2Harmonic1 d₁ d₂ ha0, isComplexGLModulation_iff]
    exact ⟨fun h ↦ ⟨hAx, hAt, fun xbar tbar ↦ by linear_combination -(h xbar tbar)⟩,
      fun h xbar tbar ↦ by rw [h.2.2 xbar tbar]; ring⟩
  refine ⟨h12, h24, ⟨?_, ?_⟩⟩
  · intro hex
    refine h24.mp (h12.mp fun x xbar tbar ↦ ?_)
    obtain ⟨w, hw, hper, hode⟩ := hex x xbar tbar
    have hcomp (t : ℝ) (j : Fin 2) :
        B2 (inv_r_dr tbar) ψ nonlinTerm 2 x t xbar tbar j =
          deriv (fun τ ↦ w τ j) t - (brusselatorConstMat a).mulVec (w t) j := by
      have hderiv_j : deriv (fun τ ↦ w τ) t j = deriv (fun τ ↦ w τ j) t :=
        congrFun (hasDerivAt_pi.mpr fun i ↦
          ((contDiff_pi.mp hw i).differentiable one_ne_zero t).hasDerivAt).deriv j
      rw [← hode t, Pi.sub_apply, hderiv_j]
    simp_rw [hcomp]
    exact brusselator_fredholm_orthog ha hw (by simpa using hper 0)
  · intro hGL x xbar tbar
    have horth := h24.mpr hGL xbar tbar
    let b1 := brusselatorOrder2Harmonic1 d₁ d₂ a μbar inv_r_dr A xbar tbar
    let b2 : Fin 2 → ℂ := fun j ↦
      brusselatorOrder2Harm2Scalar a C (A xbar tbar) * (![1, -1] : Fin 2 → ℂ) j
    let b3 : Fin 2 → ℂ := fun j ↦
      brusselatorOrder2Harm3Scalar a (A xbar tbar) * (![1, -1] : Fin 2 → ℂ) j
    let u1 := brusselatorHarmonic1Inv a b1
    let u2 := brusselatorHarmonicInv a 2 b2
    let u3 := brusselatorHarmonicInv a 3 b3
    let u0 : Fin 2 → ℝ := (2 * C * Complex.normSq (A xbar tbar)) • brusselatorV0 a
    let w : ℝ → Fin 2 → ℝ := fun t j ↦
      bMode a 1 (u1 j) t + bMode a 2 (u2 j) t + bMode a 3 (u3 j) t + u0 j
    refine ⟨w, contDiff_pi.mpr fun j ↦ (((contDiff_bMode a 1 (u1 j) 1).add
        (contDiff_bMode a 2 (u2 j) 1)).add (contDiff_bMode a 3 (u3 j) 1)).add contDiff_const,
      fun t ↦ funext fun j ↦ by
        simp only [w, bMode_periodic ha0 1, bMode_periodic ha0 2, bMode_periodic ha0 3],
      fun t ↦ ?_⟩
    have hdw : HasDerivAt w (fun j ↦
        bMode a 1 (Complex.I * ((1 : ℤ) : ℂ) * (a : ℂ) * u1 j) t +
        bMode a 2 (Complex.I * ((2 : ℤ) : ℂ) * (a : ℂ) * u2 j) t +
        bMode a 3 (Complex.I * ((3 : ℤ) : ℂ) * (a : ℂ) * u3 j) t) t :=
      hasDerivAt_pi.mpr fun j ↦ (((hasDerivAt_bMode a 1 (u1 j) t).fun_add
        (hasDerivAt_bMode a 2 (u2 j) t)).fun_add
        (hasDerivAt_bMode a 3 (u3 j) t)).fun_add (hasDerivAt_const t (u0 j)) |>.congr_deriv
          (by simp)
    rw [hdw.deriv]
    have hMw : (brusselatorConstMat a).mulVec (w t) =
        (fun j ↦ bMode a 1 (((brusselatorConstMat a).map Complex.ofReal).mulVec u1 j) t) +
        (fun j ↦ bMode a 2 (((brusselatorConstMat a).map Complex.ofReal).mulVec u2 j) t) +
        (fun j ↦ bMode a 3 (((brusselatorConstMat a).map Complex.ofReal).mulVec u3 j) t) +
        (brusselatorConstMat a).mulVec u0 := by
      have hw_split : w t =
          (fun j ↦ bMode a 1 (u1 j) t) + (fun j ↦ bMode a 2 (u2 j) t) +
          (fun j ↦ bMode a 3 (u3 j) t) + u0 := rfl
      rw [hw_split, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
      ext j; simp only [Pi.add_apply, brusselatorConstMat_mulVec_bMode]
    have hu1 := brusselatorHarmonic1Inv_spec ha0 horth
    have hu2 := brusselatorHarmonicInv_spec ha0 (by decide : (2 : ℤ) ≠ 1) (by decide) b2
    have hu3 := brusselatorHarmonicInv_spec ha0 (by decide : (3 : ℤ) ≠ 1) (by decide) b3
    have hu0 : -((brusselatorConstMat a).mulVec u0) =
        brusselatorOrder2Harm0Scalar a C (A xbar tbar) • (![1, -1] : Fin 2 → ℝ) := by
      dsimp only [u0]
      rw [Matrix.mulVec_smul, ← smul_neg, brusselatorV0_linear_eqn ha0, smul_smul]
      congr 1
    ext j
    rw [Pi.sub_apply, hMw, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    dsimp only [B2]
    rw [brusselator_matchingRHS_order2_eq d₁ d₂ ha0 C μbar inv_r_dr hAx hAt hψ0 hψ1 hN2 x t xbar
      tbar j]
    have h1j := congrFun hu1 j; have h2j := congrFun hu2 j
    have h3j := congrFun hu3 j; have h0j := congrFun hu0 j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Int.cast_one,
      Int.cast_ofNat] at h1j h2j h3j h0j ⊢
    have hrearr :
        bMode a 1 (Complex.I * 1 * (a : ℂ) * u1 j) t +
          bMode a 2 (Complex.I * 2 * (a : ℂ) * u2 j) t +
          bMode a 3 (Complex.I * 3 * (a : ℂ) * u3 j) t -
          (bMode a 1 (((brusselatorConstMat a).map Complex.ofReal).mulVec u1 j) t +
            bMode a 2 (((brusselatorConstMat a).map Complex.ofReal).mulVec u2 j) t +
            bMode a 3 (((brusselatorConstMat a).map Complex.ofReal).mulVec u3 j) t +
            (brusselatorConstMat a).mulVec u0 j) =
        bMode a 1 (Complex.I * 1 * (a : ℂ) * u1 j -
            ((brusselatorConstMat a).map Complex.ofReal).mulVec u1 j) t +
          bMode a 2 (Complex.I * 2 * (a : ℂ) * u2 j -
            ((brusselatorConstMat a).map Complex.ofReal).mulVec u2 j) t +
          bMode a 3 (Complex.I * 3 * (a : ℂ) * u3 j -
            ((brusselatorConstMat a).map Complex.ofReal).mulVec u3 j) t +
          (-(brusselatorConstMat a).mulVec u0 j) := by
      rw [bMode_sub, bMode_sub, bMode_sub]; ring
    rw [hrearr, h1j, h2j, h3j, h0j]

end Order2AndTheorem54

section ChartsSpectralGapAndWitness

/-- Chart `K₁` (`μ̄ = -1`, `β = 2`) specialization of `IsComplexGLModulation`. -/
theorem complexGL_chartK1 {n : ℕ} (d₁ d₂ a : ℝ) {r₀ ε₀ : ℝ} (hr₀ : 0 < r₀)
    {A₁ : TauCeti.CoordinateSpace n → ℝ → ℂ}
    (hGL : IsComplexGLModulation d₁ d₂ a (fun _ ↦ -1)
      (fun t₁ ↦ (r1Sol 2 r₀ ε₀ t₁)⁻¹ * deriv (r1Sol 2 r₀ ε₀) t₁) A₁)
    (x₁ : TauCeti.CoordinateSpace n) {t₁ : ℝ} (hpos : 0 < 2 - 4 * ε₀ * t₁) :
    deriv (fun s ↦ A₁ x₁ s) t₁ =
      brusselatorC1 d₁ d₂ a * brusselatorLaplacian A₁ x₁ t₁ +
        (-brusselatorC2 a + ((eps1Sol 2 ε₀ t₁ / 2 : ℝ) : ℂ)) * A₁ x₁ t₁ -
        brusselatorC3 a * A₁ x₁ t₁ * (Complex.normSq (A₁ x₁ t₁) : ℂ) := by
  have hpos' : 0 < 2 - (2 + (2 : ℕ) : ℝ) * ε₀ * t₁ := by push_cast; linarith
  have hne : r1Sol 2 r₀ ε₀ t₁ ≠ 0 := (r1Sol_pos 2 hr₀ hpos').ne'
  have hcoef : (r1Sol 2 r₀ ε₀ t₁)⁻¹ * deriv (r1Sol 2 r₀ ε₀) t₁ = -(eps1Sol 2 ε₀ t₁ / 2) := by
    rw [(hasDerivAt_r1Sol 2 r₀ ε₀ t₁ hpos').deriv]; field_simp [hne]
  have h := hGL.2.2 x₁ t₁; dsimp only at h; rw [h, hcoef]; push_cast; ring

/-- Chart `K₂` (`ṙ₂ = 0`, `μ₂ = mu2Sol μ₀`) specialization of `IsComplexGLModulation`. -/
theorem complexGL_chartK2 {n : ℕ} (d₁ d₂ a μ₀ : ℝ) (A₂ : TauCeti.CoordinateSpace n → ℝ → ℂ) :
    IsComplexGLModulation d₁ d₂ a (mu2Sol μ₀) (fun _ ↦ 0) A₂ ↔
      (∀ t₂, ContDiff ℝ 2 (fun x₂ ↦ A₂ x₂ t₂)) ∧
        (∀ x₂, ContDiff ℝ 1 (fun t₂ ↦ A₂ x₂ t₂)) ∧
        ∀ x₂ t₂, deriv (fun s ↦ A₂ x₂ s) t₂ =
          brusselatorC1 d₁ d₂ a * brusselatorLaplacian A₂ x₂ t₂ +
            brusselatorC2 a * (mu2Sol μ₀ t₂ : ℂ) * A₂ x₂ t₂ -
            brusselatorC3 a * A₂ x₂ t₂ * (Complex.normSq (A₂ x₂ t₂) : ℂ) := by
  simp [IsComplexGLModulation]

/-- Chart `K₃` (`μ̄ = 1`, `β = 2`) specialization of `IsComplexGLModulation`. -/
theorem complexGL_chartK3 {n : ℕ} (d₁ d₂ a : ℝ) {r₀ ε₀ : ℝ} (hr₀ : 0 < r₀)
    {A₃ : TauCeti.CoordinateSpace n → ℝ → ℂ}
    (hGL : IsComplexGLModulation d₁ d₂ a (fun _ ↦ 1)
      (fun t₃ ↦ (r3Sol 2 r₀ ε₀ t₃)⁻¹ * deriv (r3Sol 2 r₀ ε₀) t₃) A₃)
    (x₃ : TauCeti.CoordinateSpace n) {t₃ : ℝ} (hpos : 0 < 2 + 4 * ε₀ * t₃) :
    deriv (fun s ↦ A₃ x₃ s) t₃ =
      brusselatorC1 d₁ d₂ a * brusselatorLaplacian A₃ x₃ t₃ +
        (brusselatorC2 a - ((eps3Sol 2 ε₀ t₃ / 2 : ℝ) : ℂ)) * A₃ x₃ t₃ -
        brusselatorC3 a * A₃ x₃ t₃ * (Complex.normSq (A₃ x₃ t₃) : ℂ) := by
  have hpos' : 0 < 2 + (2 + (2 : ℕ) : ℝ) * ε₀ * t₃ := by push_cast; linarith
  have hne : r3Sol 2 r₀ ε₀ t₃ ≠ 0 := (r3Sol_pos 2 hr₀ hpos').ne'
  have hcoef : (r3Sol 2 r₀ ε₀ t₃)⁻¹ * deriv (r3Sol 2 r₀ ε₀) t₃ = eps3Sol 2 ε₀ t₃ / 2 := by
    rw [(hasDerivAt_r3Sol 2 r₀ ε₀ t₃ hpos').deriv]; field_simp [hne]
  have h := hGL.2.2 x₃ t₃; dsimp only at h; rw [h, hcoef]; push_cast; ring

/-- Linearized chart-`K₁` dispersion relation `λ_{A₁}(ξ) = -c₁ ‖ξ‖^2 - c₂` along the trivial
branch `{A₁ = 0, ε₁ = 0}`. -/
noncomputable def brusselatorChartK1Dispersion {n : ℕ} (d₁ d₂ a : ℝ)
    (ξ : TauCeti.CoordinateSpace n) : ℂ :=
  -brusselatorC1 d₁ d₂ a * (‖ξ‖ ^ 2 : ℂ) - brusselatorC2 a

theorem brusselatorChartK1Dispersion_def {n : ℕ} (d₁ d₂ a : ℝ) (ξ : TauCeti.CoordinateSpace n) :
    brusselatorChartK1Dispersion d₁ d₂ a ξ =
      -brusselatorC1 d₁ d₂ a * (‖ξ‖ ^ 2 : ℂ) - brusselatorC2 a := by rfl

/-- Along `{A₁ = 0, ε₁ = 0}` in chart `K₁`, the linearized complex Ginzburg--Landau operator
`c₁ Δ_{x₁} - c₂` acts on plane waves `e^{i ξ · x₁}` with eigenvalue
`brusselatorChartK1Dispersion d₁ d₂ a ξ`, whose real part satisfies the uniform negative spectral
gap `Re λ_{A₁}(ξ) ≤ -(1 + a^2) / 2 < 0` for all `d₁, d₂ > 0`. -/
theorem brusselatorChartK1_spectralGap {n : ℕ} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (a : ℝ)
    (ξ : TauCeti.CoordinateSpace n) :
    (brusselatorChartK1Dispersion d₁ d₂ a ξ).re ≤ -(1 + a ^ 2) / 2 ∧
      -(1 + a ^ 2) / 2 < 0 ∧
      ∀ x₁ : TauCeti.CoordinateSpace n,
        brusselatorC1 d₁ d₂ a * brusselatorLaplacian (fun y _ ↦ planeWaveScalar ξ y) x₁ 0 -
            brusselatorC2 a * planeWaveScalar ξ x₁ =
          brusselatorChartK1Dispersion d₁ d₂ a ξ * planeWaveScalar ξ x₁ := by
  have hre : (brusselatorChartK1Dispersion d₁ d₂ a ξ).re =
      -((d₁ + d₂) / 2) * ‖ξ‖ ^ 2 - (1 + a ^ 2) / 2 := by
    rw [brusselatorChartK1Dispersion_def]
    have hnorm : (‖ξ‖ ^ 2 : ℂ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hnorm, Complex.sub_re, mul_comm (-brusselatorC1 d₁ d₂ a), Complex.re_ofReal_mul,
      Complex.neg_re, brusselatorC1_re, brusselatorC2_re]; ring
  refine ⟨by rw [hre]; nlinarith [sq_nonneg ‖ξ‖], by nlinarith [sq_nonneg a], fun x₁ ↦ ?_⟩
  have hlap : brusselatorLaplacian (fun y _ ↦ planeWaveScalar ξ y) x₁ 0 =
      -(‖ξ‖ ^ 2 : ℂ) * planeWaveScalar ξ x₁ := by
    rw [brusselatorLaplacian_def]
    have hterm (j : Fin n) :
        multiIndexDeriv (Pi.single j 2) (fun y ↦ planeWaveScalar ξ y) x₁ =
          -((ξ j : ℂ) ^ 2) * planeWaveScalar ξ x₁ := by
      have hpw := multiIndexDeriv_planeWaveScalar (Pi.single j 2) ξ x₁
      change multiIndexDeriv (Pi.single j 2)
        (fun y ↦ Complex.exp (Complex.I * ∑ k : Fin n, (ξ k : ℂ) * (y k : ℂ))) x₁ = _
      rw [hpw, Finset.prod_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp only [Pi.single_eq_same, mul_pow, Complex.I_sq, planeWaveScalar_def]; ring
    have hsum : (∑ j : Fin n, multiIndexDeriv (Pi.single j 2) (fun y ↦ planeWaveScalar ξ y) x₁) =
        (∑ j : Fin n, -((ξ j : ℂ) ^ 2)) * planeWaveScalar ξ x₁ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hsum]; congr 1
    rw [Finset.sum_neg_distrib, neg_inj, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hlap, brusselatorChartK1Dispersion_def]; ring

/-- Non-vacuity witness: for any spatial dimension `n` and parameters `d₁, d₂ : ℝ`, `0 < a`, there
exists an explicit nonzero spatially homogeneous Stuart--Landau wave `A(x̄, t̄) = A₀ e^{i ω t̄}`
with `|A₀|^2 = Re(c₂) / Re(c₃) > 0` and `ω = -Im(c₃) |A₀|^2` solving the static complex
Ginzburg--Landau equation (`μ̄ ≡ 1`, `inv_r_dr ≡ 0`) and the full order-`0, 1, 2` Brusselator
matching hierarchy with `2π / a`-periodic `C¹` `ψ 2`. -/
theorem exists_nonzero_brusselator_hierarchy (n : ℕ) (d₁ d₂ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ (A : TauCeti.CoordinateSpace n → ℝ → ℂ) (ψ nonlinTerm : ℕ → TwoScaleField n n 2),
      A 0 0 ≠ 0 ∧ ψ 0 = brusselatorPsi0 a A ∧ ψ 1 = brusselatorPsi1 a 0 A ∧
      nonlinTerm 1 = brusselatorNonlin1 a (brusselatorPsi0 a A) ∧
      nonlinTerm 2 = brusselatorNonlin2 a (fun _ ↦ 1) (brusselatorPsi0 a A)
        (brusselatorPsi1 a 0 A) ∧
      (∀ x xbar tbar, ContDiff ℝ 1 (fun t ↦ ψ 2 x t xbar tbar) ∧
        Function.Periodic (fun t ↦ ψ 2 x t xbar tbar) (2 * Real.pi / a)) ∧
      IsComplexGLModulation d₁ d₂ a (fun _ ↦ 1) (fun _ ↦ 0) A ∧
      ∀ ν ≤ 2, SolvesMatchingEqn (brusselatorConstMat a) (diagLaplacianOp n ![d₁, d₂]) le_rfl 2
        (fun _ ↦ 0) ψ nonlinTerm ν := by
  have ha0 : a ≠ 0 := ha.ne'
  let ampSq : ℝ := (brusselatorC2 a).re / (brusselatorC3 a).re
  have hampSq_pos : 0 < ampSq :=
    div_pos (by rw [brusselatorC2_re]; positivity) (brusselatorC3_re_pos ha0)
  let A₀ : ℝ := Real.sqrt ampSq
  have hA₀_sq : A₀ ^ 2 = ampSq := Real.sq_sqrt hampSq_pos.le
  have hA₀_ne : A₀ ≠ 0 := (Real.sqrt_pos.mpr hampSq_pos).ne'
  let freq : ℝ := -(brusselatorC3 a).im * ampSq
  let A : TauCeti.CoordinateSpace n → ℝ → ℂ :=
    fun _ tbar ↦ (A₀ : ℂ) * Complex.exp (Complex.I * (freq : ℂ) * (tbar : ℂ))
  have hAx : ∀ tbar, ContDiff ℝ 2 (fun y : TauCeti.CoordinateSpace n ↦ A y tbar) :=
    fun _ ↦ contDiff_const
  have hAt : ∀ xbar, ContDiff ℝ 1 (fun s : ℝ ↦ A xbar s) := fun _ ↦
    contDiff_const.mul (((Complex.contDiff_exp (𝕜 := ℂ) (n := 1)).restrict_scalars ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hGL : IsComplexGLModulation d₁ d₂ a (fun _ ↦ 1) (fun _ ↦ 0) A := by
    refine ⟨hAx, hAt, fun xbar tbar ↦ ?_⟩
    have hlap : brusselatorLaplacian A xbar tbar = 0 := by
      rw [brusselatorLaplacian_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [multiIndexDeriv_def, TauCeti.coordinateDeriv_const _
        (List.length_pos_iff_ne_nil.mp
          (by rw [length_multiIndexCoordList, MultiIndex.degree_single]; decide)),
        Pi.zero_apply]
    have hdt : deriv (fun s ↦ A xbar s) tbar = Complex.I * (freq : ℂ) * A xbar tbar := by
      have hp : HasDerivAt (fun s : ℝ ↦ Complex.I * (freq : ℂ) * (s : ℂ))
          (Complex.I * (freq : ℂ)) tbar := by
        simpa [mul_assoc] using
          ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := tbar)).const_mul (freq : ℂ)).const_mul
            Complex.I
      exact (((Complex.hasDerivAt_exp _).comp tbar hp).const_mul (A₀ : ℂ) |>.congr_deriv
        (by dsimp only [A]; ring)).deriv
    have hnorm : Complex.normSq (A xbar tbar) = ampSq := by
      dsimp only [A]
      rw [map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
        show Complex.I * (freq : ℂ) * (tbar : ℂ) = ((freq * tbar : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      simpa [sq] using hA₀_sq
    rw [hdt, hlap, hnorm, mul_zero, zero_add, Complex.ofReal_one, Complex.ofReal_zero,
      mul_one, sub_zero]
    have hc2 : brusselatorC2 a = ((brusselatorC2 a).re : ℂ) :=
      Complex.ext (by rw [Complex.ofReal_re]) (by rw [brusselatorC2_im, Complex.ofReal_im])
    have hc3 : brusselatorC3 a = ((brusselatorC3 a).re : ℂ) +
        ((brusselatorC3 a).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
    have hc3re_ne : (brusselatorC3 a).re ≠ 0 := (brusselatorC3_re_pos ha0).ne'
    have hbal : ((brusselatorC2 a).re : ℂ) - ((brusselatorC3 a).re : ℂ) * (ampSq : ℂ) = 0 := by
      dsimp only [ampSq]; push_cast
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc3re_ne), sub_self]
    rw [hc2, hc3]; dsimp only [freq]; push_cast; linear_combination -A xbar tbar * hbal
  let nonlinTerm : ℕ → TwoScaleField n n 2 := fun ν ↦
    if ν = 1 then brusselatorNonlin1 a (brusselatorPsi0 a A)
    else if ν = 2 then brusselatorNonlin2 a (fun _ ↦ 1) (brusselatorPsi0 a A)
      (brusselatorPsi1 a 0 A)
    else 0
  let ψInit : ℕ → TwoScaleField n n 2 := fun ν ↦
    if ν = 0 then brusselatorPsi0 a A else brusselatorPsi1 a 0 A
  have hthm := (thm_modulation_equations_b d₁ d₂ ha 0 (fun _ ↦ 1) (fun _ ↦ 0) hAx hAt
    (ψ := ψInit) (nonlinTerm := nonlinTerm) rfl rfl rfl).2.2.mpr hGL
  let ψ2 : TwoScaleField n n 2 := fun _ t xbar tbar ↦ Classical.choose (hthm 0 xbar tbar) t
  let ψ : ℕ → TwoScaleField n n 2 := fun ν ↦
    if ν = 0 then brusselatorPsi0 a A else if ν = 1 then brusselatorPsi1 a 0 A else ψ2
  refine ⟨A, ψ, nonlinTerm, by simp [A, hA₀_ne], rfl, rfl, rfl, rfl,
    fun _ xbar tbar ↦ ⟨(Classical.choose_spec (hthm 0 xbar tbar)).1,
      (Classical.choose_spec (hthm 0 xbar tbar)).2.1⟩, hGL, fun ν hν ↦ ?_⟩
  interval_cases ν
  · exact solvesMatchingEqn_brusselator_order0 d₁ d₂ ha0 A (fun _ ↦ 0) ψ nonlinTerm rfl
  · exact (solvesMatchingEqn_brusselator_order1 d₁ d₂ ha0 0 A (fun _ ↦ 0) ψ nonlinTerm
      rfl rfl rfl).2
  · intro x t xbar tbar
    have hspec := (Classical.choose_spec (hthm 0 xbar tbar)).2.2 t
    change matchingLHS (brusselatorConstMat a) (diagLaplacianOp n ![d₁, d₂]) le_rfl ψ2
        x t xbar tbar =
      matchingRHS (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 0 ψ nonlinTerm 2 x t xbar tbar
    have hL0 : multiScaleDiffOp (diagLaplacianOp n ![d₁, d₂]) le_rfl 0
        (fun y yb ↦ ψ2 y t yb tbar) x xbar = 0 := by
      have hfun : (fun y yb ↦ ψ2 y t yb tbar) = fun _ yb ↦ ψ2 0 t yb tbar :=
        funext fun _ ↦ funext fun _ ↦ rfl
      rw [hfun, multiScaleDiffOp_diagLaplacianOp]; simp
    rw [matchingLHS_def, hL0, sub_zero]
    have hRHS_eq : matchingRHS (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 0 ψ nonlinTerm 2
        x t xbar tbar =
        matchingRHS (diagLaplacianOp n ![d₁, d₂]) le_rfl 2 0 ψInit nonlinTerm 2
          0 t xbar tbar := by
      ext j
      rw [brusselator_matchingRHS_order2_eq d₁ d₂ ha0 0 (fun _ ↦ 1) (fun _ ↦ 0) hAx hAt
          (ψ := ψ) (nonlinTerm := nonlinTerm) rfl rfl rfl x t xbar tbar j,
        brusselator_matchingRHS_order2_eq d₁ d₂ ha0 0 (fun _ ↦ 1) (fun _ ↦ 0) hAx hAt
          (ψ := ψInit) (nonlinTerm := nonlinTerm) rfl rfl rfl 0 t xbar tbar j]
    rw [hRHS_eq]; exact hspec

end ChartsSpectralGapAndWitness

end Papers.arxiv_2302_06343
