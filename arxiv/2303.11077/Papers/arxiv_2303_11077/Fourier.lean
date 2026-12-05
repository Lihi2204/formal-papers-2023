module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Laneve, "Quantum Signal Processing,
   Phase Extraction, and Proportional Sampling", arXiv:2303.11077,
   https://arxiv.org/abs/2303.11077. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11077.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Series, Uniform Laurent Convergence on `U(1)`, and the Dirichlet Kernel

This module proves:

1. **Observation 2 (`observation_fourier_laurent_uniform`,
   `main.tex:220-227`)**: Uniform convergence of Fourier partial sums on `ℝ` transfers directly
   to uniform convergence of complex Laurent polynomials `fourierLaurentPoly φ d` on `Circle`.
2. **Even/odd Fourier Laurent splitting (`main.tex:285-302`)**: Splitting a `2π`-periodic
   function `φ` into `evenPhasePart φ` and `oddPhasePart φ` produces `evenLaurentPart` and
   `oddLaurentPart` of `fourierLaurentPoly φ d`.
3. **Dirichlet kernel and Lebesgue constant bound**: The convolution representation of
   `fourierPartialSum` and the bound `1 + L_d ≤ 6 * Real.log d` for all `d ≥ 2`.
-/

public section

namespace Papers.arxiv_2303_11077

open scoped Real
open MeasureTheory LaurentPolynomial Filter

/-! ## Section 1: Observation 2 (Uniform Laurent Convergence on `U(1)`) -/

/-- Every point `z : Circle` is of the form `Circle.exp θ` for `θ = Complex.arg z`. -/
theorem circle_eq_exp_arg (z : Circle) : Circle.exp (Complex.arg (z : ℂ)) = z := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hnorm, Complex.ofReal_one, one_mul] at h
  exact h

/-- **Observation 2** (`\label{thm:phase-extraction-poly}`, `main.tex:220-227`):
if `φ : ℝ → ℝ` is `2π`-periodic whose Fourier partial sums converge uniformly to `φ`, and
`f : Circle → ℝ` satisfies `f (Circle.exp x) = φ x` for all `x : ℝ`, then the complex Laurent
polynomials `fourierLaurentPoly φ d` converge uniformly to `f` on the unit circle `Circle`. -/
theorem observation_fourier_laurent_uniform {φ : ℝ → ℝ} {f : Circle → ℝ}
    (_hper : Function.Periodic φ (2 * Real.pi))
    (hf : ∀ x : ℝ, f (Circle.exp x) = φ x)
    (hconv : TendstoUniformly (fourierPartialSum φ) (fun x ↦ (φ x : ℂ)) atTop) :
    TendstoUniformly (fun d z ↦ laurentEvalCircle (fourierLaurentPoly φ d) z)
      (fun z ↦ (f z : ℂ)) atTop := by
  rw [Metric.tendstoUniformly_iff] at hconv ⊢
  intro ε hε
  filter_upwards [hconv ε hε] with d hd z
  have hz : Circle.exp (Complex.arg (z : ℂ)) = z := circle_eq_exp_arg z
  have hf_eq : f z = φ (Complex.arg (z : ℂ)) := by
    conv_lhs => rw [← hz]
    exact hf (Complex.arg (z : ℂ))
  have hP_eq : laurentEvalCircle (fourierLaurentPoly φ d) z =
      fourierPartialSum φ d (Complex.arg (z : ℂ)) := by
    conv_lhs => rw [← hz]
    exact laurentEvalCircle_fourierLaurentPoly_exp φ d (Complex.arg (z : ℂ))
  rw [hf_eq, hP_eq]
  exact hd (Complex.arg (z : ℂ))

/-! ## Section 2: Complex Exponential Integrals and Even/Odd Splitting -/

/-- Linearity of interval integrals over finite sums. -/
theorem intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      have h1 := IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have heq : (∑ j ∈ s, f j) = fun t ↦ ∑ j ∈ s, f j t := by ext t; simp
      rwa [heq] at h1
    have hstep : (∫ t in a..b, ∑ j ∈ insert i s, f j t) =
        ∫ t in a..b, (f i t + ∑ j ∈ s, f j t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ Finset.sum_insert hi
    rw [hstep, intervalIntegral.integral_add hfi hfs,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-- Periodicity of `t ↦ exp(k * I * t)` with period `2π`. -/
theorem periodic_exp_int_I (k : ℤ) :
    Function.Periodic (fun t : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) (2 * Real.pi) := by
  intro t
  dsimp only
  have h : (k : ℂ) * Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * Complex.I * (t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  have h1 : Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨k, by ring⟩
  rw [h, Complex.exp_add, h1, mul_one]

/-- Orthogonality integral `∫_{-π}^π e^{i n t} dt = if n = 0 then 2π else 0`. -/
theorem integral_exp_int_mul_I (n : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : ((n : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ ↦ Complex.exp ((n : ℂ) * Complex.I * (x : ℂ)) /
          ((n : ℂ) * Complex.I))
          (Complex.exp ((n : ℂ) * Complex.I * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℂ) * Complex.I * (x : ℂ))
          ((n : ℂ) * Complex.I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((n : ℂ) * Complex.I)
      have h2 := (Complex.hasDerivAt_exp _).comp t h1
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const ((n : ℂ) * Complex.I)
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp ((n : ℂ) * Complex.I * (t : ℂ))) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hdiff : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((n : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    rw [hdiff, sub_self]

private lemma exp_int_mul_I_pi (k : ℤ) :
    Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℂ)) = if Even k then 1 else -1 := by
  have h : (k : ℂ) * Complex.I * (Real.pi : ℂ) = (k : ℂ) * (Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  by_cases hk : Even k
  · simp [hk, hk.neg_one_zpow]
  · have ho : Odd k := Int.not_even_iff_odd.mp hk
    simp [hk, ho.neg_one_zpow]

private lemma realFourierCoeff_shift_pi {φ : ℝ → ℝ}
    (hper : Function.Periodic φ (2 * Real.pi)) (k : ℤ) :
    realFourierCoeff (fun x ↦ φ (x + Real.pi)) k =
      (if Even k then (1 : ℂ) else -1) * realFourierCoeff φ k := by
  rw [realFourierCoeff_eq_integral, realFourierCoeff_eq_integral]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun u : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * ((u - Real.pi : ℝ) : ℂ)) * (φ u : ℂ))
    Real.pi (a := -Real.pi) (b := Real.pi)
  have h1 : (∫ t in (-Real.pi)..Real.pi,
      Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ (t + Real.pi) : ℂ)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(k : ℂ) * Complex.I * ((u - Real.pi : ℝ) : ℂ)) * (φ u : ℂ) := by
    have ha : -Real.pi + Real.pi = 0 := by ring
    have hb : Real.pi + Real.pi = 2 * Real.pi := by ring
    calc
      (∫ t in (-Real.pi)..Real.pi,
          Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ (t + Real.pi) : ℂ))
        = ∫ t in (-Real.pi)..Real.pi,
            Complex.exp (-(k : ℂ) * Complex.I * (((t + Real.pi) - Real.pi : ℝ) : ℂ)) *
              (φ (t + Real.pi) : ℂ) := intervalIntegral.integral_congr fun t _ ↦ by simp
      _ = ∫ u in (-Real.pi + Real.pi)..(Real.pi + Real.pi),
            Complex.exp (-(k : ℂ) * Complex.I * ((u - Real.pi : ℝ) : ℂ)) * (φ u : ℂ) := hshift
      _ = _ := by rw [ha, hb]
  rw [h1]
  have hfac : ∀ u : ℝ,
      Complex.exp (-(k : ℂ) * Complex.I * ((u - Real.pi : ℝ) : ℂ)) * (φ u : ℂ) =
      Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℂ)) *
        (Complex.exp (-(k : ℂ) * Complex.I * (u : ℂ)) * (φ u : ℂ)) := by
    intro u
    have he : -(k : ℂ) * Complex.I * ((u - Real.pi : ℝ) : ℂ) =
        (k : ℂ) * Complex.I * (Real.pi : ℂ) + (-(k : ℂ) * Complex.I * (u : ℂ)) := by
      push_cast; ring
    rw [he, Complex.exp_add, mul_assoc]
  rw [intervalIntegral.integral_congr fun u _ ↦ hfac u, intervalIntegral.integral_const_mul]
  have hper_prod : Function.Periodic
      (fun u : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * (u : ℂ)) * (φ u : ℂ)) (2 * Real.pi) := by
    intro u
    dsimp only
    have h1' : -(k : ℂ) * Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ) =
        ((-k : ℤ) : ℂ) * Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(k : ℂ) * Complex.I * (u : ℂ) = ((-k : ℤ) : ℂ) * Complex.I * (u : ℂ) := by
      push_cast; ring
    have hp := periodic_exp_int_I (-k) u
    dsimp only at hp
    rw [h1', hp, ← h2', hper u]
  have hper_int := hper_prod.intervalIntegral_add_eq 0 (-Real.pi)
  have h0 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  have hm : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h0, hm] at hper_int
  rw [hper_int, exp_int_mul_I_pi]
  ring

/-- The Fourier Laurent polynomial of `evenPhasePart φ` equals `evenLaurentPart` of the
Fourier Laurent polynomial of `φ` (`main.tex:285-302`). -/
theorem fourierLaurentPoly_evenPhasePart {φ : ℝ → ℝ}
    (hper : Function.Periodic φ (2 * Real.pi)) (hcont : Continuous φ) (d : ℕ) :
    fourierLaurentPoly (evenPhasePart φ) d = evenLaurentPart (fourierLaurentPoly φ d) := by
  have hcoeff : ∀ k : ℤ, realFourierCoeff (evenPhasePart φ) k =
      if Even k then realFourierCoeff φ k else 0 := by
    intro k
    have h1 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ))
        volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ (t + Real.pi) : ℂ))
        volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hsplit : realFourierCoeff (evenPhasePart φ) k =
        (realFourierCoeff φ k + realFourierCoeff (fun x ↦ φ (x + Real.pi)) k) / 2 := by
      rw [realFourierCoeff_eq_integral, realFourierCoeff_eq_integral, realFourierCoeff_eq_integral]
      have hcongr : ∀ t : ℝ,
          Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (evenPhasePart φ t : ℂ) =
          (2 : ℂ)⁻¹ * (Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ) +
            Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ (t + Real.pi) : ℂ)) := by
        intro t
        rw [evenPhasePart_eq]
        push_cast; ring
      rw [intervalIntegral.integral_congr fun t _ ↦ hcongr t,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2]
      ring
    rw [hsplit, realFourierCoeff_shift_pi hper k]
    split_ifs <;> ring
  ext k
  rw [fourierLaurentPoly_coeff, evenLaurentPart_coeff, fourierLaurentPoly_coeff, hcoeff]
  split_ifs <;> rfl

/-- The Fourier Laurent polynomial of `oddPhasePart φ` equals `oddLaurentPart` of the
Fourier Laurent polynomial of `φ` (`main.tex:285-302`). -/
theorem fourierLaurentPoly_oddPhasePart {φ : ℝ → ℝ}
    (hper : Function.Periodic φ (2 * Real.pi)) (hcont : Continuous φ) (d : ℕ) :
    fourierLaurentPoly (oddPhasePart φ) d = oddLaurentPart (fourierLaurentPoly φ d) := by
  have hcoeff : ∀ k : ℤ, realFourierCoeff (oddPhasePart φ) k =
      if Odd k then realFourierCoeff φ k else 0 := by
    intro k
    have h1 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ))
        volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ (t + Real.pi) : ℂ))
        volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hsplit : realFourierCoeff (oddPhasePart φ) k =
        (realFourierCoeff φ k - realFourierCoeff (fun x ↦ φ (x + Real.pi)) k) / 2 := by
      rw [realFourierCoeff_eq_integral, realFourierCoeff_eq_integral, realFourierCoeff_eq_integral]
      have hcongr : ∀ t : ℝ,
          Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (oddPhasePart φ t : ℂ) =
          (2 : ℂ)⁻¹ * (Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ) -
            Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ (t + Real.pi) : ℂ)) := by
        intro t
        rw [oddPhasePart_eq]
        push_cast; ring
      rw [intervalIntegral.integral_congr fun t _ ↦ hcongr t,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2]
      ring
    rw [hsplit, realFourierCoeff_shift_pi hper k]
    by_cases hk : Even k
    · have ho : ¬ Odd k := Int.not_odd_iff_even.mpr hk
      simp [hk, ho]
    · have ho : Odd k := Int.not_even_iff_odd.mp hk
      simp [hk, ho]
  ext k
  rw [fourierLaurentPoly_coeff, oddLaurentPart_coeff, fourierLaurentPoly_coeff, hcoeff]
  split_ifs <;> rfl

/-! ## Section 3: Dirichlet Kernel and Lebesgue Constant Bound -/

/-- The real Dirichlet kernel `D_d(t) = 1 + 2 ∑_{k=1}^d cos(k t)`. -/
noncomputable def dirichletKernel (d : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 d, Real.cos ((k : ℝ) * t)

/-- Complex exponential form of the Dirichlet kernel:
`(dirichletKernel d t : ℂ) = ∑_{k=-d}^d e^{i k t}`. -/
theorem dirichletKernel_eq_sum_exp (d : ℕ) (t : ℝ) :
    (dirichletKernel d t : ℂ) =
      ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) := by
  induction d with
  | zero =>
    simp [dirichletKernel]
  | succ d ih =>
    have hIcc : Finset.Icc (-(↑(d + 1) : ℤ)) (↑(d + 1) : ℤ) =
        insert (↑(d + 1) : ℤ) (insert (-(↑(d + 1) : ℤ)) (Finset.Icc (-(d : ℤ)) (d : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : (↑(d + 1) : ℤ) ∉ insert (-(↑(d + 1) : ℤ)) (Finset.Icc (-(d : ℤ)) (d : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : (-(↑(d + 1) : ℤ)) ∉ Finset.Icc (-(d : ℤ)) (d : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ← ih]
    have hnat : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : d + 1 ∉ Finset.Icc 1 d := by simp
    simp only [dirichletKernel, hnat, Finset.sum_insert hnot, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
    have hcos : (2 : ℂ) * (Real.cos (((d + 1 : ℕ) : ℝ) * t) : ℂ) =
        Complex.exp ((↑(d + 1) : ℂ) * Complex.I * (t : ℂ)) +
        Complex.exp (-(↑(d + 1) : ℂ) * Complex.I * (t : ℂ)) := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      have e1 : (((d : ℂ) + 1) * (t : ℂ)) * Complex.I =
          ((d : ℂ) + 1) * Complex.I * (t : ℂ) := by ring
      have e2 : -(((d : ℂ) + 1) * (t : ℂ)) * Complex.I =
          -(((d : ℂ) + 1) * Complex.I * (t : ℂ)) := by ring
      rw [e1, e2]
      ring_nf
    have hneg : (((-(↑(d + 1) : ℤ) : ℤ) : ℂ)) * Complex.I * (t : ℂ) =
        -(↑(d + 1) : ℂ) * Complex.I * (t : ℂ) := by
      simp only [Int.cast_neg, Int.cast_natCast]
    have hpos : (((↑(d + 1) : ℤ) : ℂ)) * Complex.I * (t : ℂ) =
        (↑(d + 1) : ℂ) * Complex.I * (t : ℂ) := by push_cast; rfl
    rw [hneg, hpos]
    linear_combination hcos

@[fun_prop]
theorem continuous_dirichletKernel (d : ℕ) : Continuous (dirichletKernel d) := by
  unfold dirichletKernel; fun_prop

theorem periodic_dirichletKernel (d : ℕ) : Function.Periodic (dirichletKernel d) (2 * Real.pi) := by
  intro t
  apply Complex.ofReal_injective
  rw [dirichletKernel_eq_sum_exp, dirichletKernel_eq_sum_exp]
  refine Finset.sum_congr rfl fun k _ ↦ periodic_exp_int_I k t

theorem dirichletKernel_neg (d : ℕ) (t : ℝ) : dirichletKernel d (-t) = dirichletKernel d t := by
  simp only [dirichletKernel, mul_neg, Real.cos_neg]

/-- Convolution formula: for continuous `2π`-periodic `φ : ℝ → ℝ`, the `d`-th Fourier partial sum
is the real convolution `(2π)⁻¹ ∫_{-π}^π φ(x - t) D_d(t) dt`. -/
theorem fourierPartialSum_eq_dirichlet_conv {φ : ℝ → ℝ}
    (hper : Function.Periodic φ (2 * Real.pi)) (hcont : Continuous φ) (d : ℕ) (x : ℝ) :
    fourierPartialSum φ d x =
      (((2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, φ (x - t) * dirichletKernel d t : ℝ) :
        ℂ) := by
  have h1 : fourierPartialSum φ d x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ u in (-Real.pi)..Real.pi, (φ u : ℂ) * (dirichletKernel d (x - u) : ℂ) := by
    rw [fourierPartialSum_eq_sum]
    have hpull : ∀ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        realFourierCoeff φ k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ u in (-Real.pi)..Real.pi,
            (φ u : ℂ) * Complex.exp ((k : ℂ) * Complex.I * ((x - u : ℝ) : ℂ)) := by
      intro k _
      rw [realFourierCoeff_eq_integral, mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have he : (k : ℂ) * Complex.I * ((x - u : ℝ) : ℂ) =
          (-(k : ℂ) * Complex.I * (u : ℂ)) + ((k : ℂ) * Complex.I * (x : ℂ)) := by
        push_cast; ring
      rw [he, Complex.exp_add]; ring
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
    congr 1
    rw [← intervalIntegral_finset_sum]
    · refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [dirichletKernel_eq_sum_exp, Finset.mul_sum]
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h1]
  have hreal : (∫ u in (-Real.pi)..Real.pi, (φ u : ℂ) * (dirichletKernel d (x - u) : ℂ)) =
      ((∫ u in (-Real.pi)..Real.pi, φ u * dirichletKernel d (x - u) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ ↦ by push_cast; rfl
  rw [hreal, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 2
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ φ (x - t) * dirichletKernel d t) x (a := -Real.pi) (b := Real.pi)
  have h2 : ∫ u in (-Real.pi)..Real.pi, φ u * dirichletKernel d (x - u) =
      ∫ t in (x - Real.pi)..(x + Real.pi), φ (x - t) * dirichletKernel d t := by
    calc
      ∫ u in (-Real.pi)..Real.pi, φ u * dirichletKernel d (x - u)
        = ∫ u in (-Real.pi)..Real.pi, φ (x - (x - u)) * dirichletKernel d (x - u) :=
            intervalIntegral.integral_congr fun u _ ↦ by ring_nf
      _ = ∫ t in (x - Real.pi)..(x - (-Real.pi)), φ (x - t) * dirichletKernel d t := hsub
      _ = _ := by rw [sub_neg_eq_add]
  rw [h2]
  have hper_g : Function.Periodic (fun t : ℝ ↦ φ (x - t) * dirichletKernel d t) (2 * Real.pi) := by
    intro t
    dsimp only
    have hphi : φ (x - (t + 2 * Real.pi)) = φ (x - t) := by
      have heq : x - t = (x - (t + 2 * Real.pi)) + 2 * Real.pi := by ring
      rw [heq, hper]
    rw [hphi, periodic_dirichletKernel d t]
  have hp := hper_g.intervalIntegral_add_eq (x - Real.pi) (-Real.pi)
  have he1 : x - Real.pi + 2 * Real.pi = x + Real.pi := by ring
  have he2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [he1, he2] at hp
  exact hp

/-- For continuous `2π`-periodic `φ : ℝ → ℝ`, `fourierLaurentPoly φ d` is real-valued on
`Circle`. -/
theorem fourierLaurentPoly_isRealValuedOnCircle {φ : ℝ → ℝ}
    (hper : Function.Periodic φ (2 * Real.pi)) (hcont : Continuous φ) (d : ℕ) :
    IsRealValuedOnCircle (fourierLaurentPoly φ d) := by
  intro z
  have hz := circle_eq_exp_arg z
  have hP : laurentEvalCircle (fourierLaurentPoly φ d) z =
      fourierPartialSum φ d (Complex.arg (z : ℂ)) := by
    conv_lhs => rw [← hz]
    exact laurentEvalCircle_fourierLaurentPoly_exp φ d (Complex.arg (z : ℂ))
  rw [hP, fourierPartialSum_eq_dirichlet_conv hper hcont d]
  exact Complex.ofReal_im _

private lemma dirichletKernel_mul_sin_half (d : ℕ) (t : ℝ) :
    dirichletKernel d t * Real.sin (t / 2) = Real.sin (((d : ℝ) + 1 / 2) * t) := by
  induction d with
  | zero =>
    simp only [dirichletKernel, Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1),
      Finset.sum_empty, mul_zero, add_zero, one_mul, Nat.cast_zero, zero_add]
    ring_nf
  | succ d ih =>
    have hnat : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : d + 1 ∉ Finset.Icc 1 d := by simp
    have hstep : dirichletKernel (d + 1) t =
        dirichletKernel d t + 2 * Real.cos (((d + 1 : ℕ) : ℝ) * t) := by
      simp only [dirichletKernel, hnat, Finset.sum_insert hnot]; ring
    rw [hstep, add_mul, ih]
    have hprod := Real.sin_sub_sin (((d + 1 : ℕ) : ℝ) * t + t / 2)
      (((d + 1 : ℕ) : ℝ) * t - t / 2)
    have h1 : (((d + 1 : ℕ) : ℝ) * t + t / 2 - (((d + 1 : ℕ) : ℝ) * t - t / 2)) / 2 = t / 2 := by
      ring
    have h2 : (((d + 1 : ℕ) : ℝ) * t + t / 2 + (((d + 1 : ℕ) : ℝ) * t - t / 2)) / 2 =
        ((d + 1 : ℕ) : ℝ) * t := by ring
    have h3 : ((d + 1 : ℕ) : ℝ) * t + t / 2 = (((d + 1 : ℕ) : ℝ) + 1 / 2) * t := by
      push_cast; ring
    have h4 : ((d + 1 : ℕ) : ℝ) * t - t / 2 = ((d : ℝ) + 1 / 2) * t := by
      push_cast; ring
    rw [h1, h2, h3, h4] at hprod
    linarith

private lemma abs_dirichletKernel_le_two_mul_add_one (d : ℕ) (t : ℝ) :
    |dirichletKernel d t| ≤ 2 * (d : ℝ) + 1 := by
  unfold dirichletKernel
  calc
    |1 + 2 * ∑ k ∈ Finset.Icc 1 d, Real.cos ((k : ℝ) * t)|
      ≤ |1| + |2 * ∑ k ∈ Finset.Icc 1 d, Real.cos ((k : ℝ) * t)| := abs_add_le _ _
    _ = 1 + 2 * |∑ k ∈ Finset.Icc 1 d, Real.cos ((k : ℝ) * t)| := by
          rw [abs_mul]; norm_num
    _ ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 d, |Real.cos ((k : ℝ) * t)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 + 2 * ∑ _k ∈ Finset.Icc 1 d, (1 : ℝ) := by
          gcongr with k _; exact Real.abs_cos_le_one _
    _ = 2 * (d : ℝ) + 1 := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have : d + 1 - 1 = d := by omega
          rw [this]; ring

private lemma abs_dirichletKernel_le_pi_div (d : ℕ) {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    |dirichletKernel d t| ≤ Real.pi / t := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_lb : t / Real.pi ≤ Real.sin (t / 2) := by
    have h := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
    have hcalc : 2 / Real.pi * (t / 2) = t / Real.pi := by field_simp [hpi_pos.ne']
    linarith
  have hsin_pos : 0 < Real.sin (t / 2) := lt_of_lt_of_le (div_pos ht0 hpi_pos) hsin_lb
  have hmul : |dirichletKernel d t| * Real.sin (t / 2) ≤ 1 := by
    rw [← abs_of_pos hsin_pos, ← abs_mul, dirichletKernel_mul_sin_half]
    exact Real.abs_sin_le_one _
  have hle : |dirichletKernel d t| * (t / Real.pi) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hsin_lb (abs_nonneg _)) hmul
  rw [le_div_iff₀ ht0]
  have h2 := mul_le_mul_of_nonneg_right hle hpi_pos.le
  have h3 : |dirichletKernel d t| * (t / Real.pi) * Real.pi = |dirichletKernel d t| * t := by
    field_simp [hpi_pos.ne']
  linarith

/-- Lebesgue constant bound: `1 + (2π)⁻¹ ∫_{-π}^π |D_d(t)| dt ≤ 6 * Real.log d` for all `d ≥ 2`. -/
theorem lebesgue_constant_bound {d : ℕ} (hd : 2 ≤ d) :
    1 + (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, |dirichletKernel d t| ≤
      6 * Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hinv_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  have hinv_le_pi : (d : ℝ)⁻¹ ≤ Real.pi := by
    have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith [Real.two_le_pi]
  have hcont_abs : Continuous (fun t ↦ |dirichletKernel d t|) := (continuous_dirichletKernel d).abs
  have heven : ∫ t in (-Real.pi)..Real.pi, |dirichletKernel d t| =
      2 * ∫ t in (0 : ℝ)..Real.pi, |dirichletKernel d t| := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_abs.intervalIntegrable (-Real.pi) 0) (hcont_abs.intervalIntegrable 0 Real.pi)
    have hneg : ∫ t in (-Real.pi)..(0 : ℝ), |dirichletKernel d t| =
        ∫ t in (0 : ℝ)..Real.pi, |dirichletKernel d t| := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
        (f := fun t ↦ |dirichletKernel d t|)
      simp only [neg_zero, dirichletKernel_neg] at hcomp
      exact hcomp.symm
    linarith
  have hint_split : ∫ t in (0 : ℝ)..Real.pi, |dirichletKernel d t| =
      (∫ t in (0 : ℝ)..(d : ℝ)⁻¹, |dirichletKernel d t|) +
      (∫ t in (d : ℝ)⁻¹..Real.pi, |dirichletKernel d t|) :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_abs.intervalIntegrable 0 (d : ℝ)⁻¹)
      (hcont_abs.intervalIntegrable (d : ℝ)⁻¹ Real.pi)).symm
  have hpiece1 : ∫ t in (0 : ℝ)..(d : ℝ)⁻¹, |dirichletKernel d t| ≤ 3 := by
    have hle : ∫ t in (0 : ℝ)..(d : ℝ)⁻¹, |dirichletKernel d t| ≤
        ∫ _t in (0 : ℝ)..(d : ℝ)⁻¹, (2 * (d : ℝ) + 1) :=
      intervalIntegral.integral_mono_on hinv_pos.le (hcont_abs.intervalIntegrable _ _)
        intervalIntegrable_const fun t _ ↦ abs_dirichletKernel_le_two_mul_add_one d t
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have hcalc : (d : ℝ)⁻¹ * (2 * (d : ℝ) + 1) = 2 + (d : ℝ)⁻¹ := by
      field_simp [hd_pos.ne']
    have hinv_le1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hpiece2 : ∫ t in (d : ℝ)⁻¹..Real.pi, |dirichletKernel d t| ≤
      Real.pi * (Real.log Real.pi + Real.log (d : ℝ)) := by
    have hcont_inv : ContinuousOn (fun t : ℝ ↦ Real.pi / t) (Set.uIcc (d : ℝ)⁻¹ Real.pi) := by
      refine ContinuousOn.div continuousOn_const continuousOn_id fun t ht ↦ ?_
      rw [Set.uIcc_of_le hinv_le_pi] at ht
      linarith [ht.1]
    have hle : ∫ t in (d : ℝ)⁻¹..Real.pi, |dirichletKernel d t| ≤
        ∫ t in (d : ℝ)⁻¹..Real.pi, Real.pi / t :=
      intervalIntegral.integral_mono_on hinv_le_pi (hcont_abs.intervalIntegrable _ _)
        hcont_inv.intervalIntegrable fun t ht ↦
        abs_dirichletKernel_le_pi_div d (lt_of_lt_of_le hinv_pos ht.1) ht.2
    have hval : ∫ t in (d : ℝ)⁻¹..Real.pi, Real.pi / t =
        Real.pi * (Real.log Real.pi + Real.log (d : ℝ)) := by
      have hdiv : ∀ t : ℝ, Real.pi / t = Real.pi * t⁻¹ := fun t ↦ div_eq_mul_inv Real.pi t
      simp_rw [hdiv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hinv_pos hpi_pos,
        Real.log_div hpi_pos.ne' hinv_pos.ne', Real.log_inv, sub_neg_eq_add]
    linarith
  have hcomb : 1 + (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, |dirichletKernel d t| ≤
      2 + Real.log Real.pi + Real.log (d : ℝ) := by
    rw [heven, hint_split]
    have h3pi : (3 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one hpi_pos]; linarith [Real.pi_gt_three]
    have hmul : (2 * Real.pi)⁻¹ * (2 * ((∫ t in (0 : ℝ)..(d : ℝ)⁻¹, |dirichletKernel d t|) +
        ∫ t in (d : ℝ)⁻¹..Real.pi, |dirichletKernel d t|)) ≤
        3 / Real.pi + (Real.log Real.pi + Real.log (d : ℝ)) := by
      calc
        (2 * Real.pi)⁻¹ * (2 * ((∫ t in (0 : ℝ)..(d : ℝ)⁻¹, |dirichletKernel d t|) +
            ∫ t in (d : ℝ)⁻¹..Real.pi, |dirichletKernel d t|))
          ≤ (2 * Real.pi)⁻¹ * (2 * (3 + Real.pi * (Real.log Real.pi + Real.log (d : ℝ)))) := by
            have hsum_le : (∫ t in (0 : ℝ)..(d : ℝ)⁻¹, |dirichletKernel d t|) +
                (∫ t in (d : ℝ)⁻¹..Real.pi, |dirichletKernel d t|) ≤
                3 + Real.pi * (Real.log Real.pi + Real.log (d : ℝ)) := by linarith
            gcongr
        _ = 3 / Real.pi + (Real.log Real.pi + Real.log (d : ℝ)) := by
            field_simp [hpi_pos.ne']
    linarith
  have hlog2_le : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd_ge2
  have hlog_pi : Real.log Real.pi ≤ 2 * Real.log 2 := by
    have h4 : Real.log Real.pi ≤ Real.log ((2 : ℝ) ^ 2) :=
      Real.log_le_log hpi_pos (by linarith [Real.pi_lt_four])
    rw [Real.log_pow] at h4
    simpa using h4
  have htwo_le : (2 : ℝ) ≤ 3 * Real.log 2 := by
    have he2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    have hlog := Real.log_lt_log (Real.exp_pos 2) he2
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  linarith

end Papers.arxiv_2303_11077
