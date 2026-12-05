module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Wenchang Chu, "Integrals of
   Hyperbolic Tangent Function", arXiv:2310.19847 (v1), https://arxiv.org/abs/2310.19847.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19847.Defs
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Explicit Residue Computation for Hyperbolic Tangent Integrals

This module formalizes Subsection D ("Computing residues") of Li and Chu (`arXiv:2310.19847v1`),
evaluating the residue of `T_{m,n}(z) = tanh(z)^m / z^n` at each imaginary pole
`z_k = (k - 1 / 2) * π * i` (`k : ℤ`) as a closed-form quadruplicate sum, and deriving the
`O(1 / (k - 1 / 2)^2)` decay bound and summability over `k ≥ 1`.

## Main declarations

- `residue_tanhIntegrand_explicit`: explicit quadruplicate-sum formula for
  `TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole k)` when `m ≥ n ≥ 2`.
- `norm_residue_tanhIntegrand_le`: uniform `C / (k - 1 / 2)^2` upper bound on the residue norms.
- `summable_residue_tanhIntegrand`: summability of the residue series for `k ≥ 1`.

## Source correspondence

In `main.tex` (`arXiv:2310.19847v1`), Subsection D (lines 596–719):

- Residue parity reduction `\label{res=cc}` (lines 608–626):
  `residue_tanhIntegrand_eq_parity_sum`.
- Exponential expansion `\label{exp-u}` (lines 636–639): `uFactor_eq_sum`.
- Truncated binomial expansion `\label{exp-v}` (lines 640–681):
  `vApprox_eq_sinhc_sum`, `taylorCoeff_uFactor_mul_vFactor_eq_vApprox`.
- Binomial absorption identity (lines 702–707): `neg_choose_mul_neg_choose_eq`.
- Quadruplicate sum residue formula (lines 708–718): `residue_tanhIntegrand_explicit`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped Real

namespace Papers.arxiv_2310_19847

/-! ### Taylor coefficients at the origin -/

/-- The `r`-th Maclaurin coefficient `f^{(r)}(0) / r!` of `f : ℂ → ℂ`. -/
private def taylorCoeff (r : ℕ) (f : ℂ → ℂ) : ℂ := iteratedDeriv r f 0 / (r.factorial : ℂ)
private lemma taylorCoeff_congr_nhds {r : ℕ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorCoeff r f = taylorCoeff r g := by simp only [taylorCoeff, (h.iteratedDeriv r).eq_of_nhds]
private lemma taylorCoeff_add {r : ℕ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ r f 0) (hg : ContDiffAt ℂ r g 0) :
    taylorCoeff r (fun y ↦ f y + g y) = taylorCoeff r f + taylorCoeff r g := by
  change iteratedDeriv r (f + g) 0 / (r.factorial : ℂ) = _
  simp only [taylorCoeff, iteratedDeriv_add hf hg, add_div]
private lemma taylorCoeff_const_mul (r : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    taylorCoeff r (fun y ↦ c * f y) = c * taylorCoeff r f := by
  simp only [taylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]
private lemma taylorCoeff_sum {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContDiffAt ℂ r (f i) 0) :
    taylorCoeff r (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, taylorCoeff r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorCoeff]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [taylorCoeff_add (hf a (Finset.mem_insert_self a s))
      (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma taylorCoeff_mul {N : ℕ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ N f 0) (hg : ContDiffAt ℂ N g 0) :
    taylorCoeff N (fun y ↦ f y * g y) =
      ∑ i ∈ Finset.range (N + 1), taylorCoeff i f * taylorCoeff (N - i) g := by
  change iteratedDeriv N (f * g) 0 / (N.factorial : ℂ) = _
  rw [iteratedDeriv_mul hf hg, Finset.sum_div]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); simp only [taylorCoeff]
  have hfactC : (Nat.choose N i : ℂ) * (i.factorial : ℂ) * ((N - i).factorial : ℂ) =
      (N.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiN
  rw [div_mul_div_comm, div_eq_div_iff (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    (mul_ne_zero (Nat.cast_ne_zero.mpr i.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (N - i).factorial_ne_zero)), ← hfactC]; ring
private lemma taylorCoeff_eq_zero_of_even_odd {i : ℕ} {f : ℂ → ℂ}
    (heven : ∀ y, f (-y) = f y) (hodd : i % 2 = 1) : taylorCoeff i f = 0 := by
  have hcomp : ∀ (k : ℕ) (y : ℂ),
      iteratedDeriv k (fun w ↦ f (-w)) y = (-1 : ℂ) ^ k * iteratedDeriv k f (-y) := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y; rw [iteratedDeriv_succ, iteratedDeriv_succ,
        show iteratedDeriv k (fun w ↦ f (-w)) = fun w ↦ (-1 : ℂ) ^ k * iteratedDeriv k f (-w)
          from funext ih, deriv_const_mul_field, deriv_comp_neg, pow_succ]; ring
  have h0 := hcomp i 0
  rw [show (fun w ↦ f (-w)) = f from funext heven, neg_zero,
    show (-1 : ℂ) ^ i = -1 by rw [← Nat.mod_add_div i 2, hodd, pow_add, pow_mul]; norm_num] at h0
  have hd0 : iteratedDeriv i f 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination h0 : (2 : ℂ) * iteratedDeriv i f 0 = 0)).resolve_left
      two_ne_zero
  simp [taylorCoeff, hd0]
private lemma taylorCoeff_pow_mul {p i : ℕ} {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    taylorCoeff (p + i) (fun y ↦ y ^ p * h y) = taylorCoeff i h := by
  simpa only [taylorCoeff, sub_zero, smul_eq_mul, div_eq_inv_mul] using
    TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul p i
      (hh.contDiffAt (n := ((p + i : ℕ) : WithTop ℕ∞)))
private lemma taylorCoeff_pow_mul_eq_zero {k p : ℕ} (hkp : k < p) {h : ℂ → ℂ}
    (hh : AnalyticAt ℂ h 0) : taylorCoeff k (fun y ↦ y ^ p * h y) = 0 := by
  change iteratedDeriv k ((fun y : ℂ ↦ y ^ p) * h) 0 / (k.factorial : ℂ) = 0
  rw [iteratedDeriv_mul (by fun_prop) (hh.contDiffAt (n := (k : WithTop ℕ∞))),
    Finset.sum_eq_zero, zero_div]
  intro i hi; have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ absurd h (by omega))]; simp
private lemma taylorCoeff_exp_const_mul (K : ℕ) (c : ℂ) :
    taylorCoeff K (fun y ↦ Complex.exp (c * y)) = c ^ K / (K.factorial : ℂ) := by
  have hderiv : ∀ k : ℕ, iteratedDeriv k (fun y ↦ Complex.exp (c * y)) =
      fun y ↦ c ^ k * Complex.exp (c * y) := by
    intro k; induction k with
    | zero => ext y; simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]; ext y
      have hd := ((Complex.hasDerivAt_exp (c * y)).comp y
        ((hasDerivAt_id y).const_mul c)).const_mul (c ^ k)
      simpa [Function.comp_def, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hd.deriv
  simp [taylorCoeff, hderiv K]

/-! ### Imaginary poles and local Laurent factorization -/

private lemma imaginaryPole_ne_zero (k : ℤ) : imaginaryPole k ≠ 0 := by
  rw [imaginaryPole_def]
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  intro h0; have hreal : (k : ℝ) - 1 / 2 = 0 := by simpa using congrArg Complex.re h0
  have h2k : (2 * k - 1 : ℤ) = 0 :=
    Int.cast_eq_zero.mp (by push_cast; linarith : ((2 * k - 1 : ℤ) : ℝ) = 0); omega
private lemma norm_imaginaryPole_eq (k : ℤ) :
    ‖imaginaryPole k‖ = |(k : ℝ) - 1 / 2| * Real.pi ∧ (1 / 2 : ℝ) ≤ |(k : ℝ) - 1 / 2| := by
  refine ⟨?_, ?_⟩
  · have hkC : (k : ℂ) - 1 / 2 = (((k : ℝ) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [imaginaryPole_def, hkC, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  · have h2k : (1 : ℝ) ≤ |(2 * (k : ℝ) - 1)| :=
      by exact_mod_cast Int.one_le_abs (by omega : 2 * k - 1 ≠ 0)
    rw [show 2 * (k : ℝ) - 1 = 2 * ((k : ℝ) - 1 / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2k; linarith
private lemma norm_imaginaryPole_ge_one (k : ℤ) : (1 : ℝ) ≤ ‖imaginaryPole k‖ := by
  rcases norm_imaginaryPole_eq k with ⟨hpole_norm, _⟩
  rw [hpole_norm]; nlinarith [Real.two_le_pi]
private lemma exp_two_mul_imaginaryPole (k : ℤ) : Complex.exp (2 * imaginaryPole k) = -1 := by
  rw [show 2 * imaginaryPole k = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) -
      (Real.pi : ℂ) * Complex.I by rw [imaginaryPole_def]; ring,
    Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; norm_num

/-- Analytic extension of `y ↦ sinh y / y = (exp y - exp (-y)) / (2 * y)` to `1` at `y = 0`. -/
private noncomputable def sinhc : ℂ → ℂ := dslope Complex.sinh 0
private lemma analyticAt_sinhc (z : ℂ) : AnalyticAt ℂ sinhc z :=
  (Complex.differentiable_sinh.analyticAt z).dslope 0
private lemma sinhc_zero : sinhc 0 = 1 := by simp [sinhc, Complex.deriv_sinh]
private lemma mul_sinhc (y : ℂ) : y * sinhc y = Complex.sinh y := by
  simpa [sinhc] using sub_smul_dslope Complex.sinh 0 y
private lemma sinhc_neg (y : ℂ) : sinhc (-y) = sinhc y := by
  by_cases hy : y = 0
  · subst hy; simp
  · simp only [sinhc, dslope_of_ne _ (neg_ne_zero.mpr hy), dslope_of_ne _ hy, slope_def_field,
      Complex.sinh_zero, sub_zero, Complex.sinh_neg]; ring

/-- The even entire factor `U(y) = cosh(y)^m = ((exp y + exp (-y)) / 2)^m`. -/
private noncomputable def uFactor (m : ℕ) (y : ℂ) : ℂ := Complex.cosh y ^ m
/-- The even analytic factor `V(y) = sinhc(y)^{-m}` near `y = 0`. -/
private noncomputable def vFactor (m : ℕ) (y : ℂ) : ℂ := (sinhc y)⁻¹ ^ m
private lemma analyticAt_uFactor (m : ℕ) (z : ℂ) : AnalyticAt ℂ (uFactor m) z :=
  (Complex.differentiable_cosh.analyticAt z).pow m
private lemma analyticAt_vFactor (m : ℕ) : AnalyticAt ℂ (vFactor m) 0 :=
  ((analyticAt_sinhc 0).inv (by simp [sinhc_zero])).pow m
private lemma tanhIntegrand_add_imaginaryPole_eventuallyEq (m n : ℕ) (k : ℤ) :
    tanhIntegrand m n =ᶠ[𝓝[≠] (imaginaryPole k)] fun z ↦
      (uFactor m (z - imaginaryPole k) * vFactor m (z - imaginaryPole k) *
        ((z - imaginaryPole k + imaginaryPole k)⁻¹ ^ n)) / (z - imaginaryPole k) ^ m := by
  have hsinhc_ne : ∀ᶠ z in 𝓝 (imaginaryPole k), sinhc (z - imaginaryPole k) ≠ 0 :=
    (Differentiable.comp (fun z ↦ (analyticAt_sinhc z).differentiableAt)
      (differentiable_id.sub (differentiable_const (imaginaryPole k)))
      ).continuous.continuousAt.eventually_ne (by simp [sinhc_zero])
  have hball := Metric.ball_mem_nhds (imaginaryPole k) zero_lt_one
  have hexp_ne : ∀ᶠ z in 𝓝[≠] (imaginaryPole k), Complex.exp (2 * z) + 1 ≠ 0 := by
    rw [eventually_nhdsWithin_iff]; filter_upwards [hball] with z hz hzne h0
    have hy0 : z - imaginaryPole k ≠ 0 := sub_ne_zero.mpr hzne
    have hy1 : ‖z - imaginaryPole k‖ < 1 := by simpa [dist_eq_norm] using hz
    rw [show 2 * z = 2 * imaginaryPole k + 2 * (z - imaginaryPole k) by ring,
      Complex.exp_add, exp_two_mul_imaginaryPole] at h0
    rcases Complex.exp_eq_one_iff.mp (by linear_combination -h0) with ⟨m', hm'⟩
    have hm0 : m' = 0 := by
      by_contra hm_ne
      have hm1 : (1 : ℝ) ≤ |(m' : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      have hnorm_eq := congrArg norm hm'
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at hnorm_eq
      nlinarith [Real.two_le_pi]
    apply hy0; rw [hm0, Int.cast_zero, zero_mul] at hm'
    exact (mul_eq_zero.mp hm').resolve_left two_ne_zero
  change ∀ᶠ z in 𝓝[≠] (imaginaryPole k), tanhIntegrand m n z = _
  rw [eventually_nhdsWithin_iff] at hexp_ne ⊢
  filter_upwards [hexp_ne, hsinhc_ne, hball] with z hexp hsinhc hz_ball hzne
  have hy : z - imaginaryPole k ≠ 0 := sub_ne_zero.mpr hzne
  have hz0 : z ≠ 0 := by
    intro h0; have hdist : ‖z - imaginaryPole k‖ < 1 := by simpa [dist_eq_norm] using hz_ball
    rw [h0, zero_sub, norm_neg] at hdist; linarith [norm_imaginaryPole_ge_one k]
  set y := z - imaginaryPole k
  have hexp2z : Complex.exp (2 * z) = -Complex.exp (2 * y) := by
    rw [show 2 * z = 2 * imaginaryPole k + 2 * y by simp [y]; ring,
      Complex.exp_add, exp_two_mul_imaginaryPole]; ring
  have hsinh_ne : Complex.sinh y ≠ 0 := by rw [← mul_sinhc y]; exact mul_ne_zero hy hsinhc
  have hsub_ne : Complex.exp y - Complex.exp (-y) ≠ 0 :=
    fun h0 ↦ hsinh_ne (by rw [Complex.sinh, h0, zero_div])
  have htanh : Complex.tanh z = Complex.cosh y / Complex.sinh y := by
    rw [complex_tanh_eq_exp_two_mul (hexp hzne), hexp2z, Complex.cosh, Complex.sinh,
      div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff _ hsub_ne]
    · have hexp_neg : Complex.exp y * Complex.exp (-y) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [show Complex.exp (2 * y) = Complex.exp y * Complex.exp y by rw [two_mul, Complex.exp_add],
        show (-(Complex.exp y * Complex.exp y) - 1) * (Complex.exp y - Complex.exp (-y)) =
          -(Complex.exp y * Complex.exp y * Complex.exp y) + Complex.exp (-y) by
            linear_combination Complex.exp y * hexp_neg,
        show (Complex.exp y + Complex.exp (-y)) * (-(Complex.exp y * Complex.exp y) + 1) =
          -(Complex.exp y * Complex.exp y * Complex.exp y) + Complex.exp (-y) by
            linear_combination -Complex.exp y * hexp_neg]
    · intro h0; apply hexp hzne; rw [hexp2z]; exact h0
  rw [tanhIntegrand_apply, htanh, show Complex.cosh y / Complex.sinh y =
      Complex.cosh y * (sinhc y)⁻¹ / y by rw [← mul_sinhc y]; field_simp [hy, hsinhc],
    div_pow, mul_pow, uFactor, vFactor, show y + imaginaryPole k = z by simp [y]]; ring
private lemma residue_tanhIntegrand_eq_taylorCoeff (m n : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole k) =
      taylorCoeff (m - 1) (fun y ↦ uFactor m y * vFactor m y * ((y + imaginaryPole k)⁻¹ ^ n)) := by
  set g : ℂ → ℂ := fun y ↦ uFactor m y * vFactor m y * ((y + imaginaryPole k)⁻¹ ^ n)
  have hg0 : AnalyticAt ℂ g 0 := ((analyticAt_uFactor m 0).mul (analyticAt_vFactor m)).mul
    ((analyticAt_id.add analyticAt_const).inv (by simpa using imaginaryPole_ne_zero k) |>.pow n)
  have hg_shift : AnalyticAt ℂ (fun z ↦ g (z - imaginaryPole k)) (imaginaryPole k) :=
    AnalyticAt.comp (g := g) (f := fun z : ℂ ↦ z - imaginaryPole k) (by simpa [sub_self] using hg0)
      ((differentiable_id.sub (differentiable_const _)).analyticAt _)
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  rw [TauCeti.Contour.residue_congr_nhdsNE (tanhIntegrand_add_imaginaryPole_eventuallyEq m n k),
    show (fun z ↦ g (z - imaginaryPole k) / (z - imaginaryPole k) ^ m) =
      fun z ↦ g (z - imaginaryPole k) / (z - imaginaryPole k) ^ ((m - 1) + 1) by
        ext z; rw [← hm_eq],
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_shift (m - 1),
    show iteratedDeriv (m - 1) (fun z ↦ g (z - imaginaryPole k)) (imaginaryPole k) =
      iteratedDeriv (m - 1) g 0 by
        simpa [sub_self] using
          congrFun (iteratedDeriv_comp_sub_const (m - 1) g (imaginaryPole k)) (imaginaryPole k),
    taylorCoeff]

/-! ### Negative binomial expansion and parity reduction -/

private lemma iteratedDeriv_inv_add_pow (n r : ℕ) {z₀ y : ℂ} (hy : y + z₀ ≠ 0) :
    iteratedDeriv r (fun w ↦ (w + z₀)⁻¹ ^ n) y =
      (r.factorial : ℂ) * (Ring.choose (-(n : ℤ)) r : ℂ) * (y + z₀)⁻¹ ^ (n + r) := by
  induction r generalizing n y with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hcongr : (deriv fun w ↦ (w + z₀)⁻¹ ^ n) =ᶠ[𝓝 y]
        fun w ↦ -((n : ℂ) * ((w + z₀)⁻¹ ^ (n + 1))) := by
      filter_upwards [(isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds hy]
        with w hw
      have hd : HasDerivAt (fun u : ℂ ↦ (u + z₀)⁻¹ ^ n)
          ((n : ℂ) * ((w + z₀)⁻¹ ^ (n - 1)) * (-1 / (w + z₀) ^ 2)) w :=
        (((hasDerivAt_id w).add_const z₀).inv hw).pow n
      rw [hd.deriv]; cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]; rw [div_eq_mul_inv, ← inv_pow,
          show ((n + 1 : ℕ) : ℂ) * (w + z₀)⁻¹ ^ n * (-1 * (w + z₀)⁻¹ ^ 2) =
            -(((n + 1 : ℕ) : ℂ) * ((w + z₀)⁻¹ ^ n * (w + z₀)⁻¹ ^ 2)) by ring, ← pow_add]
    rw [(hcongr.iteratedDeriv r).eq_of_nhds]
    change iteratedDeriv r (-fun w ↦ (n : ℂ) * ((w + z₀)⁻¹ ^ (n + 1))) y = _
    rw [iteratedDeriv_neg, iteratedDeriv_const_mul_field, ih (n + 1) hy]
    have habsC : ((r + 1 : ℕ) : ℂ) * Ring.choose (-((n : ℤ) : ℂ)) (r + 1) =
        -((n : ℤ) : ℂ) * Ring.choose (-(((n + 1 : ℕ) : ℤ) : ℂ)) r := by
      have h1 := Ring.choose_smul_choose (-((n : ℤ) : ℂ)) (by omega : 1 ≤ r + 1)
      simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
        Nat.add_sub_cancel] at h1
      rwa [show -((n : ℤ) : ℂ) - ((1 : ℕ) : ℂ) = -(((n + 1 : ℕ) : ℤ) : ℂ) by push_cast; ring] at h1
    have hC : ((r + 1).factorial : ℂ) * (Ring.choose (-(n : ℤ)) (r + 1) : ℂ) =
        -(n : ℂ) * ((r.factorial : ℂ) * (Ring.choose (-((n + 1 : ℕ) : ℤ)) r : ℂ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul,
        show ((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ) * Ring.choose (-((n : ℤ) : ℂ)) (r + 1) =
          (r.factorial : ℂ) * (((r + 1 : ℕ) : ℂ) * Ring.choose (-((n : ℤ) : ℂ)) (r + 1)) by ring,
        habsC]; push_cast; ring
    rw [show (y + z₀)⁻¹ ^ (n + 1 + r) = (y + z₀)⁻¹ ^ (n + (r + 1)) by congr 1; omega,
      show -((n : ℂ) * ((r.factorial : ℂ) * (Ring.choose (-((n + 1 : ℕ) : ℤ)) r : ℂ) *
        (y + z₀)⁻¹ ^ (n + (r + 1)))) = (-(n : ℂ) * ((r.factorial : ℂ) *
          (Ring.choose (-((n + 1 : ℕ) : ℤ)) r : ℂ))) * (y + z₀)⁻¹ ^ (n + (r + 1)) by ring, ← hC]
private lemma taylorCoeff_inv_add_pow (n r : ℕ) (k : ℤ) :
    taylorCoeff r (fun y ↦ (y + imaginaryPole k)⁻¹ ^ n) =
      (Ring.choose (-(n : ℤ)) r : ℂ) * (1 / imaginaryPole k ^ (n + r)) := by
  have hz : (0 : ℂ) + imaginaryPole k ≠ 0 := by simpa using imaginaryPole_ne_zero k
  rw [taylorCoeff, iteratedDeriv_inv_add_pow n r hz, zero_add, inv_pow, one_div]
  field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero]
private lemma residue_tanhIntegrand_eq_parity_sum (m n : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole k) =
      ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j % 2 = m % 2),
        (Ring.choose (-(n : ℤ)) (j - 1) : ℂ) * (1 / imaginaryPole k ^ (n + j - 1)) *
          taylorCoeff (m - j) (fun y ↦ uFactor m y * vFactor m y) := by
  rw [residue_tanhIntegrand_eq_taylorCoeff m n hm k]
  have huv : ContDiffAt ℂ (m - 1) (fun y ↦ uFactor m y * vFactor m y) 0 :=
    ((analyticAt_uFactor m 0).mul (analyticAt_vFactor m)).contDiffAt
  have hinv : ContDiffAt ℂ (m - 1) (fun y ↦ (y + imaginaryPole k)⁻¹ ^ n) 0 :=
    ((analyticAt_id.add analyticAt_const).inv (by simpa using imaginaryPole_ne_zero k)
      |>.pow n).contDiffAt
  rw [taylorCoeff_mul huv hinv, Nat.sub_add_cancel hm,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun i ↦ i % 2 = 0)]
  have hodd_sum : ∑ i ∈ (Finset.range m).filter (fun i ↦ ¬i % 2 = 0),
      taylorCoeff i (fun y ↦ uFactor m y * vFactor m y) *
        taylorCoeff (m - 1 - i) (fun y ↦ (y + imaginaryPole k)⁻¹ ^ n) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [taylorCoeff_eq_zero_of_even_odd (fun y ↦ by simp [uFactor, vFactor, sinhc_neg])
      (by have := (Finset.mem_filter.mp hi).2; omega), zero_mul]
  rw [hodd_sum, add_zero]
  refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
  · intro i hi; rcases Finset.mem_filter.mp hi with ⟨hir, hmod⟩
    have him : i < m := Finset.mem_range.mp hir
    rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ _
    have hi1 : i₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have hi2 : i₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
  · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjIcc, hmod⟩
    rcases Finset.mem_Icc.mp hjIcc with ⟨hj1, hjm⟩
    exact ⟨m - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro i hi; have him : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Nat.sub_sub_self him.le, taylorCoeff_inv_add_pow n (m - 1 - i) k]
    simp only [show m - 1 - i = m - i - 1 by omega, show n + (m - i) - 1 = n + (m - 1 - i) by omega]
    ring

/-! ### Maclaurin expansion of `U(y)` and `V(y)` up to order `m` -/

private lemma uFactor_eq_sum (m : ℕ) (y : ℂ) :
    uFactor m y = ∑ lam ∈ Finset.range (m + 1),
      (Nat.choose m lam : ℂ) * Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) / (2 : ℂ) ^ m := by
  rw [uFactor, Complex.cosh, add_comm (Complex.exp y), div_pow, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  have hlam_le : lam ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hlam)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
    show (lam : ℕ) * -y + (m - lam : ℕ) * y = ((m : ℤ) - 2 * (lam : ℤ)) * y by
      rw [Nat.cast_sub hlam_le]; push_cast; ring]; ring
private lemma one_sub_pow_mul_truncNegBinom (m N : ℕ) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ w : ℂ, (1 - w) ^ m *
      (∑ l ∈ Finset.range (N + 1), (-1 : ℂ) ^ l * (Ring.choose (-(m : ℤ)) l : ℂ) * w ^ l) =
        1 + w ^ (N + 1) * Q w := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 0, analyticAt_const, fun w ↦ ?_⟩
    rw [pow_zero, one_mul, mul_zero, add_zero, Finset.sum_range_succ']
    simp only [Nat.cast_zero, Int.cast_zero, neg_zero, Ring.choose_zero_succ, mul_zero,
      zero_mul, Finset.sum_const_zero, zero_add, Ring.choose_zero_right]; norm_num
  | succ m ih =>
    rcases ih with ⟨Qm, hQm, hQm_eq⟩
    refine ⟨fun w ↦ Qm w + (-1 : ℂ) ^ (N + 1) * (Ring.choose (-((m + 1 : ℕ) : ℤ)) N : ℂ) *
      (1 - w) ^ m, hQm.add (analyticAt_const.mul
        (((differentiable_const (1 : ℂ)).sub differentiable_id).analyticAt (0 : ℂ) |>.pow m)),
      fun w ↦ ?_⟩
    set S : ℕ → ℂ := fun k ↦
      ∑ l ∈ Finset.range (N + 1), (-1 : ℂ) ^ l * Ring.choose (-(k : ℂ)) l * w ^ l
    have hstep : (1 - w) * S (m + 1) =
        S m + w ^ (N + 1) * ((-1 : ℂ) ^ (N + 1) * Ring.choose (-((m + 1 : ℕ) : ℂ)) N) := by
      have hS1 : S (m + 1) = 1 + ∑ l ∈ Finset.range N,
          (-1 : ℂ) ^ (l + 1) * Ring.choose (-((m + 1 : ℕ) : ℂ)) (l + 1) * w ^ (l + 1) := by
        simp only [S, Finset.sum_range_succ', Ring.choose_zero_right]; norm_num; ring
      have hS2 : w * S (m + 1) =
          (∑ l ∈ Finset.range N, (-1 : ℂ) ^ l * Ring.choose (-((m + 1 : ℕ) : ℂ)) l * w ^ (l + 1)) +
          (-1 : ℂ) ^ N * Ring.choose (-((m + 1 : ℕ) : ℂ)) N * w ^ (N + 1) := by
        simp only [S, Finset.sum_range_succ, mul_add, Finset.mul_sum]
        congr 1; · refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
        · ring
      have hSm : S m = 1 + ∑ l ∈ Finset.range N,
          (-1 : ℂ) ^ (l + 1) * Ring.choose (-(m : ℂ)) (l + 1) * w ^ (l + 1) := by
        simp only [S, Finset.sum_range_succ', Ring.choose_zero_right]; norm_num; ring
      have hcombine : (∑ l ∈ Finset.range N,
          (-1 : ℂ) ^ (l + 1) * Ring.choose (-((m + 1 : ℕ) : ℂ)) (l + 1) * w ^ (l + 1)) -
        (∑ l ∈ Finset.range N, (-1 : ℂ) ^ l * Ring.choose (-((m + 1 : ℕ) : ℂ)) l * w ^ (l + 1)) =
        ∑ l ∈ Finset.range N,
          (-1 : ℂ) ^ (l + 1) * Ring.choose (-(m : ℂ)) (l + 1) * w ^ (l + 1) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hpascal : Ring.choose (-(m : ℂ)) (l + 1) =
            Ring.choose (-((m + 1 : ℕ) : ℂ)) l + Ring.choose (-((m + 1 : ℕ) : ℂ)) (l + 1) := by
          rw [← show -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) by push_cast; ring, Ring.choose_succ_succ]
        rw [hpascal, pow_succ]; ring
      rw [show (1 - w) * S (m + 1) = S (m + 1) - w * S (m + 1) by ring, hS2, hS1, hSm, pow_succ]
      linear_combination hcombine
    have hQm' : (1 - w) ^ m * S m = 1 + w ^ (N + 1) * Qm w := by simpa [S] using hQm_eq w
    simpa [S] using show (1 - w) ^ (m + 1) * S (m + 1) = 1 + w ^ (N + 1) *
      (Qm w + (-1 : ℂ) ^ (N + 1) * Ring.choose (-((m + 1 : ℕ) : ℂ)) N * (1 - w) ^ m) by
      rw [show (1 - w) ^ (m + 1) * S (m + 1) = (1 - w) ^ m * ((1 - w) * S (m + 1)) by ring,
        hstep, mul_add, hQm']; ring
private lemma exists_one_sub_sinhc_eq_sq_mul :
    ∃ W₁ : ℂ → ℂ, AnalyticAt ℂ W₁ 0 ∧ ∀ y : ℂ, 1 - sinhc y = y ^ 2 * W₁ y := by
  let W : ℂ → ℂ := fun y ↦ 1 - sinhc y
  have hdW0 : deriv W 0 = 0 := by
    have h1 := taylorCoeff_eq_zero_of_even_odd (f := fun y ↦ 1 - sinhc y) (i := 1)
      (fun y ↦ by simp [sinhc_neg]) (by norm_num)
    rwa [taylorCoeff, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  let W₀ : ℂ → ℂ := dslope W 0
  have hW₀0 : W₀ 0 = 0 := by simp [W₀, dslope_same, hdW0]
  refine ⟨dslope W₀ 0, (((analyticAt_const.sub (analyticAt_sinhc 0)).dslope 0)).dslope 0,
    fun y ↦ ?_⟩
  have h1 : y * W₀ y = W y := by simpa [W₀, W, sinhc_zero] using sub_smul_dslope W 0 y
  have h2 : y * dslope W₀ 0 y = W₀ y := by simpa [hW₀0] using sub_smul_dslope W₀ 0 y
  calc 1 - sinhc y = W y := rfl
    _ = y * (y * dslope W₀ 0 y) := by rw [← h1, h2]
    _ = y ^ 2 * dslope W₀ 0 y := by ring
private noncomputable def vApprox (m : ℕ) (y : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (m / 2 + 1), (-1 : ℂ) ^ l * (Ring.choose (-(m : ℤ)) l : ℂ) * (1 - sinhc y) ^ l
private lemma taylorCoeff_uFactor_mul_vFactor_eq_vApprox (m j : ℕ) (hj : j ≤ m) :
    taylorCoeff (m - j) (fun y ↦ uFactor m y * vFactor m y) =
      taylorCoeff (m - j) (fun y ↦ uFactor m y * vApprox m y) := by
  rcases one_sub_pow_mul_truncNegBinom m (m / 2) with ⟨Q, hQ, hQ_eq⟩
  rcases exists_one_sub_sinhc_eq_sq_mul with ⟨W₁, hW₁, hW₁_eq⟩
  have hsinhc_ne : ∀ᶠ y in 𝓝 (0 : ℂ), sinhc y ≠ 0 :=
    (analyticAt_sinhc 0).continuousAt.eventually_ne (by simp [sinhc_zero])
  have hdiff : (fun y ↦ uFactor m y * vApprox m y - uFactor m y * vFactor m y) =ᶠ[𝓝 0]
      fun y ↦ y ^ (2 * (m / 2 + 1)) *
        (uFactor m y * vFactor m y * W₁ y ^ (m / 2 + 1) * Q (1 - sinhc y)) := by
    filter_upwards [hsinhc_ne] with y hy
    have hrel := hQ_eq (1 - sinhc y); rw [show 1 - (1 - sinhc y) = sinhc y by ring] at hrel
    have hvv : sinhc y ^ m * vFactor m y = 1 := by
      rw [vFactor, ← mul_pow, mul_inv_cancel₀ hy, one_pow]
    have hmul : sinhc y ^ m * (vApprox m y - vFactor m y) =
        (1 - sinhc y) ^ (m / 2 + 1) * Q (1 - sinhc y) := by rw [mul_sub, vApprox, hrel, hvv]; ring
    calc uFactor m y * vApprox m y - uFactor m y * vFactor m y
        = uFactor m y * vFactor m y * (sinhc y ^ m * (vApprox m y - vFactor m y)) := by
          rw [← one_mul (uFactor m y * vApprox m y - uFactor m y * vFactor m y), ← hvv]; ring
      _ = y ^ (2 * (m / 2 + 1)) *
            (uFactor m y * vFactor m y * W₁ y ^ (m / 2 + 1) * Q (1 - sinhc y)) := by
          rw [hmul, hW₁_eq y, mul_pow, ← pow_mul]; ring
  have h1s : AnalyticAt ℂ (fun y : ℂ ↦ 1 - sinhc y) 0 :=
    ((differentiable_const (1 : ℂ)).analyticAt (0 : ℂ)).sub (analyticAt_sinhc (0 : ℂ))
  have hrem0 : taylorCoeff (m - j)
      (fun y ↦ uFactor m y * vApprox m y - uFactor m y * vFactor m y) = 0 := by
    rw [taylorCoeff_congr_nhds hdiff]; exact taylorCoeff_pow_mul_eq_zero (by omega)
      ((((analyticAt_uFactor m 0).mul (analyticAt_vFactor m)).mul (hW₁.pow _)).mul
        (AnalyticAt.comp (by simpa [sinhc_zero] using hQ : AnalyticAt ℂ Q ((1 : ℂ) - sinhc 0)) h1s))
  have huv_approx_cd : ContDiffAt ℂ (m - j) (fun y ↦ uFactor m y * vApprox m y) 0 :=
    ((analyticAt_uFactor m 0).mul (Finset.analyticAt_fun_sum _ fun l _ ↦
      (analyticAt_const.mul analyticAt_const).mul (h1s.pow l))).contDiffAt
  have huv_cd : ContDiffAt ℂ (m - j) (fun y ↦ uFactor m y * vFactor m y) 0 :=
    ((analyticAt_uFactor m 0).mul (analyticAt_vFactor m)).contDiffAt
  rw [show (fun y ↦ uFactor m y * vApprox m y) = fun y ↦ (uFactor m y * vFactor m y) +
      (uFactor m y * vApprox m y - uFactor m y * vFactor m y) by ext y; ring,
    taylorCoeff_add huv_cd (huv_approx_cd.sub huv_cd), hrem0, add_zero]
private lemma alt_sum_ring_choose (r : ℂ) (K : ℕ) :
    ∑ d ∈ Finset.range (K + 1), (-1 : ℂ) ^ d * Ring.choose r d =
      (-1 : ℂ) ^ K * Ring.choose (r - 1) K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : Ring.choose r (K + 1) = Ring.choose (r - 1) K + Ring.choose (r - 1) (K + 1) := by
      have h1 := Ring.choose_succ_succ (r - 1) K; rwa [sub_add_cancel] at h1
    rw [hpascal, pow_succ]; ring
private lemma sum_range_sum_range_succ_swap {α : Type*} [AddCommMonoid α] (N : ℕ)
    (f : ℕ → ℕ → α) :
    ∑ l ∈ Finset.range (N + 1), ∑ mu ∈ Finset.range (l + 1), f l mu =
      ∑ mu ∈ Finset.range (N + 1), ∑ l ∈ Finset.Ico mu (N + 1), f l mu := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : (∑ mu ∈ Finset.range (N + 1), ∑ l ∈ Finset.Ico mu (N + 1), f l mu) +
        ∑ mu ∈ Finset.range (N + 1), f (N + 1) mu =
        ∑ mu ∈ Finset.range (N + 1), ∑ l ∈ Finset.Ico mu (N + 1 + 1), f l mu := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun mu hmu ↦ ?_
      rw [Finset.sum_Ico_succ_top (by have := Finset.mem_range.mp hmu; omega : mu ≤ N + 1)]
    rw [Finset.sum_range_succ _ (N + 1), ih, Finset.sum_range_succ _ (N + 1), ← add_assoc,
      hsplit, ← Finset.sum_singleton (fun l ↦ f l (N + 1)) (N + 1),
      ← Nat.Ico_succ_singleton (N + 1), ← Finset.sum_range_succ _ (N + 1)]
private lemma vApprox_eq_sinhc_sum (m : ℕ) (y : ℂ) :
    vApprox m y = ∑ mu ∈ Finset.range (m / 2 + 1),
      (-1 : ℂ) ^ (m / 2 - mu) * (Ring.choose (-(m : ℤ)) mu : ℂ) *
        (Ring.choose (-(m : ℤ) - (mu : ℤ) - 1) (m / 2 - mu) : ℂ) * sinhc y ^ mu := by
  set N := m / 2
  have hexp : vApprox m y = ∑ l ∈ Finset.range (N + 1), ∑ mu ∈ Finset.range (l + 1),
      (-1 : ℂ) ^ (l - mu) * (Ring.choose (-(m : ℤ)) l : ℂ) * (Nat.choose l mu : ℂ) *
        sinhc y ^ mu := by
    simp only [vApprox]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hbin : (1 - sinhc y) ^ l =
        ∑ mu ∈ Finset.range (l + 1), (-1 : ℂ) ^ mu * (Nat.choose l mu : ℂ) * sinhc y ^ mu := by
      rw [sub_eq_add_neg, add_comm, add_pow]; refine Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    rw [hbin, Finset.mul_sum]; refine Finset.sum_congr rfl fun mu hmu ↦ ?_
    have hmule : mu ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmu)
    have hsign : (-1 : ℂ) ^ l * (-1 : ℂ) ^ mu = (-1 : ℂ) ^ (l - mu) := by
      rw [← pow_add, ← Nat.sub_add_cancel hmule,
        show l - mu + mu + mu = l - mu + 2 * mu by ring, pow_add, pow_mul]; norm_num
    rw [show (-1 : ℂ) ^ l * (Ring.choose (-(m : ℤ)) l : ℂ) *
      ((-1 : ℂ) ^ mu * (Nat.choose l mu : ℂ) * sinhc y ^ mu) =
      ((-1 : ℂ) ^ l * (-1 : ℂ) ^ mu) * (Ring.choose (-(m : ℤ)) l : ℂ) *
        (Nat.choose l mu : ℂ) * sinhc y ^ mu by ring, hsign]
  rw [hexp, sum_range_sum_range_succ_swap]; refine Finset.sum_congr rfl fun mu hmu ↦ ?_
  have hmuN : mu ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmu)
  have hinner : ∑ l ∈ Finset.Ico mu (N + 1), (-1 : ℂ) ^ (l - mu) *
      (Ring.choose (-(m : ℤ)) l : ℂ) * (Nat.choose l mu : ℂ) * sinhc y ^ mu =
      (Ring.choose (-(m : ℤ)) mu : ℂ) * sinhc y ^ mu * ∑ d ∈ Finset.range (N - mu + 1),
        (-1 : ℂ) ^ d * (Ring.choose (-(m : ℤ) - (mu : ℤ)) d : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun l _ ↦ l - mu) ?_ ?_ ?_ ?_
    · intro l hl; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hl; omega)
    · intro l₁ hl₁ l₂ hl₂ _
      have h1 := (Finset.mem_Ico.mp hl₁).1; have h2 := (Finset.mem_Ico.mp hl₂).1; omega
    · intro d hd; have hdN : d ≤ N - mu := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      exact ⟨mu + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl; have hmul : mu ≤ l := (Finset.mem_Ico.mp hl).1
      have habs : (Nat.choose l mu : ℂ) * (Ring.choose (-(m : ℤ)) l : ℂ) =
          (Ring.choose (-(m : ℤ)) mu : ℂ) * (Ring.choose (-(m : ℤ) - (mu : ℤ)) (l - mu) : ℂ) := by
        simpa [nsmul_eq_mul] using Ring.choose_smul_choose (-((m : ℤ) : ℂ)) hmul
      rw [show (-1 : ℂ) ^ (l - mu) * (Ring.choose (-(m : ℤ)) l : ℂ) * (Nat.choose l mu : ℂ) *
          sinhc y ^ mu = (-1 : ℂ) ^ (l - mu) * ((Nat.choose l mu : ℂ) *
            (Ring.choose (-(m : ℤ)) l : ℂ)) * sinhc y ^ mu by ring, habs]; ring
  rw [hinner, alt_sum_ring_choose]; ring
private lemma analyticAt_exp_const_mul (c : ℂ) : AnalyticAt ℂ (fun y ↦ Complex.exp (c * y)) 0 :=
  (Complex.differentiable_exp.comp ((differentiable_const c).mul differentiable_id)).analyticAt 0
private lemma taylorCoeff_exp_mul_sinhc_pow (m j lam mu : ℕ) (hj : j ≤ m) :
    taylorCoeff (m - j) (fun y ↦ Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) * sinhc y ^ mu) =
      ∑ nu ∈ Finset.range (mu + 1),
        (-1 : ℂ) ^ nu * (Nat.choose mu nu : ℂ) *
          (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℂ) ^ (m + mu - j) /
            ((2 : ℂ) ^ mu * (((m + mu - j).factorial : ℕ) : ℂ)) := by
  have han : AnalyticAt ℂ (fun y ↦ Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) * sinhc y ^ mu) 0 :=
    (analyticAt_exp_const_mul _).mul ((analyticAt_sinhc 0).pow mu)
  rw [← taylorCoeff_pow_mul (p := mu) han]
  have hfun : (fun y ↦ y ^ mu * (Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) * sinhc y ^ mu)) =
      fun y ↦ ∑ nu ∈ Finset.range (mu + 1),
        ((-1 : ℂ) ^ nu * (Nat.choose mu nu : ℂ) / (2 : ℂ) ^ mu) *
          Complex.exp (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ)) * y) := by
    ext y; rw [show y ^ mu * (Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) * sinhc y ^ mu) =
        Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) *
          (((-Complex.exp (-y)) + Complex.exp y) / 2) ^ mu by
      rw [show y ^ mu * (Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) * sinhc y ^ mu) =
        Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) * (y * sinhc y) ^ mu by rw [mul_pow]; ring,
        mul_sinhc, Complex.sinh]; ring, div_pow, add_pow, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun nu hnu ↦ ?_
    have hnule : nu ≤ mu := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnu)
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      show Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) *
        ((-1 : ℂ) ^ nu * Complex.exp ((nu : ℕ) * -y) *
          Complex.exp ((mu - nu : ℕ) * y) * (Nat.choose mu nu : ℂ) / (2 : ℂ) ^ mu) =
        ((-1 : ℂ) ^ nu * (Nat.choose mu nu : ℂ) / (2 : ℂ) ^ mu) *
          (Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) *
            (Complex.exp ((nu : ℕ) * -y) * Complex.exp ((mu - nu : ℕ) * y))) by ring,
      ← Complex.exp_add, ← Complex.exp_add,
      show ((m : ℤ) - 2 * (lam : ℤ)) * y + ((nu : ℕ) * -y + (mu - nu : ℕ) * y) =
        ((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ)) * y by
          rw [Nat.cast_sub hnule]; push_cast; ring]
  rw [hfun, taylorCoeff_sum (Finset.range (mu + 1)) (mu + (m - j))
    (fun nu y ↦ ((-1 : ℂ) ^ nu * (Nat.choose mu nu : ℂ) / (2 : ℂ) ^ mu) *
      Complex.exp (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ)) * y))
    fun _ _ ↦ (analyticAt_const.mul (analyticAt_exp_const_mul _)).contDiffAt]
  refine Finset.sum_congr rfl fun nu _ ↦ ?_
  rw [taylorCoeff_const_mul, taylorCoeff_exp_const_mul, show mu + (m - j) = m + mu - j by omega]
  push_cast; ring
private lemma ring_choose_neg_natCast (a b : ℕ) (ha : 1 ≤ a) :
    Ring.choose (-((a : ℤ) : ℂ)) b = (-1 : ℂ) ^ b * (Nat.choose (a + b - 1) b : ℂ) := by
  have hr : (a : ℂ) + (b : ℂ) - 1 = ((a + b - 1 : ℕ) : ℂ) := by
    exact_mod_cast (by omega : (a : ℤ) + (b : ℤ) - 1 = ((a + b - 1 : ℕ) : ℤ))
  simp only [Int.cast_natCast, Ring.choose_neg, Int.negOnePow_def, zpow_natCast, Units.smul_def,
    zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one, hr, Ring.choose_natCast]
private lemma neg_choose_mul_neg_choose_eq (m mu : ℕ) (hm : 1 ≤ m) (hmu : mu ≤ m / 2) :
    (-1 : ℂ) ^ (m / 2) * (Ring.choose (-(m : ℤ)) mu : ℂ) *
      (Ring.choose (-(m : ℤ) - (mu : ℤ) - 1) (m / 2 - mu) : ℂ) =
      (Nat.choose (m / 2) mu : ℂ) * (Nat.choose (m + m / 2) m : ℂ) *
        ((m : ℂ) / ((m : ℂ) + (mu : ℂ))) := by
  set N := m / 2
  have hc1 := ring_choose_neg_natCast m mu hm
  have hc2 : Ring.choose (-((m : ℤ) : ℂ) - ((mu : ℤ) : ℂ) - 1) (N - mu) =
      (-1 : ℂ) ^ (N - mu) * (Nat.choose (m + N) (N - mu) : ℂ) := by
    have hr1 : -((m : ℤ) : ℂ) - ((mu : ℤ) : ℂ) - 1 = -(((m + mu + 1 : ℕ) : ℤ) : ℂ) := by
      exact_mod_cast (by omega : -(m : ℤ) - (mu : ℤ) - 1 = -((m + mu + 1 : ℕ) : ℤ))
    rw [hr1, ring_choose_neg_natCast (m + mu + 1) (N - mu) (by omega),
      show m + mu + 1 + (N - mu) - 1 = m + N by omega]
  have hnat_id : (m + mu) * Nat.choose (m + mu - 1) mu * Nat.choose (m + N) (N - mu) =
      m * Nat.choose N mu * Nat.choose (m + N) m := by
    have habs : (m + mu) * Nat.choose (m + mu - 1) mu = m * Nat.choose (m + mu) mu := by
      refine Nat.mul_right_cancel (mul_pos (Nat.factorial_pos mu) (Nat.factorial_pos (m - 1))) ?_
      have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : mu ≤ m + mu - 1)
      have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : mu ≤ m + mu)
      rw [show m + mu - 1 - mu = m - 1 by omega] at hf1; rw [show m + mu - mu = m by omega] at hf2
      calc (m + mu) * Nat.choose (m + mu - 1) mu * (mu.factorial * (m - 1).factorial)
          = (m + mu) * (Nat.choose (m + mu - 1) mu * mu.factorial * (m - 1).factorial) := by ring
        _ = Nat.choose (m + mu) mu * mu.factorial * (m * (m - 1).factorial) := by
            rw [hf1, Nat.mul_factorial_pred (by omega), ← hf2, Nat.mul_factorial_pred (by omega)]
        _ = m * Nat.choose (m + mu) mu * (mu.factorial * (m - 1).factorial) := by ring
    have hsub : Nat.choose (m + N) (N - mu) * Nat.choose (m + mu) mu =
        Nat.choose (m + N) m * Nat.choose N mu := by
      refine Nat.mul_right_cancel (mul_pos (Nat.factorial_pos (N - mu))
        (mul_pos (Nat.factorial_pos mu) (Nat.factorial_pos m))) ?_
      have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : N - mu ≤ m + N)
      have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : mu ≤ m + mu)
      have hf3 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ m + N)
      rw [show m + N - (N - mu) = m + mu by omega] at hf1; rw [show m + mu - mu = m by omega] at hf2
      rw [show m + N - m = N by omega] at hf3
      calc Nat.choose (m + N) (N - mu) * Nat.choose (m + mu) mu *
            ((N - mu).factorial * (mu.factorial * m.factorial))
          = Nat.choose (m + N) (N - mu) * (N - mu).factorial *
              (Nat.choose (m + mu) mu * mu.factorial * m.factorial) := by ring
        _ = Nat.choose (m + N) m * m.factorial *
              (Nat.choose N mu * mu.factorial * (N - mu).factorial) := by
            rw [hf2, hf1, ← hf3, Nat.choose_mul_factorial_mul_factorial hmu]
        _ = Nat.choose (m + N) m * Nat.choose N mu *
              ((N - mu).factorial * (mu.factorial * m.factorial)) := by ring
    rw [habs, show m * Nat.choose (m + mu) mu * Nat.choose (m + N) (N - mu) =
      m * (Nat.choose (m + N) (N - mu) * Nat.choose (m + mu) mu) by ring, hsub]; ring
  have hnatC : ((m : ℂ) + (mu : ℂ)) * (Nat.choose (m + mu - 1) mu : ℂ) *
      (Nat.choose (m + N) (N - mu) : ℂ) =
      (m : ℂ) * (Nat.choose N mu : ℂ) * (Nat.choose (m + N) m : ℂ) := by exact_mod_cast hnat_id
  have hsign : (-1 : ℂ) ^ N * (-1 : ℂ) ^ mu * (-1 : ℂ) ^ (N - mu) = 1 := by
    rw [← pow_add, ← pow_add, show N + mu + (N - mu) = 2 * N by omega, pow_mul]; norm_num
  have hden : (m : ℂ) + (mu : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) + (mu : ℝ) := by positivity
    exact_mod_cast this.ne'
  rw [hc1, hc2, ← mul_div_assoc, eq_div_iff hden,
    show (-1 : ℂ) ^ N * ((-1 : ℂ) ^ mu * (Nat.choose (m + mu - 1) mu : ℂ)) *
      ((-1 : ℂ) ^ (N - mu) * (Nat.choose (m + N) (N - mu) : ℂ)) * ((m : ℂ) + (mu : ℂ)) =
      ((-1 : ℂ) ^ N * (-1 : ℂ) ^ mu * (-1 : ℂ) ^ (N - mu)) *
        (((m : ℂ) + (mu : ℂ)) * (Nat.choose (m + mu - 1) mu : ℂ) *
          (Nat.choose (m + N) (N - mu) : ℂ)) by ring, hsign, hnatC]; ring
private lemma taylorCoeff_uFactor_mul_vFactor (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) :
    taylorCoeff (m - j) (fun y ↦ uFactor m y * vFactor m y) =
      (Nat.choose (m + m / 2) m : ℂ) *
        ∑ lam ∈ Finset.range (m + 1), ∑ mu ∈ Finset.range (m / 2 + 1),
          ∑ nu ∈ Finset.range (mu + 1),
            (-1 : ℂ) ^ (mu + nu) * ((m : ℂ) / ((m : ℂ) + (mu : ℂ))) *
              (Nat.choose m lam : ℂ) * (Nat.choose (m / 2) mu : ℂ) * (Nat.choose mu nu : ℂ) *
              (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℂ) ^ (m + mu - j) /
                ((2 : ℂ) ^ (m + mu) * (((m + mu - j).factorial : ℕ) : ℂ)) := by
  rw [taylorCoeff_uFactor_mul_vFactor_eq_vApprox m j hj]
  have huv_eq : (fun y ↦ uFactor m y * vApprox m y) =
      fun y ↦ ∑ lam ∈ Finset.range (m + 1), ∑ mu ∈ Finset.range (m / 2 + 1),
        ((Nat.choose m lam : ℂ) / (2 : ℂ) ^ m *
          ((-1 : ℂ) ^ (m / 2 - mu) * (Ring.choose (-(m : ℤ)) mu : ℂ) *
            (Ring.choose (-(m : ℤ) - (mu : ℤ) - 1) (m / 2 - mu) : ℂ))) *
          (Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) * sinhc y ^ mu) := by
    ext y; rw [uFactor_eq_sum, vApprox_eq_sinhc_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mu _ ↦ by ring
  have hterm_cd : ∀ lam mu : ℕ, ContDiffAt ℂ (m - j)
      (fun y ↦ ((Nat.choose m lam : ℂ) / (2 : ℂ) ^ m *
        ((-1 : ℂ) ^ (m / 2 - mu) * (Ring.choose (-(m : ℤ)) mu : ℂ) *
          (Ring.choose (-(m : ℤ) - (mu : ℤ) - 1) (m / 2 - mu) : ℂ))) *
        (Complex.exp (((m : ℤ) - 2 * (lam : ℤ)) * y) * sinhc y ^ mu)) 0 := fun lam mu ↦
    (analyticAt_const.mul ((analyticAt_exp_const_mul _).mul
      ((analyticAt_sinhc 0).pow mu))).contDiffAt
  rw [huv_eq, taylorCoeff_sum (Finset.range (m + 1)) (m - j) _
    (fun lam _ ↦ ContDiffAt.sum fun mu _ ↦ hterm_cd lam mu), Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [taylorCoeff_sum (Finset.range (m / 2 + 1)) (m - j) _ (fun mu _ ↦ hterm_cd lam mu),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun mu hmu ↦ ?_
  have hmu_le : mu ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmu)
  rw [taylorCoeff_const_mul, taylorCoeff_exp_mul_sinhc_pow m j lam mu hj, Finset.mul_sum,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun nu _ ↦ ?_
  have h1 : (-1 : ℂ) ^ (m / 2 - mu) * (-1 : ℂ) ^ nu =
      (-1 : ℂ) ^ (m / 2) * (-1 : ℂ) ^ (mu + nu) := by
    rw [← pow_add (-1 : ℂ) (m / 2), show m / 2 + (mu + nu) = (m / 2 - mu) + nu + 2 * mu by omega,
      pow_add, pow_add, pow_mul]; norm_num
  have hbin : (-1 : ℂ) ^ (m / 2 - mu) * (-1 : ℂ) ^ nu * (Ring.choose (-(m : ℤ)) mu : ℂ) *
      (Ring.choose (-(m : ℤ) - (mu : ℤ) - 1) (m / 2 - mu) : ℂ) = (-1 : ℂ) ^ (mu + nu) *
      ((Nat.choose (m / 2) mu : ℂ) * (Nat.choose (m + m / 2) m : ℂ) *
        ((m : ℂ) / ((m : ℂ) + (mu : ℂ)))) := by
    rw [← neg_choose_mul_neg_choose_eq m mu hm hmu_le]
    linear_combination (Ring.choose (-(m : ℤ)) mu : ℂ) *
      (Ring.choose (-(m : ℤ) - (mu : ℤ) - 1) (m / 2 - mu) : ℂ) * h1
  rw [pow_add (2 : ℂ) m mu]
  linear_combination ((Nat.choose m lam : ℂ) * (Nat.choose mu nu : ℂ) *
    (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℂ) ^ (m + mu - j) /
      ((2 : ℂ) ^ m * (2 : ℂ) ^ mu * (((m + mu - j).factorial : ℕ) : ℂ))) * hbin

/-! ### Explicit residue formula and decay / summability -/

/-- Explicit quadruplicate-sum formula for the residue of `T_{m,n}(z) = tanh(z)^m / z^n` at
`z_k = (k - 1 / 2) * π * i` when `m ≥ n ≥ 2`. -/
theorem residue_tanhIntegrand_explicit (m n : ℕ) (hmn : n ≤ m) (hn : 2 ≤ n) (k : ℤ) :
    TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole k) =
      (Nat.choose (m + m / 2) m : ℂ) *
        ∑ j ∈ (Finset.Icc 1 m).filter (fun j ↦ j % 2 = m % 2),
          (Ring.choose (-(n : ℤ)) (j - 1) : ℂ) * (1 / imaginaryPole k ^ (n + j - 1)) *
            ∑ lam ∈ Finset.range (m + 1), ∑ mu ∈ Finset.range (m / 2 + 1),
              ∑ nu ∈ Finset.range (mu + 1),
                (-1 : ℂ) ^ (mu + nu) * ((m : ℂ) / ((m : ℂ) + (mu : ℂ))) *
                  (Nat.choose m lam : ℂ) * (Nat.choose (m / 2) mu : ℂ) * (Nat.choose mu nu : ℂ) *
                  (((m : ℤ) - 2 * (lam : ℤ) + (mu : ℤ) - 2 * (nu : ℤ) : ℤ) : ℂ) ^ (m + mu - j) /
                    ((2 : ℂ) ^ (m + mu) * (((m + mu - j).factorial : ℕ) : ℂ)) := by
  rw [residue_tanhIntegrand_eq_parity_sum m n (by omega) k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [taylorCoeff_uFactor_mul_vFactor m j (by omega)
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2]; ring
/-- Uniform `C / (k - 1 / 2)^2` upper bound on the residue norms of `T_{m,n}` at the imaginary
poles `z_k = (k - 1 / 2) * π * i` for `m ≥ n ≥ 2`. -/
theorem norm_residue_tanhIntegrand_le {m n : ℕ} (hmn : n ≤ m) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole k)‖ ≤
      C / ((k : ℝ) - 1 / 2) ^ 2 := by
  let S := (Finset.Icc 1 m).filter (fun j ↦ j % 2 = m % 2)
  let Q : ℕ → ℂ := fun j ↦ taylorCoeff (m - j) (fun y ↦ uFactor m y * vFactor m y)
  refine ⟨∑ j ∈ S, ‖(Ring.choose (-(n : ℤ)) (j - 1) : ℂ) * Q j‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun k ↦ ?_⟩
  rcases norm_imaginaryPole_eq k with ⟨hpole_norm, _⟩
  rw [residue_tanhIntegrand_eq_parity_sum m n (by omega) k]
  refine (norm_sum_le S _).trans ?_
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  have hpow_ge : ((k : ℝ) - 1 / 2) ^ 2 ≤ ‖imaginaryPole k‖ ^ (n + j - 1) := by
    have h1 := pow_le_pow_right₀ (norm_imaginaryPole_ge_one k) (by omega : 2 ≤ n + j - 1)
    rw [hpole_norm] at h1 ⊢; rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (by nlinarith [Real.two_le_pi]) 2).trans h1
  have hsq_pos : (0 : ℝ) < ((k : ℝ) - 1 / 2) ^ 2 := by
    have : 0 < |(k : ℝ) - 1 / 2| := by linarith
    rw [← sq_abs]; positivity
  rw [show ‖(Ring.choose (-(n : ℤ)) (j - 1) : ℂ) * (1 / imaginaryPole k ^ (n + j - 1)) * Q j‖ =
      ‖(Ring.choose (-(n : ℤ)) (j - 1) : ℂ) * Q j‖ / ‖imaginaryPole k‖ ^ (n + j - 1) by
    rw [norm_mul, norm_mul, norm_mul, one_div, norm_inv, norm_pow]; ring]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hsq_pos hpow_ge
/-- Summability of the upper-half-plane residues of `T_{m,n}(z)` over `k = 1, 2, ...` for
`m ≥ n ≥ 2`. -/
theorem summable_residue_tanhIntegrand {m n : ℕ} (hmn : n ≤ m) (hn : 2 ≤ n) :
    Summable (fun k : ℕ ↦
      TauCeti.Contour.residue (tanhIntegrand m n) (imaginaryPole ((k : ℤ) + 1))) := by
  rcases norm_residue_tanhIntegrand_le hmn hn with ⟨C, _, hC⟩
  refine Summable.of_norm_bounded
    (((Real.summable_one_div_nat_add_rpow (1 / 2 : ℝ) 2).mpr (by norm_num)).mul_left C) fun k ↦ ?_
  have hk := hC ((k : ℤ) + 1)
  rw [show (((k : ℤ) + 1 : ℤ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 by push_cast; ring] at hk
  rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2), Real.rpow_two, mul_one_div]
  exact hk

end Papers.arxiv_2310_19847
