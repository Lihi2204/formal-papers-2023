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

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Basic
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Winding

/-!
# Semicircular Contour Integration for Hyperbolic Tangent Integrals

This module formalizes Subsections A, B, and C of Li and Chu (`arXiv:2310.19847v1`, lines 500–594),
establishing the pole characterization of `T_{m,n}(z) = tanh(z)^m / z^n`, the removable
singularity extension at `z = 0`, the vanishing of the upper semicircular integrals along `C(ε)`
as `ε → 0⁺` and `C(π M)` as `M → ∞`, and the residue-sum limit formula (Lemma 1).

## Main declarations

- `exp_two_mul_add_one_eq_zero_iff`: characterization of the zeros of `exp (2 * z) + 1` as
  `imaginaryPole k = (k - 1 / 2) * π * i` (`k : ℤ`).
- `differentiableOn_tanhIntegrandExt`: holomorphicity of `tanhIntegrandExt m n` away from
  `{imaginaryPole k | k : ℤ}` for `n ≤ m`.
- `meromorphicAt_tanhIntegrand`, `residue_tanhIntegrandExt_eq`: meromorphicity of
  `tanhIntegrand m n` and equality of residues with `tanhIntegrandExt m n` at `imaginaryPole k`.
- `tendsto_tanhIntegrand_zero`, `tendsto_upperSemicircleIntegral_zero`: Subsection B small-arc
  limit `∫_{C(ε)} T_{m,n}(z) dz → 0` as `ε → 0⁺`.
- `norm_one_add_exp_two_mul_ge`, `tendsto_upperSemicircleIntegral_pi_mul_nat_zero`: Subsection C
  uniform denominator lower bound `1 - exp (-1) ≤ ‖1 + exp (2 * z)‖` on `‖z‖ = π M` and large-arc
  limit `∫_{C(π M)} T_{m,n}(z) dz → 0` as `M → ∞`.
- `halfDisc_contour_residue_tanhIntegrand`, `tendsto_sum_range_residue_tanhIntegrand`: finite-`M`
  half-disc residue formula and limiting identity `π * i * ∑_{k=1}^{M} Res(T_{m,n}, z_k) → J(m, n)`
  (Lemma 1).

## Source correspondence

In `main.tex` (`arXiv:2310.19847v1`):

- Subsection A (lines 500–546): `exp_two_mul_add_one_eq_zero_iff`,
  `differentiableOn_tanhIntegrandExt`, `meromorphicAt_tanhIntegrand`,
  `residue_tanhIntegrandExt_eq`, `halfDisc_contour_residue_tanhIntegrand`,
  `tendsto_sum_range_residue_tanhIntegrand` (Lemma 1).
- Subsection B (lines 548–565): `tendsto_tanhIntegrand_zero`,
  `tendsto_upperSemicircleIntegral_zero`.
- Subsection C (lines 567–594): `norm_one_add_exp_two_mul_ge`,
  `tendsto_upperSemicircleIntegral_pi_mul_nat_zero`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Filter TauCeti.Contour
open scoped Topology Interval Real

namespace Papers.arxiv_2310_19847

/-! ### Subsection A: Poles, Removable Singularity at Zero, and Meromorphicity -/

/-- The zeros of `exp (2 * z) + 1` in `ℂ` are precisely `imaginaryPole k = (k - 1 / 2) * π * i`
for `k : ℤ`. -/
theorem exp_two_mul_add_one_eq_zero_iff (z : ℂ) :
    Complex.exp (2 * z) + 1 = 0 ↔ ∃ k : ℤ, z = imaginaryPole k := by
  rw [add_eq_zero_iff_eq_neg, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [imaginaryPole_def]; push_cast; linear_combination (1 / 2 : ℂ) * hk
  · rintro ⟨k, rfl⟩
    refine ⟨k - 1, ?_⟩
    rw [imaginaryPole_def]; push_cast; ring

private lemma imaginaryPole_re (k : ℤ) : (imaginaryPole k).re = 0 := by rw [imaginaryPole_def]; simp

private lemma imaginaryPole_im (k : ℤ) :
    (imaginaryPole k).im = ((k : ℝ) - 1 / 2) * Real.pi := by rw [imaginaryPole_def]; simp

private lemma norm_imaginaryPole (k : ℤ) :
    ‖imaginaryPole k‖ = |((k : ℝ) - 1 / 2) * Real.pi| := by
  rw [← Complex.abs_im_eq_norm.mpr (imaginaryPole_re k), imaginaryPole_im]

private lemma imaginaryPole_ne_zero (k : ℤ) : imaginaryPole k ≠ 0 := by
  intro h
  have him : ((k : ℝ) - 1 / 2) * Real.pi = 0 := by rw [← imaginaryPole_im k, h, Complex.zero_im]
  rcases mul_eq_zero.mp him with hk | hpi
  · have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
    omega
  · exact Real.pi_ne_zero hpi

private lemma imaginaryPole_injective : Function.Injective imaginaryPole := by
  intro k₁ k₂ h
  have him : ((k₁ : ℝ) - 1 / 2) * Real.pi = ((k₂ : ℝ) - 1 / 2) * Real.pi := by
    rw [← imaginaryPole_im k₁, ← imaginaryPole_im k₂, h]
  exact Int.cast_injective (by linarith [mul_right_cancel₀ Real.pi_ne_zero him] : (k₁ : ℝ) = k₂)

private lemma isOpen_compl_imaginaryPoles : IsOpen {z : ℂ | ∀ k : ℤ, z ≠ imaginaryPole k} := by
  have heq : {z : ℂ | ∀ k : ℤ, z ≠ imaginaryPole k} = {z : ℂ | Complex.exp (2 * z) + 1 ≠ 0} := by
    ext z; simp [exp_two_mul_add_one_eq_zero_iff]
  rw [heq]
  exact isOpen_ne.preimage ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).add
    continuous_const)

private lemma differentiableOn_complex_tanh_compl_poles :
    DifferentiableOn ℂ Complex.tanh {z : ℂ | ∀ k : ℤ, z ≠ imaginaryPole k} := by
  intro z hz
  have hne : Complex.exp (2 * z) + 1 ≠ 0 := by
    rw [ne_eq, exp_two_mul_add_one_eq_zero_iff]; push Not; exact hz
  have heq : Complex.tanh =ᶠ[𝓝 z]
      fun w : ℂ ↦ (Complex.exp (2 * w) - 1) / (Complex.exp (2 * w) + 1) := by
    filter_upwards [isOpen_compl_imaginaryPoles.mem_nhds hz] with w hw
    apply complex_tanh_eq_exp_two_mul
    rw [ne_eq, exp_two_mul_add_one_eq_zero_iff]; push Not; exact hw
  have hdiv : DifferentiableAt ℂ
      (fun w : ℂ ↦ (Complex.exp (2 * w) - 1) / (Complex.exp (2 * w) + 1)) z :=
    DifferentiableAt.div
      ((Complex.differentiable_exp.differentiableAt.comp z (differentiableAt_id.const_mul 2)).sub
        (differentiableAt_const 1))
      ((Complex.differentiable_exp.differentiableAt.comp z (differentiableAt_id.const_mul 2)).add
        (differentiableAt_const 1)) hne
  exact (hdiv.congr_of_eventuallyEq heq).differentiableWithinAt

private lemma deriv_complex_tanh_zero : deriv Complex.tanh 0 = 1 := by
  have h0 : (0 : ℂ) ∈ {z : ℂ | ∀ k : ℤ, z ≠ imaginaryPole k} :=
    fun k hk ↦ imaginaryPole_ne_zero k hk.symm
  have heq : Complex.tanh =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ (Complex.exp (2 * w) - 1) / (Complex.exp (2 * w) + 1) := by
    filter_upwards [isOpen_compl_imaginaryPoles.mem_nhds h0] with w hw
    apply complex_tanh_eq_exp_two_mul
    rw [ne_eq, exp_two_mul_add_one_eq_zero_iff]; push Not; exact hw
  rw [heq.deriv_eq]
  have h2 : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
  have hdiv := ((h2.cexp).sub_const (1 : ℂ)).div ((h2.cexp).add_const (1 : ℂ))
    (by norm_num : Complex.exp (2 * (0 : ℂ)) + 1 ≠ 0)
  trans ((Complex.exp (2 * (0 : ℂ)) * 2 * (Complex.exp (2 * (0 : ℂ)) + 1) -
      (Complex.exp (2 * (0 : ℂ)) - 1) * (Complex.exp (2 * (0 : ℂ)) * 2)) /
    (Complex.exp (2 * (0 : ℂ)) + 1) ^ 2)
  · exact hdiv.deriv
  · norm_num

private lemma tanhIntegrandExt_eq_pow_mul_dslope {m n : ℕ} (hmn : n ≤ m) (z : ℂ) :
    tanhIntegrandExt m n z = z ^ (m - n) * (dslope Complex.tanh 0 z) ^ m := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [tanhIntegrandExt_zero, dslope_same, deriv_complex_tanh_zero, one_pow, mul_one]
    by_cases h : m = n
    · subst h; simp
    · have hpos : 0 < m - n := Nat.sub_pos_of_lt (lt_of_le_of_ne hmn (Ne.symm h))
      simp [h, zero_pow hpos.ne']
  · rw [tanhIntegrandExt_of_ne_zero m n hz, tanhIntegrand_apply]
    have hd : dslope Complex.tanh 0 z = Complex.tanh z / z := by
      rw [dslope_of_ne Complex.tanh hz, slope_def_field, sub_zero, Complex.tanh_zero, sub_zero]
    have hzpow : z ^ m = z ^ (m - n) * z ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [hd, div_pow, ← mul_div_assoc, hzpow, mul_div_mul_left _ _ (pow_ne_zero _ hz)]

private lemma analyticAt_dslope_complex_tanh_zero :
    AnalyticAt ℂ (dslope Complex.tanh 0) 0 := by
  have h0 : (0 : ℂ) ∈ {z : ℂ | ∀ k : ℤ, z ≠ imaginaryPole k} :=
    fun k hk ↦ imaginaryPole_ne_zero k hk.symm
  have hnhds : {z : ℂ | ∀ k : ℤ, z ≠ imaginaryPole k} ∈ 𝓝 (0 : ℂ) :=
    isOpen_compl_imaginaryPoles.mem_nhds h0
  exact ((Complex.differentiableOn_dslope hnhds).mpr
    differentiableOn_complex_tanh_compl_poles).analyticAt hnhds

/-- For `n ≤ m`, `tanhIntegrandExt m n` is holomorphic away from `{imaginaryPole k | k : ℤ}`,
resolving the removable singularity at `z = 0` via `tanh z = z * dslope Complex.tanh 0 z`. -/
theorem differentiableOn_tanhIntegrandExt (m n : ℕ) (hmn : n ≤ m) :
    DifferentiableOn ℂ (tanhIntegrandExt m n) {z : ℂ | ∀ k : ℤ, z ≠ imaginaryPole k} := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · have hfun : tanhIntegrandExt m n =
        fun w : ℂ ↦ w ^ (m - n) * (dslope Complex.tanh 0 w) ^ m :=
      funext (tanhIntegrandExt_eq_pow_mul_dslope hmn)
    rw [hfun]
    exact ((differentiableAt_id.pow (m - n)).mul
      (analyticAt_dslope_complex_tanh_zero.differentiableAt.pow m)).differentiableWithinAt
  · have hopen : IsOpen ({w : ℂ | ∀ k : ℤ, w ≠ imaginaryPole k} \ {0}) :=
      isOpen_compl_imaginaryPoles.sdiff isClosed_singleton
    have heq : tanhIntegrandExt m n =ᶠ[𝓝 z] tanhIntegrand m n := by
      filter_upwards [hopen.mem_nhds ⟨hz, hz0⟩] with w hw
      exact tanhIntegrandExt_of_ne_zero m n hw.2
    have hdiff : DifferentiableAt ℂ (tanhIntegrand m n) z := by
      rw [tanhIntegrand_def]
      exact ((differentiableOn_complex_tanh_compl_poles.differentiableAt
        (isOpen_compl_imaginaryPoles.mem_nhds hz)).pow m).div
        (differentiableAt_id.pow n) (pow_ne_zero n hz0)
    exact (hdiff.congr_of_eventuallyEq heq).differentiableWithinAt

private lemma analyticAt_complex_sinh (z : ℂ) : AnalyticAt ℂ Complex.sinh z := by
  have heq : Complex.sinh = fun w : ℂ ↦ (Complex.exp w - Complex.exp (-w)) / 2 := by
    ext w; rw [Complex.sinh]
  rw [heq]
  exact ((analyticAt_cexp.sub (analyticAt_cexp.comp analyticAt_id.neg)).div analyticAt_const
    two_ne_zero)

private lemma analyticAt_complex_cosh (z : ℂ) : AnalyticAt ℂ Complex.cosh z := by
  have heq : Complex.cosh = fun w : ℂ ↦ (Complex.exp w + Complex.exp (-w)) / 2 := by
    ext w; rw [Complex.cosh]
  rw [heq]
  exact ((analyticAt_cexp.add (analyticAt_cexp.comp analyticAt_id.neg)).div analyticAt_const
    two_ne_zero)

/-- `tanhIntegrand m n` is meromorphic at every `imaginaryPole k` (`k : ℤ`). -/
theorem meromorphicAt_tanhIntegrand (m n : ℕ) (k : ℤ) :
    MeromorphicAt (tanhIntegrand m n) (imaginaryPole k) := by
  rw [tanhIntegrand_def]
  have htanh : Complex.tanh = fun w : ℂ ↦ Complex.sinh w / Complex.cosh w :=
    funext Complex.tanh_eq_sinh_div_cosh
  rw [htanh]
  refine (((analyticAt_complex_sinh (imaginaryPole k)).meromorphicAt.div
    (analyticAt_complex_cosh (imaginaryPole k)).meromorphicAt).pow m).div ?_
  exact (analyticAt_id.pow n).meromorphicAt

/-- `tanhIntegrandExt m n` and `tanhIntegrand m n` have the same residue at `imaginaryPole k`. -/
theorem residue_tanhIntegrandExt_eq (m n : ℕ) (k : ℤ) :
    residue (tanhIntegrandExt m n) (imaginaryPole k) =
      residue (tanhIntegrand m n) (imaginaryPole k) := by
  apply residue_congr_nhdsNE
  have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] (imaginaryPole k) :=
    nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (imaginaryPole_ne_zero k))
  filter_upwards [hmem] with z hz
  exact tanhIntegrandExt_of_ne_zero m n hz

/-! ### Subsection B: Small Semicircular Contour Limit (`C(ε)`, `ε → 0⁺`) -/

/-- For `n ≤ m`, `tanhIntegrand m n z → 1` (if `m = n`) or `0` (if `m > n`) as `z → 0`, `z ≠ 0`. -/
theorem tendsto_tanhIntegrand_zero {m n : ℕ} (hmn : n ≤ m) :
    Tendsto (tanhIntegrand m n) (nhdsWithin 0 {0}ᶜ) (nhds (if m = n then 1 else 0)) := by
  have hcont : ContinuousAt (tanhIntegrandExt m n) 0 :=
    (differentiableOn_tanhIntegrandExt m n hmn 0
      (fun k hk ↦ imaginaryPole_ne_zero k hk.symm)).differentiableAt
        (isOpen_compl_imaginaryPoles.mem_nhds
          (fun k hk ↦ imaginaryPole_ne_zero k hk.symm)) |>.continuousAt
  have ht := hcont.tendsto
  rw [tanhIntegrandExt_zero] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact tanhIntegrandExt_of_ne_zero m n hz

/-- **Subsection B (`\lim_{\varepsilon \to 0} \int_{C(\varepsilon)} T_{m,n}(z)\,dz = 0`).**
For `n ≤ m`, the upper semicircular integral of `tanhIntegrand m n` shrinks to `0` as `r → 0⁺`. -/
theorem tendsto_upperSemicircleIntegral_zero {m n : ℕ} (hmn : n ≤ m) :
    Tendsto (fun r : ℝ ↦ upperSemicircleIntegral r (tanhIntegrand m n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set L : ℂ := if m = n then 1 else 0
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_tanhIntegrand_zero hmn) 1
    zero_lt_one
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hCpos : 0 < (‖L‖ + 1) * Real.pi := by positivity
  have hmem : Set.Ioo (0 : ℝ) (min δ (ε / ((‖L‖ + 1) * Real.pi))) ∈
      nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds (lt_min hδpos (div_pos hε hCpos)))
  filter_upwards [hmem] with r hr
  have hrδ : r < δ := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hrε : r < ε / ((‖L‖ + 1) * Real.pi) := lt_of_lt_of_le hr.2 (min_le_right _ _)
  rw [dist_zero_right, upperSemicircleIntegral_def]
  have hle : ‖∫ θ in (0 : ℝ)..Real.pi,
      tanhIntegrand m n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      ((‖L‖ + 1) * r) * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hnorm_exp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I θ
    have hnorm_z : ‖z‖ = r := by
      simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, hnorm_exp]
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm_z; linarith [hr.1]
    have hdist : dist z 0 < δ := by rw [dist_zero_right, hnorm_z]; exact hrδ
    have hf : ‖tanhIntegrand m n z‖ ≤ ‖L‖ + 1 := by
      have h1 := (hδ hz0 hdist).le
      have h2 : ‖tanhIntegrand m n z‖ - ‖L‖ ≤ dist (tanhIntegrand m n z) L := by
        rw [dist_eq_norm]; exact norm_sub_norm_le _ _
      linarith
    have hjac : ‖(r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, hnorm_exp]
    rw [norm_mul, hjac]
    exact mul_le_mul_of_nonneg_right hf hr.1.le
  rw [abs_of_pos (sub_pos.mpr Real.pi_pos), sub_zero] at hle
  have hprod : ((‖L‖ + 1) * Real.pi) * r < ε := (lt_div_iff₀' hCpos).mp hrε
  linarith [show ((‖L‖ + 1) * r) * Real.pi = ((‖L‖ + 1) * Real.pi) * r by ring]

/-! ### Subsection C: Large Semicircular Contour Limit (`C(π M)`, `M → ∞`) -/

/-- **Subsection C uniform denominator lower bound.** On any circle `‖z‖ = π * M` (`1 ≤ M : ℕ`),
`1 - exp (-1) ≤ ‖1 + exp (2 * z)‖`. -/
theorem norm_one_add_exp_two_mul_ge {M : ℕ} (hM : 1 ≤ M) {z : ℂ} (hz : ‖z‖ = Real.pi * M) :
    1 - Real.exp (-1) ≤ ‖1 + Complex.exp (2 * z)‖ := by
  set w : ℂ := 2 * z
  have hw_norm : ‖w‖ = 2 * Real.pi * M := by simp [w, hz, mul_assoc]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hw_ge6 : (6 : ℝ) < ‖w‖ := by nlinarith
  by_cases hre : 1 ≤ |w.re|
  · rcases le_abs.mp hre with hpos | hneg
    · have hexp_ge : (2 : ℝ) ≤ ‖Complex.exp w‖ := by
        rw [Complex.norm_exp]
        calc
          (2 : ℝ) = 1 + 1 := by norm_num
          _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          _ ≤ Real.exp w.re := Real.exp_le_exp.mpr hpos
      have htri : ‖Complex.exp w‖ - ‖(1 : ℂ)‖ ≤ ‖1 + Complex.exp w‖ := by
        simpa [add_comm] using norm_sub_norm_le (Complex.exp w) (-1 : ℂ)
      have hexp_neg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      simp only [norm_one] at htri
      linarith
    · have hw_le : w.re ≤ -1 := by linarith
      have hexp_le : ‖Complex.exp w‖ ≤ Real.exp (-1) := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hw_le
      have htri : ‖(1 : ℂ)‖ - ‖Complex.exp w‖ ≤ ‖1 + Complex.exp w‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (-Complex.exp w)
      simp only [norm_one] at htri
      linarith
  · push Not at hre
    have hre_sq : w.re ^ 2 < 1 := by nlinarith [abs_nonneg w.re, sq_abs w.re]
    have hsq : w.re ^ 2 + w.im ^ 2 = (2 * Real.pi * M) ^ 2 := by
      have hnsq := Complex.normSq_add_mul_I w.re w.im
      rw [Complex.re_add_im, Complex.normSq_eq_norm_sq, hw_norm] at hnsq
      exact hnsq.symm
    have him_lo : 2 * Real.pi * M - 1 < |w.im| := by
      have h1 : (2 * Real.pi * M - 1) ^ 2 < |w.im| ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg w.im]
    have him_hi : |w.im| ≤ 2 * Real.pi * M := by
      have h1 : |w.im| ^ 2 ≤ (2 * Real.pi * M) ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg w.im]
    set α : ℝ := |w.im| - (M : ℝ) * (2 * Real.pi)
    have hα_abs : |α| ≤ Real.pi / 3 := by rw [abs_le]; constructor <;> linarith
    have hcos_eq : Real.cos w.im = Real.cos |α| := by
      have h1 : Real.cos w.im = Real.cos |w.im| := (Real.cos_abs w.im).symm
      have h2 : |w.im| = α + (M : ℝ) * (2 * Real.pi) := by simp [α]
      rw [h1, h2, (Real.cos_periodic.nat_mul M) α, Real.cos_abs]
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos w.im := by
      rw [hcos_eq, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) (by linarith) hα_abs
    have hnorm_sq : (1 : ℝ) ≤ ‖1 + Complex.exp w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.exp_re, Complex.add_im, Complex.one_im,
        Complex.exp_im, zero_add]
      have hpyth : Real.cos w.im ^ 2 + Real.sin w.im ^ 2 = 1 := Real.cos_sq_add_sin_sq w.im
      have hexp_pos : 0 < Real.exp w.re := Real.exp_pos w.re
      have h_id : (1 + Real.exp w.re * Real.cos w.im) * (1 + Real.exp w.re * Real.cos w.im) +
          Real.exp w.re * Real.sin w.im * (Real.exp w.re * Real.sin w.im) =
          1 + 2 * Real.exp w.re * Real.cos w.im +
            Real.exp w.re ^ 2 * (Real.cos w.im ^ 2 + Real.sin w.im ^ 2) := by ring
      rw [h_id, hpyth, mul_one]
      nlinarith [sq_nonneg (Real.exp w.re)]
    have hnorm_ge_one : (1 : ℝ) ≤ ‖1 + Complex.exp w‖ := by
      nlinarith [norm_nonneg (1 + Complex.exp w)]
    linarith [Real.exp_pos (-1)]

/-- **Subsection C (`\lim_{M \to \infty} \int_{C(\pi M)} T_{m,n}(z)\,dz = 0`).**
For `m ≥ n ≥ 2`, the upper semicircular integral of `tanhIntegrand m n` along `C(π M)` tends to
`0` as `M → ∞`. -/
theorem tendsto_upperSemicircleIntegral_pi_mul_nat_zero {m n : ℕ} (hmn : n ≤ m) (hn : 2 ≤ n) :
    Tendsto (fun M : ℕ ↦ upperSemicircleIntegral (Real.pi * M) (tanhIntegrand m n))
      atTop (nhds 0) := by
  have _ := hmn
  set c : ℝ := 1 - Real.exp (-1)
  have hcpos : 0 < c := by
    have : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    simp only [Real.exp_zero] at this
    linarith
  set B : ℝ := (1 + 2 / c) ^ m
  have hBnonneg : 0 ≤ B := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (B / ε)
  filter_upwards [eventually_ge_atTop (max 1 N)] with M hM
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 N) hM
  have hMN : N ≤ M := le_trans (le_max_right 1 N) hM
  set R : ℝ := Real.pi * M
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpos : 0 < R := mul_pos Real.pi_pos hMpos
  have hRge1 : 1 ≤ R := by
    have : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    nlinarith
  rw [dist_zero_right, upperSemicircleIntegral_def]
  have hle : ‖∫ θ in (0 : ℝ)..Real.pi,
      tanhIntegrand m n ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      (B / R ^ (n - 1)) * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    set z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hnorm_exp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I θ
    have hnorm_z : ‖z‖ = R := by
      simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos, hnorm_exp]
    have hden_ge : c ≤ ‖Complex.exp (2 * z) + 1‖ := by
      rw [add_comm]; exact norm_one_add_exp_two_mul_ge hM1 hnorm_z
    have hden_ne : Complex.exp (2 * z) + 1 ≠ 0 := by
      intro h; rw [h, norm_zero] at hden_ge; linarith
    have hquot : ‖(Complex.exp (2 * z) - 1) / (Complex.exp (2 * z) + 1)‖ ≤ 1 + 2 / c := by
      have hsplit : (Complex.exp (2 * z) - 1) / (Complex.exp (2 * z) + 1) =
          1 - 2 / (Complex.exp (2 * z) + 1) := by
        field_simp [hden_ne]; ring
      rw [hsplit]
      calc
        ‖(1 : ℂ) - 2 / (Complex.exp (2 * z) + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) / (Complex.exp (2 * z) + 1)‖ := norm_sub_le _ _
        _ = 1 + 2 / ‖Complex.exp (2 * z) + 1‖ := by simp
        _ ≤ 1 + 2 / c := by gcongr
    have hf : ‖tanhIntegrand m n z‖ ≤ B / R ^ n := by
      rw [tanhIntegrand_eq_exp m n hden_ne, norm_mul, norm_div, norm_one, norm_pow, norm_pow,
        hnorm_z, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hquot m)
        (pow_nonneg hRpos.le n)
    have hjac : ‖(R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos, hnorm_exp]
    rw [norm_mul, hjac]
    have hpow_split : R ^ n = R ^ (n - 1) * R := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    calc
      ‖tanhIntegrand m n z‖ * R ≤ (B / R ^ n) * R :=
        mul_le_mul_of_nonneg_right hf hRpos.le
      _ = B / R ^ (n - 1) := by
        rw [hpow_split]; field_simp [pow_ne_zero _ hRpos.ne', hRpos.ne']
  rw [abs_of_pos (sub_pos.mpr Real.pi_pos), sub_zero] at hle
  have hpow_ge : R ≤ R ^ (n - 1) := le_self_pow₀ hRge1 (by omega : n - 1 ≠ 0)
  calc
    ‖∫ θ in (0 : ℝ)..Real.pi,
        tanhIntegrand m n ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))‖
      ≤ (B / R ^ (n - 1)) * Real.pi := hle
    _ ≤ (B / R) * Real.pi :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hBnonneg hRpos hpow_ge) Real.pi_pos.le
    _ = B / (M : ℝ) := by simp only [R]; field_simp [Real.pi_ne_zero, hMpos.ne']
    _ < ε := by
      rw [div_lt_iff₀ hMpos]
      have hNM : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hMN
      have hBN : B < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith

/-! ### Finite-`M` Half-Disc Contour Residue Formula and Limit (Lemma 1) -/

private lemma imaginaryPole_succ_im_pos (k : ℕ) :
    0 < (imaginaryPole ((k : ℤ) + 1)).im := by
  rw [imaginaryPole_im]; push_cast
  exact mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) Real.pi_pos

private lemma norm_imaginaryPole_succ_lt {k M : ℕ} (hk : k < M) :
    ‖imaginaryPole ((k : ℤ) + 1)‖ < Real.pi * M := by
  rw [norm_imaginaryPole]; push_cast
  have hpos : 0 < ((k : ℝ) + 1 - 1 / 2) * Real.pi :=
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) Real.pi_pos
  rw [abs_of_pos hpos]
  have hkM : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk
  nlinarith [Real.pi_pos]

private lemma imaginaryPole_in_upperHalfDisc_iff (M : ℕ) (k : ℤ) :
    (0 < (imaginaryPole k).im ∧ ‖imaginaryPole k‖ < Real.pi * M) ↔
      ∃ j ∈ Finset.range M, imaginaryPole ((j : ℤ) + 1) = imaginaryPole k := by
  constructor
  · rintro ⟨him, hnorm⟩
    rw [imaginaryPole_im] at him
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) - 1 / 2 := (mul_pos_iff_of_pos_right Real.pi_pos).mp him
      have : (1 : ℤ) ≤ 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ 2 * (k : ℝ))
      omega
    rw [norm_imaginaryPole, abs_of_pos him] at hnorm
    have hkM : k ≤ M := by
      have : (k : ℝ) - 1 / 2 < (M : ℝ) :=
        lt_of_mul_lt_mul_right (by linarith : ((k : ℝ) - 1 / 2) * Real.pi < (M : ℝ) * Real.pi)
          Real.pi_pos.le
      have : (2 * k : ℤ) < 2 * (M : ℤ) + 1 := by
        exact_mod_cast (by linarith : (2 * k : ℝ) < (2 * M + 1 : ℝ))
      omega
    refine ⟨(k - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    congr 1; omega
  · rintro ⟨j, hj, hjeq⟩
    rw [← hjeq]
    exact ⟨imaginaryPole_succ_im_pos j, norm_imaginaryPole_succ_lt (Finset.mem_range.mp hj)⟩

/-- Finite-`M` half-disc residue identity for `tanhIntegrandExt m n` (`1 ≤ M`, `n ≤ m`). -/
theorem halfDisc_contour_residue_tanhIntegrand {m n : ℕ} (hmn : n ≤ m) {M : ℕ} (hM : 1 ≤ M) :
    (∫ t in (-(Real.pi * M))..(Real.pi * M), tanhIntegrandExt m n (t : ℂ)) +
        upperSemicircleIntegral (Real.pi * M) (tanhIntegrand m n) =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ k ∈ Finset.range M,
          residue (tanhIntegrand m n) (imaginaryPole ((k : ℤ) + 1)) := by
  set R : ℝ := Real.pi * M
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpos : 0 < R := mul_pos Real.pi_pos hMpos
  set S : Finset ℂ := (Finset.range M).image (fun k : ℕ ↦ imaginaryPole ((k : ℤ) + 1))
  set U : Set ℂ := {z : ℂ | ∀ k : ℤ, z ≠ imaginaryPole k} ∪ ⋃ s ∈ S, Metric.ball s 1
  have hU_open : IsOpen U :=
    isOpen_compl_imaginaryPoles.union (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hS_upper : ∀ s ∈ S, 0 < s.im ∧ ‖s‖ < R := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
    exact ⟨imaginaryPole_succ_im_pos k, norm_imaginaryPole_succ_lt (Finset.mem_range.mp hk)⟩
  have hU_diff_S : U \ (S : Set ℂ) = {z : ℂ | ∀ k : ℤ, z ≠ imaginaryPole k} := by
    ext z
    simp only [U, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, exists_prop, Finset.mem_coe,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h_in | ⟨s, hsS, hball⟩, hzS⟩ k hk
      · exact h_in k hk
      · rcases Finset.mem_image.mp hsS with ⟨j, _, rfl⟩
        have hne : k ≠ (j : ℤ) + 1 := fun heq ↦ by apply hzS; rw [hk, heq]; exact hsS
        have hdist : ‖imaginaryPole k - imaginaryPole ((j : ℤ) + 1)‖ < 1 := by
          simpa [dist_eq_norm, hk] using hball
        have hdiff : |(k : ℝ) - ((j : ℤ) + 1 : ℤ)| * Real.pi < 1 := by
          have him : (imaginaryPole k - imaginaryPole ((j : ℤ) + 1)).im =
              ((k : ℝ) - ((j : ℤ) + 1 : ℤ)) * Real.pi := by
            simp only [Complex.sub_im, imaginaryPole_im]; ring
          have hre : (imaginaryPole k - imaginaryPole ((j : ℤ) + 1)).re = 0 := by
            simp [imaginaryPole_re]
          rw [← Complex.abs_im_eq_norm.mpr hre, him, abs_mul, abs_of_pos Real.pi_pos] at hdist
          exact hdist
        have hge1 : (1 : ℝ) ≤ |(k : ℝ) - ((j : ℤ) + 1 : ℤ)| := by
          have : (1 : ℤ) ≤ |k - ((j : ℤ) + 1)| := Int.one_le_abs (sub_ne_zero.mpr hne)
          exact_mod_cast this
        nlinarith [Real.pi_gt_three]
    · intro h
      refine ⟨Or.inl h, fun hzS ↦ ?_⟩
      rcases Finset.mem_image.mp hzS with ⟨j, _, rfl⟩
      exact h ((j : ℤ) + 1) rfl
  have hsub : {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R} ⊆ U := by
    intro z hz
    by_cases hpole : ∀ k : ℤ, z ≠ imaginaryPole k
    · exact Or.inl hpole
    · push Not at hpole
      rcases hpole with ⟨k, rfl⟩
      have him_ne : (imaginaryPole k).im ≠ 0 := by
        rw [imaginaryPole_im]
        refine mul_ne_zero ?_ Real.pi_ne_zero
        intro h0
        have : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
        omega
      have hnorm_ne : ‖imaginaryPole k‖ ≠ R := by
        have him_pos : 0 < ((k : ℝ) - 1 / 2) * Real.pi := by
          rw [← imaginaryPole_im]; exact lt_of_le_of_ne hz.1 him_ne.symm
        rw [norm_imaginaryPole, abs_of_pos him_pos]
        intro heq
        have : (2 * k - 1 : ℝ) * Real.pi = (2 * M : ℝ) * Real.pi := by linarith
        have : (2 * k - 1 : ℤ) = 2 * (M : ℤ) := by
          exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero this
        omega
      have hmemS : imaginaryPole k ∈ S := by
        rcases (imaginaryPole_in_upperHalfDisc_iff M k).mp
          ⟨lt_of_le_of_ne hz.1 him_ne.symm, lt_of_le_of_ne hz.2 hnorm_ne⟩ with ⟨j, hj, hjeq⟩
        exact Finset.mem_image.mpr ⟨j, hj, hjeq⟩
      exact Or.inr (Set.mem_biUnion hmemS (Metric.mem_ball_self zero_lt_one))
  have hγU : ∀ t ∈ Set.uIcc (-R) (R + Real.pi), halfDiscBoundary R t ∈ U := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    exact hsub ⟨im_halfDiscBoundary_nonneg hRpos.le ht.2, norm_halfDiscBoundary_le hRpos.le ht.1⟩
  have hoff : ∀ t ∈ Set.uIcc (-R) (R + Real.pi), halfDiscBoundary R t ∉ (S : Set ℂ) := by
    intro t _ htS
    obtain ⟨him, hnorm⟩ := hS_upper _ (Finset.mem_coe.mp htS)
    exact halfDiscBoundary_ne_of_im_pos_of_norm_lt him hnorm t rfl
  have hnull : IsNullHomologous (halfDiscBoundary R) (-R) (R + Real.pi) U := by
    rw [isNullHomologous_iff]
    intro w hw
    have hw_not : ¬ (0 ≤ w.im ∧ ‖w‖ ≤ R) := fun h ↦ hw (hsub h)
    by_cases him : w.im < 0
    · exact windingNumber_halfDiscBoundary_eq_zero_of_im_neg hRpos him
    · push Not at him
      have hnorm : R < ‖w‖ := lt_of_not_ge fun hle ↦ hw_not ⟨him, hle⟩
      exact windingNumber_halfDiscBoundary_eq_zero_of_lt_norm hRpos hnorm
  have hf_diff : DifferentiableOn ℂ (tanhIntegrandExt m n) (U \ (S : Set ℂ)) := by
    rw [hU_diff_S]; exact differentiableOn_tanhIntegrandExt m n hmn
  have hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt (tanhIntegrandExt m n) s := by
    intro s hs _
    rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩
    refine (meromorphicAt_tanhIntegrand m n ((k : ℤ) + 1)).congr ?_
    have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] (imaginaryPole ((k : ℤ) + 1)) :=
      nhdsWithin_le_nhds
        (isOpen_compl_singleton.mem_nhds (imaginaryPole_ne_zero ((k : ℤ) + 1)))
    filter_upwards [hmem] with z hz
    exact (tanhIntegrandExt_of_ne_zero m n hz).symm
  have hres := classicalResidueTheorem_nullHomologous hU_open hf_diff hmero
    (isPwC1ImmersionOn_halfDiscBoundary hRpos).isPiecewiseC1On
    hγU ((halfDiscBoundary_left hRpos.le).trans (halfDiscBoundary_right R).symm) hoff hnull
  have hcont : ContinuousOn (fun t ↦ tanhIntegrandExt m n (halfDiscBoundary R t))
      (Set.uIcc (-R) (R + Real.pi)) := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    refine hf_diff.continuousOn.comp (continuous_halfDiscBoundary R).continuousOn fun t ht ↦ ?_
    have htu : t ∈ Set.uIcc (-R) (R + Real.pi) := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact ht
    exact ⟨hγU t htu, hoff t htu⟩
  have hpc1 := (isPwC1ImmersionOn_halfDiscBoundary hRpos).isPiecewiseC1On
  have hint_pc1 := hpc1.intervalIntegrable_deriv.continuousOn_mul hcont
  have hsub1 : Set.uIcc (-R) R ⊆ Set.uIcc (-R) (R + Real.pi) :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hsub2 : Set.uIcc R (R + Real.pi) ⊆ Set.uIcc (-R) (R + Real.pi) :=
    Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
      Set.right_mem_uIcc
  have hsplit : (∫ t in (-R)..(R + Real.pi),
      deriv (halfDiscBoundary R) t • tanhIntegrandExt m n (halfDiscBoundary R t)) =
      (∫ t in (-R)..R, tanhIntegrandExt m n (t : ℂ)) +
        upperSemicircleIntegral R (tanhIntegrand m n) := by
    have hcomm : (∫ t in (-R)..(R + Real.pi),
        deriv (halfDiscBoundary R) t • tanhIntegrandExt m n (halfDiscBoundary R t)) =
        (∫ t in (-R)..(R + Real.pi),
          tanhIntegrandExt m n (halfDiscBoundary R t) * deriv (halfDiscBoundary R) t) :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [hcomm, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_pc1.mono_set hsub1) (hint_pc1.mono_set hsub2)]
    congr 1
    · refine intervalIntegral.integral_congr_ae' ?_
        (Eventually.of_forall fun _ ht ↦ absurd (ht.1.trans_le ht.2) (by linarith))
      have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ R := by rw [ae_iff]; simp
      filter_upwards [hne] with t htne ht
      have hlt : t < R := lt_of_le_of_ne ht.2 htne
      have hder : deriv (halfDiscBoundary R) t = 1 := by
        rw [deriv_halfDiscBoundary_of_lt_radius hlt]
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
          simpa using (hasDerivAt_id t).ofReal_comp
        exact h1.deriv
      rw [halfDiscBoundary_of_le hlt.le, hder, mul_one]
    · rw [integral_halfDiscBoundary_arc, upperSemicircleIntegral_def]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hcirc : circleMap 0 R θ = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hdcirc : deriv (circleMap 0 R) θ =
          (R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [deriv_circleMap, circleMap, mul_left_comm, mul_comm]
      have hne0 : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne') (Complex.exp_ne_zero _)
      rw [hcirc, hdcirc, tanhIntegrandExt_of_ne_zero m n hne0]
  have hsum_eq : (∑ s ∈ S, windingNumber (halfDiscBoundary R) (-R) (R + Real.pi) s *
      residue (tanhIntegrandExt m n) s) =
      ∑ k ∈ Finset.range M, residue (tanhIntegrand m n) (imaginaryPole ((k : ℤ) + 1)) := by
    have hwin : ∀ s ∈ S, windingNumber (halfDiscBoundary R) (-R) (R + Real.pi) s = 1 :=
      fun s hs ↦ windingNumber_halfDiscBoundary_eq_one (hS_upper s hs).1 (hS_upper s hs).2
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [hwin s hs, one_mul],
      Finset.sum_image (fun a _ b _ hab ↦ by have := imaginaryPole_injective hab; omega)]
    exact Finset.sum_congr rfl fun k _ ↦ residue_tanhIntegrandExt_eq m n ((k : ℤ) + 1)
  rw [hsplit, hsum_eq] at hres
  exact hres

private lemma even_real_tanhPow_div_pow {m n : ℕ} (hpar : m % 2 = n % 2) (x : ℝ) :
    Real.tanh (-x) ^ m / (-x) ^ n = Real.tanh x ^ m / x ^ n := by
  have hsign : (-1 : ℝ) ^ m = (-1 : ℝ) ^ n := by
    rw [← Nat.mod_add_div m 2, ← Nat.mod_add_div n 2, hpar, pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  have hnum : Real.tanh (-x) ^ m = (-1 : ℝ) ^ m * Real.tanh x ^ m := by
    rw [Real.tanh_neg, neg_eq_neg_one_mul, mul_pow]
  have hden : (-x) ^ n = (-1 : ℝ) ^ n * x ^ n := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hnum, hden, hsign]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))

private lemma integral_neg_to_pos_even_real {f : ℝ → ℝ} (heven : ∀ x : ℝ, f (-x) = f x)
    {R : ℝ} (hint : IntervalIntegrable f volume 0 R) :
    (∫ t in (-R)..R, f t) = 2 * ∫ t in (0 : ℝ)..R, f t := by
  have h1 : IntervalIntegrable (fun x ↦ f (-1 * x)) volume (0 / -1) (R / -1) :=
    hint.comp_mul_left (c := -1)
  rw [zero_div, div_neg, div_one] at h1
  have hint_neg : IntervalIntegrable f volume (-R) 0 := by simpa [heven] using h1.symm
  have hleft : (∫ t in (-R)..(0 : ℝ), f t) = ∫ t in (0 : ℝ)..R, f t := by
    simpa [heven] using intervalIntegral.integral_comp_neg f (a := -R) (b := 0)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint, hleft, two_mul]

private lemma tendsto_intervalIntegral_Ioi_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi (0 : ℝ))) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, f t) atTop
      (nhds (∫ t in Set.Ioi (0 : ℝ), f t)) := by
  have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun R : ℝ ↦ Set.indicator (Set.Ioc (0 : ℝ) R) f)
    (f := f) (bound := fun t ↦ ‖f t‖)
    (Eventually.of_forall fun R ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self f t)
    hf.norm ?_
  · refine hdom.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le hR, MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with R hR
    rw [Set.indicator_of_mem (⟨ht0, hR⟩ : t ∈ Set.Ioc (0 : ℝ) R)]

/-- **Main contour residue limit (Lemma 1).** For `m ≥ n ≥ 2` with
`m ≡ n (mod 2)`, `π * i * ∑_{k=0}^{M-1} Res(T_{m,n}, z_{k+1}) → J(m, n)` as `M → ∞`. -/
theorem tendsto_sum_range_residue_tanhIntegrand {m n : ℕ} (hmn : n ≤ m) (hn : 2 ≤ n)
    (hpar : m % 2 = n % 2) :
    Tendsto
      (fun M : ℕ ↦ (Real.pi : ℂ) * Complex.I *
        ∑ k ∈ Finset.range M,
          residue (tanhIntegrand m n) (imaginaryPole ((k : ℤ) + 1)))
      atTop (nhds (tanhPowDivPowIntegral m n : ℂ)) := by
  have hint_Ioi := integrableOn_real_tanhPow_div_pow hmn hn
  have h_eq : ∀ᶠ M : ℕ in atTop,
      (Real.pi : ℂ) * Complex.I *
          ∑ k ∈ Finset.range M,
            residue (tanhIntegrand m n) (imaginaryPole ((k : ℤ) + 1)) =
        ((∫ t in (0 : ℝ)..(Real.pi * M), Real.tanh t ^ m / t ^ n : ℝ) : ℂ) +
          (1 / 2 : ℂ) * upperSemicircleIntegral (Real.pi * M) (tanhIntegrand m n) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    set R : ℝ := Real.pi * M
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRpos : 0 < R := mul_pos Real.pi_pos hMpos
    have hint_R : IntervalIntegrable (fun t : ℝ ↦ Real.tanh t ^ m / t ^ n) volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hRpos.le]
      exact hint_Ioi.mono_set Set.Ioc_subset_Ioi_self
    have hseg : (∫ t in (-R)..R, tanhIntegrandExt m n (t : ℂ)) =
        2 * ((∫ t in (0 : ℝ)..R, Real.tanh t ^ m / t ^ n : ℝ) : ℂ) := by
      have hae : (∫ t in (-R)..R, tanhIntegrandExt m n (t : ℂ)) =
          ∫ t in (-R)..R, ((Real.tanh t ^ m / t ^ n : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne] with t ht _
        rw [tanhIntegrandExt_of_ne_zero m n (Complex.ofReal_ne_zero.mpr ht), tanhIntegrand_ofReal]
      rw [hae, intervalIntegral.integral_ofReal,
        integral_neg_to_pos_even_real (even_real_tanhPow_div_pow hpar) hint_R,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hres := halfDisc_contour_residue_tanhIntegrand hmn hM
    simp only [R] at hseg
    rw [hseg] at hres
    dsimp only [R]
    linear_combination -(1 / 2 : ℂ) * hres
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  have hR_atTop : Tendsto (fun M : ℕ ↦ Real.pi * (M : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  have hterm1 : Tendsto
      (fun M : ℕ ↦ ((∫ t in (0 : ℝ)..(Real.pi * M), Real.tanh t ^ m / t ^ n : ℝ) : ℂ))
      atTop (nhds (tanhPowDivPowIntegral m n : ℂ)) := by
    rw [tanhPowDivPowIntegral_def]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_intervalIntegral_Ioi_of_integrableOn hint_Ioi).comp hR_atTop)
  have hterm2 : Tendsto
      (fun M : ℕ ↦ (1 / 2 : ℂ) * upperSemicircleIntegral (Real.pi * M) (tanhIntegrand m n))
      atTop (nhds 0) := by
    simpa using (tendsto_upperSemicircleIntegral_pi_mul_nat_zero hmn hn).const_mul (1 / 2 : ℂ)
  simpa using hterm1.add hterm2
end Papers.arxiv_2310_19847
