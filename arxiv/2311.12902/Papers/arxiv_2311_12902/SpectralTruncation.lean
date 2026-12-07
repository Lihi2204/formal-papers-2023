module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanle Zhao, Yue Sun, Tielin Zhang, Bo Xu,
   "Enhancing Solutions for Complex PDEs: Introducing Complementary Convolution and Equivariant
   Attention in Fourier Neural Operators", arXiv:2311.12902 (v2),
   https://arxiv.org/abs/2311.12902v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12902.Defs

import PaperLib.Analysis.Fourier.UnitCircleSingularity
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion

/-!
# Spectral Truncation and Complementary Convolution (`arXiv:2311.12902v2`)

Formalizes the Fourier neural operator convolution theorem, low-frequency spectral truncation,
high-frequency mode annihilation, $L^2([0, 2\pi])$ residual lower bounds for truncated 1D Fourier
series, and complementary high-frequency preservation by local spatial convolution for the
Attentive Equivariant Fourier Neural Operator (AE-FNO) framework of Zhao, Sun, Zhang, and Xu
(`arXiv:2311.12902v2`), proved under standard Lean axioms:

1. **Kernel integral operator and Fourier multiplier equivalence** (`main.tex:248-265`,
   Equations (1)–(3)): reduction of shift-invariant Green's kernels to convolution
   (`kernelIntegralOp_shiftInvariant_eq_convKernelIntegralOp`,
   `convKernelIntegralOp_eq_convolution`), the Fourier convolution theorem
   (`fourier_convKernelIntegralOp`), Fourier inversion representation
   (`convKernelIntegralOp_eq_fourierInv_mul`), and single-layer FNO equivalence
   (`fourierLayer_eq_sigma_add_conv`).
2. **Low-frequency spectral truncation and high-frequency annihilation** (`main.tex:268-288`):
   pointwise frequency-mask behavior (`lowFreqMask_eq_self_of_le`, `lowFreqMask_eq_zero_of_gt`),
   annihilation of high-frequency Fourier modes under `truncatedFourierMultiplier`
   (`fourier_truncatedFourierMultiplier_eq_zero_of_gt`), orthogonality of high-frequency modes
   against `fourierSeries1D` on `[0, 2π]` (`fourierSeries1D_integral_exp_neg_eq_zero`), and the
   Bessel/Parseval $L^2([0, 2\pi])$ residual lower bound `2π ‖û(k)‖^2 > 0` for any unrepresented
   mode `|k| > T_ω` (`fourierSeries1D_l2_residual_lower_bound`).
3. **Complementary high-frequency preservation by local convolution** (`main.tex:196-197,
   345-353`): preservation of high-frequency Fourier modes by spatial convolution kernels where
   spectral truncation vanishes (`convKernelIntegralOp_preserves_high_freq`), and an explicit
   1D discrete/continuous witness at cutoff `T_ω = 1` and frequency `k = 2` showing that a
   2-tap local difference filter preserves the `k = 2` harmonic with nonzero amplitude while
   `fourierSeries1D 1 c` has identically zero `k = 2` coefficient for all `c`
   (`exists_high_freq_complementarity_witness`).

## Main declarations

* `kernelIntegralOp_shiftInvariant_eq_convKernelIntegralOp`
* `convKernelIntegralOp_eq_convolution`
* `fourier_convKernelIntegralOp`
* `convKernelIntegralOp_eq_fourierInv_mul`
* `fourierLayer_eq_sigma_add_conv`
* `lowFreqMask_eq_self_of_le`
* `lowFreqMask_eq_zero_of_gt`
* `fourier_truncatedFourierMultiplier_eq_zero_of_gt`
* `fourierSeries1D_integral_exp_neg_eq_zero`
* `fourierSeries1D_l2_residual_lower_bound`
* `convKernelIntegralOp_preserves_high_freq`
* `exists_high_freq_complementarity_witness`
* `exists_discrete_2tap_high_freq_complementarity_witness`

## Source correspondence

* `main.tex:248-265` (Equations (1)–(3)):
  `kernelIntegralOp_shiftInvariant_eq_convKernelIntegralOp`,
  `convKernelIntegralOp_eq_convolution`, `fourier_convKernelIntegralOp`,
  `convKernelIntegralOp_eq_fourierInv_mul`, `fourierLayer_eq_sigma_add_conv`.
* `main.tex:268-288` (Section "FNO Drawbacks"):
  `lowFreqMask_eq_self_of_le`, `lowFreqMask_eq_zero_of_gt`,
  `fourier_truncatedFourierMultiplier_eq_zero_of_gt`,
  `fourierSeries1D_integral_exp_neg_eq_zero`,
  `fourierSeries1D_l2_residual_lower_bound`.
* `main.tex:196-197, 345-353` (Complementary local convolution):
  `convKernelIntegralOp_preserves_high_freq`,
  `exists_high_freq_complementarity_witness`,
  `exists_discrete_2tap_high_freq_complementarity_witness`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped Convolution FourierTransform InnerProductSpace

namespace Papers.arxiv_2311_12902

/-! ### 1. Kernel Integral Operator and Fourier Multiplier Equivalence -/

section KernelAndMultiplier

variable {d : ℕ}

/-- When the Green's kernel `k` is shift-invariant (`k x y = κ (x - y)`), the kernel integral
operator reduces to the convolution kernel integral operator. -/
theorem kernelIntegralOp_shiftInvariant_eq_convKernelIntegralOp
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {κ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hk : ∀ x y, k x y = κ (x - y))
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    kernelIntegralOp k a x = convKernelIntegralOp κ a x := by
  rw [kernelIntegralOp_apply, convKernelIntegralOp_apply]
  congr 1 with y
  rw [hk x y]

/-- The translation-invariant kernel integral operator `convKernelIntegralOp κ a` coincides
pointwise with the standard Bochner convolution `κ ⋆[ContinuousLinearMap.mul ℂ ℂ] a` with respect
to Lebesgue measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem convKernelIntegralOp_eq_convolution
    (κ a : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    convKernelIntegralOp κ a x = (κ ⋆[ContinuousLinearMap.mul ℂ ℂ] a) x := by
  rw [convKernelIntegralOp_apply, convolution_def]
  have hsub := integral_sub_left_eq_self
    (fun t : EuclideanSpace ℝ (Fin d) ↦ κ t * a (x - t)) volume x
  simpa [ContinuousLinearMap.mul_apply', sub_sub_cancel] using hsub

/-- Unapplied function equality between `convKernelIntegralOp κ a` and Bochner convolution. -/
private lemma convKernelIntegralOp_eq_convolution_fun
    (κ a : EuclideanSpace ℝ (Fin d) → ℂ) :
    convKernelIntegralOp κ a = (κ ⋆[ContinuousLinearMap.mul ℂ ℂ] a) :=
  funext (convKernelIntegralOp_eq_convolution κ a)

/-- **Fourier convolution theorem** for `convKernelIntegralOp`: for `κ, a ∈ L¹(ℝ^d; ℂ)`, the
Fourier transform of `convKernelIntegralOp κ a` equals the pointwise product `𝓕 κ ξ * 𝓕 a ξ`. -/
theorem fourier_convKernelIntegralOp
    {κ a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hκ : Integrable κ) (ha : Integrable a) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (convKernelIntegralOp κ a) ξ = 𝓕 κ ξ * 𝓕 a ξ := by
  rw [convKernelIntegralOp_eq_convolution_fun]
  exact Real.fourier_mul_convolution_eq hκ ha ξ

/-- **Fourier multiplier representation** of `convKernelIntegralOp`: for `κ, a ∈ L¹(ℝ^d; ℂ)` such
that `ξ ↦ 𝓕 κ ξ * 𝓕 a ξ` is integrable and `convKernelIntegralOp κ a` is continuous, the spatial
convolution equals the inverse Fourier transform of `ξ ↦ 𝓕 κ ξ * 𝓕 a ξ`. -/
theorem convKernelIntegralOp_eq_fourierInv_mul
    {κ a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hκ : Integrable κ) (ha : Integrable a)
    (hprod : Integrable (fun ξ ↦ 𝓕 κ ξ * 𝓕 a ξ))
    (hcont : Continuous (convKernelIntegralOp κ a))
    (x : EuclideanSpace ℝ (Fin d)) :
    convKernelIntegralOp κ a x = 𝓕⁻ (fun ξ ↦ 𝓕 κ ξ * 𝓕 a ξ) x := by
  have hint_conv : Integrable (convKernelIntegralOp κ a) := by
    rw [convKernelIntegralOp_eq_convolution_fun]
    exact hκ.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) ha
  have hfeq : 𝓕 (convKernelIntegralOp κ a) = fun ξ ↦ 𝓕 κ ξ * 𝓕 a ξ :=
    funext (fourier_convKernelIntegralOp hκ ha)
  have hint_f : Integrable (𝓕 (convKernelIntegralOp κ a)) := by
    rw [hfeq]
    exact hprod
  have hinv := hint_conv.fourierInv_fourier_eq hint_f hcont.continuousAt (v := x)
  rw [hfeq] at hinv
  exact hinv.symm

/-- Single-layer Fourier Neural Operator equivalence: when the spectral multiplier satisfies
`R = 𝓕 κ` for an integrable kernel `κ` under Fourier inversion hypotheses, `fourierLayer σ W R a`
agrees pointwise with `σ (W (a x) + convKernelIntegralOp κ a x)`. -/
theorem fourierLayer_eq_sigma_add_conv
    (σ : ℂ → ℂ) (W : ℂ → ℂ)
    {R κ a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hR : R = 𝓕 κ) (hκ : Integrable κ) (ha : Integrable a)
    (hprod : Integrable (fun ξ ↦ 𝓕 κ ξ * 𝓕 a ξ))
    (hcont : Continuous (convKernelIntegralOp κ a))
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierLayer σ W R a x = σ (W (a x) + convKernelIntegralOp κ a x) := by
  rw [fourierLayer_apply, hR, ← convKernelIntegralOp_eq_fourierInv_mul hκ ha hprod hcont x]

end KernelAndMultiplier

/-! ### 2. Low-Frequency Spectral Truncation and High-Frequency Annihilation -/

section SpectralTruncation

variable {d : ℕ}

/-- Below or at the frequency cutoff `‖ω‖ ≤ T_ω`, `lowFreqMask T_ω R` preserves `R ω`. -/
theorem lowFreqMask_eq_self_of_le
    {T_ω : ℝ} (R : EuclideanSpace ℝ (Fin d) → ℂ) {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ‖ω‖ ≤ T_ω) :
    lowFreqMask T_ω R ω = R ω := by
  rw [lowFreqMask_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hω h)]

/-- Strictly above the frequency cutoff `T_ω < ‖ω‖`, `lowFreqMask T_ω R` vanishes together with
its frequency-domain product against `𝓕 a`. -/
theorem lowFreqMask_eq_zero_of_gt
    {T_ω : ℝ} (R a : EuclideanSpace ℝ (Fin d) → ℂ) {ω : EuclideanSpace ℝ (Fin d)}
    (hω : T_ω < ‖ω‖) :
    lowFreqMask T_ω R ω = 0 ∧ lowFreqMask T_ω R ω * 𝓕 a ω = 0 := by
  have hmask : lowFreqMask T_ω R ω = 0 := by
    rw [lowFreqMask_apply, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hω))]
  exact ⟨hmask, by rw [hmask, zero_mul]⟩

/-- Under Fourier inversion hypotheses on the truncated spectrum
`g := fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω`, the Fourier transform of
`truncatedFourierMultiplier T_ω R a` recovers `g` everywhere and vanishes on all high frequencies
`T_ω < ‖ω‖`. -/
theorem fourier_truncatedFourierMultiplier_eq_zero_of_gt
    {T_ω : ℝ} {R a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_int : Integrable (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω))
    (hginv_int : Integrable (𝓕⁻ (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω)))
    (hg_cont : Continuous (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω)) :
    (∀ ω, 𝓕 (truncatedFourierMultiplier T_ω R a) ω = lowFreqMask T_ω R ω * 𝓕 a ω) ∧
    (∀ ω, T_ω < ‖ω‖ → 𝓕 (truncatedFourierMultiplier T_ω R a) ω = 0) := by
  have hginv_f_int : Integrable (𝓕 (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω)) := by
    have heq : 𝓕 (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω) =
        fun x ↦ 𝓕⁻ (fun ω ↦ lowFreqMask T_ω R ω * 𝓕 a ω) (-x) := by
      ext x
      rw [Real.fourierInv_eq, Real.fourier_eq]
      congr 1 with ω
      simp [inner_neg_right]
    rw [heq]
    exact hginv_int.comp_neg
  have hrec : ∀ ω, 𝓕 (truncatedFourierMultiplier T_ω R a) ω =
      lowFreqMask T_ω R ω * 𝓕 a ω := by
    intro ω
    rw [truncatedFourierMultiplier_def]
    exact hg_int.fourier_fourierInv_eq hginv_f_int hg_cont.continuousAt
  refine ⟨hrec, fun ω hω ↦ ?_⟩
  rw [hrec ω, (lowFreqMask_eq_zero_of_gt R a hω).2]

/-- Complex exponential product helper `exp(i m x) * exp(-i k x) = exp((m - k) * x * i)`. -/
private lemma exp_I_mul_exp_neg_I (m k : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) *
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) =
    Complex.exp (((m - k : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Helper swapping a finite sum and an interval integral of continuous terms. -/
private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    have hf' : ∀ j ∈ s, Continuous (f j) := fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have hsum_cont : Continuous (fun x : ℝ ↦ ∑ j ∈ s, f j x) := by fun_prop
    rw [intervalIntegral.integral_add
      ((hf i (Finset.mem_cons_self i s)).intervalIntegrable a b)
      (hsum_cont.intervalIntegrable a b), ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)]

/-- Every high-frequency harmonic `|k| > T_ω` is orthogonal on `[0, 2π]` to the truncated 1D
Fourier series `fourierSeries1D T_ω c`. -/
theorem fourierSeries1D_integral_exp_neg_eq_zero
    (T_ω : ℕ) (c : ℤ → ℂ) {k : ℤ} (hk : (T_ω : ℤ) < |k|) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      fourierSeries1D T_ω c x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) = 0 := by
  have hfun : (fun x : ℝ ↦
      fourierSeries1D T_ω c x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ ∑ ω ∈ Finset.Icc (-(T_ω : ℤ)) (T_ω : ℤ),
        c ω * Complex.exp (((ω - k : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
    ext x
    rw [fourierSeries1D_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [mul_assoc, exp_I_mul_exp_neg_I]
  rw [hfun, intervalIntegral_finset_sum]
  · refine Finset.sum_eq_zero fun ω hω ↦ ?_
    rw [Finset.mem_Icc] at hω
    have hne : ω - k ≠ 0 := by
      intro hsub
      have hωk : ω = k := sub_eq_zero.mp hsub
      subst hωk
      have habs : |ω| ≤ (T_ω : ℤ) := abs_le.mpr hω
      omega
    rw [intervalIntegral.integral_const_mul,
      FourierSeries.integral_exp_I_mul_int (ω - k),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), mul_zero]
  · intro ω _
    fun_prop

/-- Real-part preservation for `IntervalIntegrable` complex functions. -/
private lemma intervalIntegrable_re {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ (f x).re) volume a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  exact Complex.reCLM.integrable_comp hf

/-- Pointwise quadratic expansion
`‖z - w‖ ^ 2 = ‖z - p‖ ^ 2 + ‖p - w‖ ^ 2 + 2 Re ((z - p) conj(p - w))`. -/
private lemma complex_norm_sub_sq_decomp (z w p : ℂ) :
    ‖z - w‖ ^ 2 =
      ‖(z - p)‖ ^ 2 + ‖p - w‖ ^ 2 + 2 * ((z - p) * starRingEnd ℂ (p - w)).re := by
  have hsplit : z - w = (z - p) + (p - w) := by ring
  rw [hsplit, Complex.sq_norm, Complex.normSq_add]
  simp only [← Complex.sq_norm]

/-- Unit norm of `Complex.exp (Complex.I * k * x)` for `k : ℤ` and `x : ℝ`. -/
private lemma norm_exp_I_int_mul_real (k : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  have heq : Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I ((k : ℝ) * x)

/-- Conjugate of `Complex.exp (Complex.I * k * x)` equals `Complex.exp (-Complex.I * k * x)`. -/
private lemma conj_exp_I_int_mul_real (k : ℤ) (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- **Parseval / Bessel $L^2([0, 2\pi])$ residual lower bound** for 1D spectral truncation: for any
square-integrable target `u` on `[0, 2π]` possessing a nonzero Fourier coefficient `uHat ≠ 0` at a
high-frequency mode `|k| > T_ω`, the $L^2([0, 2\pi])$ squared error of `fourierSeries1D T_ω c` is
bounded below by `2π ‖uHat‖^2 > 0` uniformly in the low-frequency weights `c`. -/
theorem fourierSeries1D_l2_residual_lower_bound
    (T_ω : ℕ) (c : ℤ → ℂ) {u : ℝ → ℂ}
    (hu_int : IntervalIntegrable u volume 0 (2 * Real.pi))
    (hu_l2 : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume 0 (2 * Real.pi))
    {k : ℤ} (hk : (T_ω : ℤ) < |k|)
    {uHat : ℂ}
    (huHat_def : uHat = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ x in (0 : ℝ)..(2 * Real.pi), u x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))
    (huHat_ne : uHat ≠ 0) :
    0 < 2 * Real.pi * ‖uHat‖ ^ 2 ∧
    2 * Real.pi * ‖uHat‖ ^ 2 ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), ‖u x - fourierSeries1D T_ω c x‖ ^ 2 := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hpos : 0 < 2 * Real.pi * ‖uHat‖ ^ 2 :=
    mul_pos h2pi_pos (pow_pos (norm_pos_iff.mpr huHat_ne) 2)
  refine ⟨hpos, ?_⟩
  let e : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  let eneg : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
  let S : ℝ → ℂ := fourierSeries1D T_ω c
  have hS_cont : Continuous S := by
    rw [show S = fourierSeries1D T_ω c from rfl, fourierSeries1D_def]
    fun_prop
  have he_cont : Continuous e := by fun_prop
  have heneg_cont : Continuous eneg := by fun_prop
  have hint_ue : IntervalIntegrable (fun x ↦ u x * eneg x) volume 0 (2 * Real.pi) :=
    hu_int.mul_continuousOn heneg_cont.continuousOn
  have horth_e : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (u x - uHat * e x) * starRingEnd ℂ (uHat * e x)) = 0 := by
    have hstep : (fun x ↦ (u x - uHat * e x) * starRingEnd ℂ (uHat * e x)) =
        fun x ↦ starRingEnd ℂ uHat * (u x * eneg x) -
          (uHat * starRingEnd ℂ uHat) := by
      ext x
      simp only [map_mul, conj_exp_I_int_mul_real, e, eneg]
      have prod_one : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
        rw [exp_I_mul_exp_neg_I, sub_self]
        simp
      calc (u x - uHat * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
            (starRingEnd ℂ uHat * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))
          = starRingEnd ℂ uHat *
              (u x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) -
            (uHat * starRingEnd ℂ uHat) *
              (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
                Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by ring
        _ = starRingEnd ℂ uHat *
              (u x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) -
            (uHat * starRingEnd ℂ uHat) := by rw [prod_one, mul_one]
    rw [hstep, intervalIntegral.integral_sub (hint_ue.const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt h2pi_pos)
    have hint_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), u x * eneg x) =
        ((2 * Real.pi : ℝ) : ℂ) * uHat := by
      rw [huHat_def, ← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul]
    rw [hint_eq, sub_zero, Complex.real_smul]
    ring
  have hd_orth : (∫ x in (0 : ℝ)..(2 * Real.pi),
      ((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x)) = 0 := by
    have hsplit : (fun x ↦ ((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x)) =
        fun x ↦ (u x - uHat * e x) * starRingEnd ℂ (uHat * e x) -
          starRingEnd ℂ uHat * (S x * eneg x) := by
      ext x
      simp only [map_mul, conj_exp_I_int_mul_real, e, eneg]
      ring
    have hint1 : IntervalIntegrable
        (fun x ↦ (u x - uHat * e x) * starRingEnd ℂ (uHat * e x)) volume 0 (2 * Real.pi) := by
      have h1 : IntervalIntegrable (fun x ↦ u x - uHat * e x) volume 0 (2 * Real.pi) :=
        hu_int.sub ((he_cont.const_mul uHat).intervalIntegrable 0 (2 * Real.pi))
      exact h1.mul_continuousOn (by fun_prop)
    have hint2 : IntervalIntegrable
        (fun x ↦ starRingEnd ℂ uHat * (S x * eneg x)) volume 0 (2 * Real.pi) :=
      (hS_cont.mul heneg_cont).intervalIntegrable 0 (2 * Real.pi) |>.const_mul _
    rw [hsplit, intervalIntegral.integral_sub hint1 hint2, horth_e,
      intervalIntegral.integral_const_mul,
      fourierSeries1D_integral_exp_neg_eq_zero T_ω c hk, mul_zero, sub_zero]
  have hint_c : IntervalIntegrable
      (fun x ↦ ((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x))
      volume 0 (2 * Real.pi) := by
    have h1 : IntervalIntegrable (fun x ↦ (u x - S x) - uHat * e x) volume 0 (2 * Real.pi) :=
      (hu_int.sub (hS_cont.intervalIntegrable 0 (2 * Real.pi))).sub
        ((he_cont.const_mul uHat).intervalIntegrable 0 (2 * Real.pi))
    exact h1.mul_continuousOn (by fun_prop)
  have hd_re_orth : (∫ x in (0 : ℝ)..(2 * Real.pi),
      2 * (((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x)).re) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hre_int : (∫ x in (0 : ℝ)..(2 * Real.pi),
        (((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x)).re) =
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          ((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hint_c
    rw [hre_int, hd_orth, Complex.zero_re, mul_zero]
  have hint_norm_sub : IntervalIntegrable (fun x ↦ ‖u x - S x‖ ^ 2) volume 0 (2 * Real.pi) := by
    have hdecomp : (fun x ↦ ‖u x - S x‖ ^ 2) =
        fun x ↦ ‖u x‖ ^ 2 + ‖S x‖ ^ 2 - 2 * (u x * starRingEnd ℂ (S x)).re := by
      ext x
      have h := complex_norm_sub_sq_decomp (u x) (S x) 0
      simp only [sub_zero, zero_sub, norm_neg, map_neg, mul_neg, Complex.neg_re] at h
      linarith
    rw [hdecomp]
    have h1 : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2 + ‖S x‖ ^ 2) volume 0 (2 * Real.pi) :=
      hu_l2.add ((hS_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi))
    have h2 : IntervalIntegrable (fun x ↦ u x * starRingEnd ℂ (S x)) volume 0 (2 * Real.pi) :=
      hu_int.mul_continuousOn (by fun_prop)
    exact h1.sub ((intervalIntegrable_re h2).const_mul 2)
  have hpt : ∀ x : ℝ,
      ‖uHat‖ ^ 2 + 2 * (((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x)).re ≤
        ‖u x - S x‖ ^ 2 := by
    intro x
    have hdec := complex_norm_sub_sq_decomp (u x - S x) 0 (uHat * e x)
    simp only [sub_zero] at hdec
    have hnorm_e : ‖uHat * e x‖ ^ 2 = ‖uHat‖ ^ 2 := by
      rw [norm_mul, norm_exp_I_int_mul_real, mul_one]
    rw [hdec, hnorm_e]
    have hnn : 0 ≤ ‖(u x - S x) - uHat * e x‖ ^ 2 := sq_nonneg _
    linarith
  have hcross_int : IntervalIntegrable
      (fun x ↦ 2 * (((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x)).re)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_re hint_c).const_mul 2
  have hint_lhs : IntervalIntegrable
      (fun x ↦ ‖uHat‖ ^ 2 + 2 * (((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x)).re)
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_const.add hcross_int
  have hmono := intervalIntegral.integral_mono_on h2pi_pos.le hint_lhs hint_norm_sub
    (fun x _ ↦ hpt x)
  have hlhs_val : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (‖uHat‖ ^ 2 + 2 * (((u x - S x) - uHat * e x) * starRingEnd ℂ (uHat * e x)).re)) =
      2 * Real.pi * ‖uHat‖ ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hcross_int,
      intervalIntegral.integral_const, hd_re_orth, add_zero, sub_zero, smul_eq_mul]
  linarith

end SpectralTruncation

/-! ### 3. Complementary High-Frequency Preservation by Local Convolution -/

section HighFrequencyComplementarity

variable {d : ℕ}

/-- **Complementary high-frequency preservation**: for any high-frequency mode `T_ω < ‖ω‖` at
which both the local spatial convolution kernel `κ` and the input signal `a` have nonzero Fourier
transforms (`𝓕 κ ω ≠ 0` and `𝓕 a ω ≠ 0`), the spatial convolution `convKernelIntegralOp κ a`
strictly preserves the mode (`𝓕 (convKernelIntegralOp κ a) ω ≠ 0`), whereas the frequency-truncated
FNO multiplier annihilates it (`lowFreqMask T_ω R ω * 𝓕 a ω = 0`). -/
theorem convKernelIntegralOp_preserves_high_freq
    {T_ω : ℝ} (R : EuclideanSpace ℝ (Fin d) → ℂ)
    {κ a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hκ : Integrable κ) (ha : Integrable a)
    {ω : EuclideanSpace ℝ (Fin d)} (hω : T_ω < ‖ω‖)
    (hκω : 𝓕 κ ω ≠ 0) (haω : 𝓕 a ω ≠ 0) :
    𝓕 (convKernelIntegralOp κ a) ω ≠ 0 ∧ lowFreqMask T_ω R ω * 𝓕 a ω = 0 := by
  refine ⟨?_, (lowFreqMask_eq_zero_of_gt R a hω).2⟩
  rw [fourier_convKernelIntegralOp hκ ha ω]
  exact mul_ne_zero hκω haω

/-- Concrete 1D complementarity witness on `[0, 2π]` at cutoff `T_ω = 1` and high-frequency mode
`k = 2` (`|2| > 1`) with step size `h = π / 2`: for the target harmonic `a(x) = exp(2 i x)`,
(1) every truncated Fourier series `fourierSeries1D 1 c` has identically zero `k = 2` Fourier
coefficient on `[0, 2π]`, whereas (2) the 2-tap local spatial difference convolution
`x ↦ a(x) - a(x - π / 2)` preserves the `k = 2` mode with Fourier integral `4π ≠ 0`. -/
theorem exists_high_freq_complementarity_witness :
    ∃ (a : ℝ → ℂ) (h : ℝ),
      0 < h ∧
      (∀ c : ℤ → ℂ,
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          fourierSeries1D 1 c x * Complex.exp (-Complex.I * (2 : ℂ) * (x : ℂ))) = 0) ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (a x - a (x - h)) * Complex.exp (-Complex.I * (2 : ℂ) * (x : ℂ))) ≠ 0 := by
  refine ⟨fun x ↦ Complex.exp (Complex.I * (2 : ℂ) * (x : ℂ)), Real.pi / 2, by positivity, ?_, ?_⟩
  · intro c
    have hk : ((1 : ℕ) : ℤ) < |(2 : ℤ)| := by decide
    simpa using fourierSeries1D_integral_exp_neg_eq_zero 1 c hk
  · have hshift : ∀ x : ℝ,
        (Complex.exp (Complex.I * (2 : ℂ) * (x : ℂ)) -
          Complex.exp (Complex.I * (2 : ℂ) * ((x - Real.pi / 2 : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (2 : ℂ) * (x : ℂ)) = (2 : ℂ) := by
      intro x
      have hexp1 : Complex.exp (Complex.I * (2 : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (2 : ℂ) * (x : ℂ)) = 1 := by
        have := exp_I_mul_exp_neg_I 2 2 x
        simpa using this
      have hexp2 : Complex.exp (Complex.I * (2 : ℂ) * ((x - Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (2 : ℂ) * (x : ℂ)) = -1 := by
        rw [← Complex.exp_add]
        have harg : Complex.I * (2 : ℂ) * ((x - Real.pi / 2 : ℝ) : ℂ) +
            (-Complex.I * (2 : ℂ) * (x : ℂ)) = -(Real.pi * Complex.I) := by
          push_cast
          ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [sub_mul, hexp1, hexp2]
      norm_num
    simp_rw [hshift]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero hpi two_ne_zero

/-- Discrete 8-point uniform grid complementarity witness on `[0, 2π]` (`x_j = 2π j / 8`,
`j : Fin 8`) at cutoff `T_ω = 1` and high-frequency mode `k = 2`: for `a_j = exp(2 i x_j)`,
(1) every truncated Fourier series `fourierSeries1D 1 c` has identically zero `k = 2` discrete
Fourier mode on `Fin 8`, whereas (2) the 2-tap discrete local difference convolution
`(a_j - a_{j - 1})` preserves the `k = 2` discrete Fourier mode with nonzero amplitude
`8 * (1 + i) ≠ 0`. -/
theorem exists_discrete_2tap_high_freq_complementarity_witness :
    ∃ aGrid : Fin 8 → ℂ,
      let xGrid : Fin 8 → ℝ := fun j ↦ 2 * Real.pi * (j.1 : ℝ) / 8
      (∀ c : ℤ → ℂ,
        (∑ j : Fin 8,
          fourierSeries1D 1 c (xGrid j) *
            Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ))) = 0) ∧
      (∑ j : Fin 8,
        (aGrid j - aGrid ⟨(j.1 + 7) % 8, Nat.mod_lt _ (by omega)⟩) *
          Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ))) ≠ 0 := by
  let xGrid : Fin 8 → ℝ := fun j ↦ 2 * Real.pi * (j.1 : ℝ) / 8
  refine ⟨fun j ↦ Complex.exp (Complex.I * (2 : ℂ) * (xGrid j : ℂ)), ?_, ?_⟩
  · intro c
    have horth : ∀ ω ∈ Finset.Icc (-1 : ℤ) 1,
        (∑ j : Fin 8,
          Complex.exp (Complex.I * (ω : ℂ) * (xGrid j : ℂ)) *
            Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ))) = 0 := by
      intro ω hω
      let ζ : ℂ := Complex.exp (Complex.I * (((ω - 2 : ℤ) : ℝ) * (Real.pi / 4) : ℝ))
      have hterm : ∀ j : Fin 8,
          Complex.exp (Complex.I * (ω : ℂ) * (xGrid j : ℂ)) *
            Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ)) = ζ ^ j.1 := by
        intro j
        rw [← Complex.exp_add, ← Complex.exp_nat_mul]
        congr 1
        dsimp [ζ, xGrid]
        push_cast
        ring
      simp_rw [hterm, Fin.sum_univ_eight]
      change ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7 = 0
      have hζ4 : ζ ^ 4 = -1 ∨ ζ ^ 2 = -1 := by
        rw [Finset.mem_Icc] at hω
        have hcases : ω = -1 ∨ ω = 0 ∨ ω = 1 := by omega
        rcases hcases with rfl | rfl | rfl
        · left
          rw [← Complex.exp_nat_mul]
          have harg : ((4 : ℕ) : ℂ) *
              (Complex.I * ((((-1 - 2 : ℤ) : ℝ) * (Real.pi / 4) : ℝ) : ℂ)) =
              -(((3 : ℕ) : ℂ) * (Real.pi * Complex.I)) := by
            push_cast
            ring
          rw [harg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
          norm_num
        · right
          rw [← Complex.exp_nat_mul]
          have harg : ((2 : ℕ) : ℂ) *
              (Complex.I * ((((0 - 2 : ℤ) : ℝ) * (Real.pi / 4) : ℝ) : ℂ)) =
              -(Real.pi * Complex.I) := by
            push_cast
            ring
          rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        · left
          rw [← Complex.exp_nat_mul]
          have harg : ((4 : ℕ) : ℂ) *
              (Complex.I * ((((1 - 2 : ℤ) : ℝ) * (Real.pi / 4) : ℝ) : ℂ)) =
              -(Real.pi * Complex.I) := by
            push_cast
            ring
          rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rcases hζ4 with h4 | h2
      · calc ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7
          _ = (1 + ζ + ζ ^ 2 + ζ ^ 3) * (1 + ζ ^ 4) := by ring
          _ = 0 := by rw [h4]; ring
      · calc ζ ^ 0 + ζ ^ 1 + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 + ζ ^ 7
          _ = (1 + ζ) * (1 + ζ ^ 2) * (1 + (ζ ^ 2) ^ 2) := by ring
          _ = 0 := by rw [h2]; ring
    have hsum_swap : (∑ j : Fin 8,
        fourierSeries1D 1 c (xGrid j) *
          Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ))) =
        ∑ ω ∈ Finset.Icc (-1 : ℤ) 1,
          c ω * (∑ j : Fin 8,
            Complex.exp (Complex.I * (ω : ℂ) * (xGrid j : ℂ)) *
              Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ))) := by
      simp_rw [fourierSeries1D_apply, Nat.cast_one, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hsum_swap]
    exact Finset.sum_eq_zero fun ω hω ↦ by rw [horth ω hω, mul_zero]
  · have htap : ∀ j : Fin 8,
        (Complex.exp (Complex.I * (2 : ℂ) * (xGrid j : ℂ)) -
          Complex.exp (Complex.I * (2 : ℂ) *
            (xGrid ⟨(j.1 + 7) % 8, Nat.mod_lt _ (by omega)⟩ : ℂ))) *
          Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ)) = 1 + Complex.I := by
      intro j
      have hexp1 : Complex.exp (Complex.I * (2 : ℂ) * (xGrid j : ℂ)) *
          Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ)) = 1 := by
        simpa using exp_I_mul_exp_neg_I 2 2 (xGrid j)
      have hexp2 : Complex.exp (Complex.I * (2 : ℂ) *
          (xGrid ⟨(j.1 + 7) % 8, Nat.mod_lt _ (by omega)⟩ : ℂ)) *
          Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ)) = -Complex.I := by
        rw [← Complex.exp_add]
        have hmod : (((j.1 + 7) % 8 : ℕ) : ℝ) = (j.1 : ℝ) + 7 - 8 * (((j.1 + 7) / 8 : ℕ) : ℝ) := by
          have hdiv := Nat.div_add_mod (j.1 + 7) 8
          have hcast : ((8 * ((j.1 + 7) / 8) + (j.1 + 7) % 8 : ℕ) : ℝ) = ((j.1 + 7 : ℕ) : ℝ) := by
            exact_mod_cast hdiv
          push_cast at hcast
          linarith
        have harg : Complex.I * (2 : ℂ) *
            (xGrid ⟨(j.1 + 7) % 8, Nat.mod_lt _ (by omega)⟩ : ℂ) +
            (-Complex.I * (2 : ℂ) * (xGrid j : ℂ)) =
            -(Real.pi / 2 * Complex.I) +
              ((((2 : ℤ) - 2 * (((j.1 + 7) / 8 : ℕ) : ℤ)) : ℂ) * (2 * Real.pi * Complex.I)) := by
          dsimp [xGrid]
          rw [hmod]
          push_cast
          ring_nf
          rfl
        have hper : Complex.exp
            ((((2 : ℤ) - 2 * (((j.1 + 7) / 8 : ℕ) : ℤ)) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
          simpa using
            Complex.exp_int_mul_two_pi_mul_I ((2 : ℤ) - 2 * (((j.1 + 7) / 8 : ℕ) : ℤ))
        rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
          hper, mul_one, Complex.inv_I]
      rw [sub_mul, hexp1, hexp2]
      ring
    change (∑ j : Fin 8,
        (Complex.exp (Complex.I * (2 : ℂ) * (xGrid j : ℂ)) -
          Complex.exp (Complex.I * (2 : ℂ) *
            (xGrid ⟨(j.1 + 7) % 8, Nat.mod_lt _ (by omega)⟩ : ℂ))) *
          Complex.exp (-Complex.I * (2 : ℂ) * (xGrid j : ℂ))) ≠ 0
    simp_rw [htap]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    intro hzero
    have him := congrArg Complex.im hzero
    simp at him

end HighFrequencyComplementarity

end Papers.arxiv_2311_12902
