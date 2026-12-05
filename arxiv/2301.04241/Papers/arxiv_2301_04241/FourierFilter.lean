module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2301_04241.Geometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Discrete Fourier Transform, Spectral Calculus, and Closed-Curve Gaussian Filtering

Formalization of §2.4, §2.4.1, §2.5 (Fourier Gaussian filtering), §3.2.2, §3.3.2, and Remark
`rem:dft` of *A Continuation Method for Fitting a Bandlimited Curve to Points in the Plane*
(`arXiv:2301.04241v1`) in Lean with standard Lean axioms:

1. **Standard and centered DFTs (`stdDFT`, `stdIDFT`, `centeredDFT`, `centeredIDFT`)**:
   exact bridges to Mathlib's `ZMod.dft` and `ZMod.dft.symm`, centered frequency range
   `centeredFreqs n`, bijectivity onto `ZMod n`, exact DFT/IDFT inversion, Hermitian conjugate
   symmetry `centeredDFT_real_conj` for real sequences, and reality at the Nyquist mode.
2. **Trigonometric interpolation and Fourier spectral calculus**: `equispacedNode`, `trigInterp`,
   periodicity, `C^∞` regularity, real-valuedness criteria, spectral differentiation
   `fourierDiffCoeffs`, spectral integration `fourierIntCoeffs` with periodic iff zero-mean
   characterization `periodic_integral_trigInterp_iff`, and counterexamples to the extra `1 / n`
   factors printed in `eq:dftdiff`, `eq:dftint`.
3. **Gaussian filter and circular convolution**: `gaussianFilterKernel`,
   `gaussianFreqMultiplier`, `fourierGaussianFilter`, exact circular convolution
   `circularConvFin`, bridge to `ZMod.cyclicConv`, reality of filtered real sequences for all
   `n ≥ 1`, and counterexamples to both the unperiodized Gaussian sampling claim and the
   non-circular convolution formula in `eq:filterf2`.
4. **Closed-curve angle detrending and filtering**: `detrendSamples`, `retrendSamples`,
   compatibility with `detrendAngle`, filtered closed-curve samples and smooth reconstructions,
   together with concrete unit-circle and oscillatory benchmark witnesses.

## Main declarations

- `stdDFT`, `stdIDFT`, `stdIDFT_stdDFT`, `stdDFT_stdIDFT`, `centeredFreqs`, `card_centeredFreqs`,
  `centeredDFT`, `centeredIDFT`, `centeredIDFT_centeredDFT`, `centeredDFT_centeredIDFT`,
  `centeredDFT_real_conj`, `im_centeredDFT_real_nyquist`.
- `equispacedNode`, `trigInterp`, `trigInterp_centeredDFT_equispacedNode`, `periodic_trigInterp`,
  `contDiff_trigInterp`, `im_trigInterp_eq_zero_of_odd`,
  `im_trigInterp_eq_zero_of_nyquist_zero`, `fourierDiffCoeffs`, `hasDerivAt_trigInterp`,
  `deriv_trigInterp`, `fourierIntCoeffs`, `integral_trigInterp`,
  `periodic_integral_trigInterp_iff`, `printedFourierDiff`, `printedFourierInt`,
  `erratum_printedFourierDiff_counterexample`, `erratum_printedFourierInt_counterexample`.
- `gaussianFilterKernel`, `gaussianFreqMultiplier`, `fourierGaussianFilter`, `circularConvFin`,
  `centeredIDFT_mul_eq_circularConv`, `centeredIDFT_fourierGaussianFilter_eq_circularConv`,
  `circularConvFin_eq_zmod_cyclicConv`, `im_centeredIDFT_fourierGaussianFilter_real_eq_zero`,
  `printedFilterConv`, `erratum_gaussianIDFT_ne_kernel_counterexample`,
  `erratum_printedFilterConv_counterexample`.
- `fourierNode`, `detrendSamples`, `retrendSamples`, `detrendSamples_eq_detrendAngle`,
  `filteredClosedPeriodicAngleSamples`, `filteredClosedAngleSamples`,
  `filteredClosedSpeedSamples`, `filteredClosedAngle`, `filteredClosedSpeed`,
  `filteredClosedCurve`, `contDiff_filteredClosedCurve`, `unitCircle_closed_fourier_witness`,
  `cosine_mode_gaussian_filter_witness`.

## Source correspondence

From `test131.tex` (`arXiv:2301.04241v1`):
- §2.4 (lines 822–878): `stdDFT` (`eq:dft1`, line 831), `stdIDFT` (line 839), `centeredDFT`
  (`eq:rmk1`, line 848), `centeredIDFT` (`eq:rmk2`, line 855), `trigInterp` (`eq:dft3`, line 872).
- §2.4.1 (lines 881–930): `fourierDiffCoeffs` (`eq:dftdiff`, line 895), `fourierIntCoeffs` and
  `periodic_integral_trigInterp_iff` (`eq:dftint`, lines 913–929).
- §2.5 (lines 934–974): `gaussianFilterKernel` (`eq:filter1`, line 941),
  `gaussianFreqMultiplier` (`eq:filter2`, line 950), `fourierGaussianFilter` (`eq:filterf1`,
  line 963), and `centeredIDFT_fourierGaussianFilter_eq_circularConv` (`eq:filterf2`, line 970).
- §3.2.2 (lines 1110–1149) and §3.3.2 (lines 1203–1239): `fourierNode` (`eq:fournodes`,
  line 1117), `detrendSamples` (line 1142), `retrendSamples` (line 1147),
  `filteredClosedAngleSamples` (line 1227), `filteredClosedSpeedSamples` (line 1233).
- Remark `rem:dft` (lines 2069–2082): `centeredDFT_real_conj` (`eq:rmkdft`, line 2077).

## Formalization Notes

3. In §2.4.1, `eq:dftdiff` (line 895, and line 888) and `eq:dftint` (lines 906, 913, 922) include
   an extraneous `1 / n` prefactor outside the truncated Fourier sum, although `f̂_k` in `eq:rmk1`
   and `eq:dft3` already incorporates `1 / n`. Formalized in
   `erratum_printedFourierDiff_counterexample` and `erratum_printedFourierInt_counterexample`.
4. In §2.5:
   (a) Lines 946–956 state that the IDFT of `ĝ_k = exp(-π k^2 / a^2)` coincides with the
   unperiodized Gaussian `g(x) = a exp(-π a^2 x^2)` at `x_j = j / n`, which fails even at
   `n = 2, a = 1, j = 0` (`1 + exp(-π) ≠ 1`). Formalized in
   `erratum_gaussianIDFT_ne_kernel_counterexample`.
   (b) `eq:filterf2` (line 970) writes the non-circular causal sum
   `h_j = (1/n) ∑_{k=0}^j g_k f_{j-k}` rather than cyclic convolution modulo `n`. Formalized in
   `erratum_printedFilterConv_counterexample`.
-/

public section

namespace Papers.arxiv_2301_04241

open scoped BigOperators ContDiff ZMod

/-! ### Section 1: Standard and Centered Discrete Fourier Transforms (§2.4, Remark `rem:dft`) -/

section DiscreteFourierTransform

/-- Standard unnormalized Discrete Fourier Transform (`eq:dft1`, line 831 of `test131.tex`):
`f̂_k = ∑_{j=0}^{n-1} f_j exp(-2π i k j / n)`. -/
noncomputable def stdDFT {n : ℕ} (f : Fin n → ℂ) (k : Fin n) : ℂ :=
  ∑ j : Fin n, f j * Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ))

/-- Standard Inverse Discrete Fourier Transform (line 839 of `test131.tex`):
`f_j = (1 / n) ∑_{k=0}^{n-1} f̂_k exp(2π i k j / n)`. -/
noncomputable def stdIDFT {n : ℕ} (c : Fin n → ℂ) (j : Fin n) : ℂ :=
  (1 / (n : ℂ)) *
    ∑ k : Fin n, c k * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ))

theorem stdDFT_def {n : ℕ} (f : Fin n → ℂ) (k : Fin n) :
    stdDFT f k = ∑ j : Fin n,
      f j * Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) := by rfl

theorem stdIDFT_def {n : ℕ} (c : Fin n → ℂ) (j : Fin n) :
    stdIDFT c j = (1 / (n : ℂ)) * ∑ k : Fin n,
      c k * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) := by rfl

private lemma finEquiv_toEquiv_apply {n : ℕ} [NeZero n] (j : Fin n) :
    (ZMod.finEquiv n).toEquiv j = ZMod.finEquiv n j := by rfl

private lemma finEquiv_apply_eq_intCast {n : ℕ} [NeZero n] (j : Fin n) :
    ZMod.finEquiv n j = ((j.val : ℤ) : ZMod n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    change (j : ZMod (m + 1)) = ((j.val : ℤ) : ZMod (m + 1))
    rw [Int.cast_natCast]; apply Fin.ext; exact (Nat.mod_eq_of_lt j.isLt).symm

private lemma stdAddChar_fin_neg_mul {n : ℕ} [NeZero n] (j k : Fin n) :
    ZMod.stdAddChar (-(ZMod.finEquiv n j * ZMod.finEquiv n k)) =
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) := by
  rw [finEquiv_apply_eq_intCast, finEquiv_apply_eq_intCast,
    show -(((j.val : ℤ) : ZMod n) * ((k.val : ℤ) : ZMod n)) =
      (((-((j.val : ℤ) * (k.val : ℤ)) : ℤ) : ℤ) : ZMod n) by push_cast; ring, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_fin_mul {n : ℕ} [NeZero n] (k j : Fin n) :
    ZMod.stdAddChar (ZMod.finEquiv n k * ZMod.finEquiv n j) =
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (n : ℂ)) := by
  rw [finEquiv_apply_eq_intCast, finEquiv_apply_eq_intCast,
    show (((k.val : ℤ) : ZMod n) * ((j.val : ℤ) : ZMod n)) =
      ((((k.val : ℤ) * (j.val : ℤ)) : ℤ) : ZMod n) by push_cast; rfl, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

/-- Bridge identifying `stdDFT` with Mathlib's `ZMod.dft`. -/
theorem stdDFT_eq_zmod_dft {n : ℕ} [NeZero n] (f : Fin n → ℂ) (k : Fin n) :
    stdDFT f k = 𝓕 (fun x : ZMod n ↦ f ((ZMod.finEquiv n).symm x)) (ZMod.finEquiv n k) := by
  rw [stdDFT_def, ZMod.dft_apply]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun j ↦ ?_
  rw [finEquiv_toEquiv_apply, RingEquiv.symm_apply_apply, smul_eq_mul, stdAddChar_fin_neg_mul,
    mul_comm (f j)]

/-- Bridge identifying `stdIDFT` with Mathlib's inverse DFT `ZMod.dft.symm`. -/
theorem stdIDFT_eq_zmod_invDFT {n : ℕ} [NeZero n] (c : Fin n → ℂ) (j : Fin n) :
    stdIDFT c j = 𝓕⁻ (fun x : ZMod n ↦ c ((ZMod.finEquiv n).symm x)) (ZMod.finEquiv n j) := by
  rw [stdIDFT_def, ZMod.invDFT_apply, smul_eq_mul, one_div]; congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun k ↦ ?_
  rw [finEquiv_toEquiv_apply, RingEquiv.symm_apply_apply, smul_eq_mul, stdAddChar_fin_mul,
    mul_comm (c k)]

/-- Exact DFT/IDFT left inversion (`stdIDFT (stdDFT f) = f` for `0 < n`). -/
theorem stdIDFT_stdDFT {n : ℕ} (hn : 0 < n) (f : Fin n → ℂ) : stdIDFT (stdDFT f) = f := by
  have : NeZero n := ⟨hn.ne'⟩
  ext j; rw [stdIDFT_eq_zmod_invDFT]
  have hcongr : (fun x : ZMod n ↦ stdDFT f ((ZMod.finEquiv n).symm x)) =
      𝓕 (fun x : ZMod n ↦ f ((ZMod.finEquiv n).symm x)) := by
    ext x; rw [stdDFT_eq_zmod_dft, RingEquiv.apply_symm_apply]
  rw [hcongr, ZMod.dft.symm_apply_apply, RingEquiv.symm_apply_apply]

/-- Exact DFT/IDFT right inversion (`stdDFT (stdIDFT c) = c` for `0 < n`). -/
theorem stdDFT_stdIDFT {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) : stdDFT (stdIDFT c) = c := by
  have : NeZero n := ⟨hn.ne'⟩
  ext k; rw [stdDFT_eq_zmod_dft]
  have hcongr : (fun x : ZMod n ↦ stdIDFT c ((ZMod.finEquiv n).symm x)) =
      𝓕⁻ (fun x : ZMod n ↦ c ((ZMod.finEquiv n).symm x)) := by
    ext x; rw [stdIDFT_eq_zmod_invDFT, RingEquiv.apply_symm_apply]
  rw [hcongr, ZMod.dft.apply_symm_apply, RingEquiv.symm_apply_apply]

/-- Centered integer frequency range `Ico (-(n/2)) ((n+1)/2)` of cardinality `n`. -/
def centeredFreqs (n : ℕ) : Finset ℤ :=
  Finset.Ico (-((n / 2 : ℕ) : ℤ)) (((n + 1) / 2 : ℕ) : ℤ)

theorem centeredFreqs_def (n : ℕ) :
    centeredFreqs n = Finset.Ico (-((n / 2 : ℕ) : ℤ)) (((n + 1) / 2 : ℕ) : ℤ) := by rfl
@[simp, grind =] theorem mem_centeredFreqs_iff (n : ℕ) (k : ℤ) :
    k ∈ centeredFreqs n ↔ -((n / 2 : ℕ) : ℤ) ≤ k ∧ k < (((n + 1) / 2 : ℕ) : ℤ) := Finset.mem_Ico
@[simp] theorem card_centeredFreqs (n : ℕ) : (centeredFreqs n).card = n := by
  rw [centeredFreqs_def, Int.card_Ico]; omega
theorem zero_mem_centeredFreqs {n : ℕ} (hn : 0 < n) : (0 : ℤ) ∈ centeredFreqs n := by
  rw [mem_centeredFreqs_iff]; omega
theorem centeredFreqs_even (m : ℕ) : centeredFreqs (2 * m) = Finset.Ico (-(m : ℤ)) (m : ℤ) := by
  rw [centeredFreqs_def]; congr 1 <;> omega
theorem centeredFreqs_odd (m : ℕ) : centeredFreqs (2 * m + 1) = Finset.Icc (-(m : ℤ)) (m : ℤ) := by
  ext k; rw [mem_centeredFreqs_iff, Finset.mem_Icc]; omega
theorem neg_mem_centeredFreqs_iff_of_odd {n : ℕ} (hn : Odd n) (k : ℤ) :
    -k ∈ centeredFreqs n ↔ k ∈ centeredFreqs n := by
  obtain ⟨m, rfl⟩ := hn; simp only [centeredFreqs_odd, Finset.mem_Icc]; omega
theorem neg_mem_centeredFreqs_of_ne_nyquist {n : ℕ} {k : ℤ} (hk : k ∈ centeredFreqs n)
    (hne : k ≠ -((n / 2 : ℕ) : ℤ)) : -k ∈ centeredFreqs n := by
  rw [mem_centeredFreqs_iff] at hk ⊢; omega

theorem intCast_injOn_centeredFreqs (n : ℕ) :
    Set.InjOn (fun k : ℤ ↦ (k : ZMod n)) (centeredFreqs n) := by
  intro k₁ hk₁ k₂ hk₂ h; dsimp only at h
  rw [Finset.mem_coe, mem_centeredFreqs_iff] at hk₁ hk₂
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ k₁ - k₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  have hlt : -(n : ℤ) < k₁ - k₂ ∧ k₁ - k₂ < (n : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  subst hq0; linarith

theorem sum_centeredFreqs_zmod {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (g : ZMod n → M) :
    ∑ k ∈ centeredFreqs n, g (k : ZMod n) = ∑ z : ZMod n, g z := by
  have hcard : (Finset.image (fun k : ℤ ↦ (k : ZMod n)) (centeredFreqs n)).card =
      Fintype.card (ZMod n) := by
    rw [Finset.card_image_of_injOn (intCast_injOn_centeredFreqs n), card_centeredFreqs, ZMod.card]
  have himg : Finset.image (fun k : ℤ ↦ (k : ZMod n)) (centeredFreqs n) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  rw [← himg, Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h ↦ intCast_injOn_centeredFreqs n hk₁ hk₂ h)]

/-- Centered Discrete Fourier Transform (`eq:rmk1`, line 848 of `test131.tex`). -/
noncomputable def centeredDFT {n : ℕ} (f : Fin n → ℂ) (k : ℤ) : ℂ :=
  (1 / (n : ℂ)) *
    ∑ j : Fin n, f j * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (n : ℂ))

/-- Centered Inverse Discrete Fourier Transform (`eq:rmk2`, line 855 of `test131.tex`). -/
noncomputable def centeredIDFT (n : ℕ) (ĉ : ℤ → ℂ) (j : Fin n) : ℂ :=
  ∑ k ∈ centeredFreqs n,
    ĉ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (n : ℂ))

theorem centeredDFT_def {n : ℕ} (f : Fin n → ℂ) (k : ℤ) :
    centeredDFT f k = (1 / (n : ℂ)) * ∑ j : Fin n,
      f j * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (n : ℂ)) := by rfl

theorem centeredIDFT_def (n : ℕ) (ĉ : ℤ → ℂ) (j : Fin n) :
    centeredIDFT n ĉ j = ∑ k ∈ centeredFreqs n,
      ĉ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (n : ℂ)) := by rfl

private lemma centeredDFT_eq_of_zmod_eq {n : ℕ} [NeZero n] (f : Fin n → ℂ) {k₁ k₂ : ℤ}
    (hk : (k₁ : ZMod n) = (k₂ : ZMod n)) : centeredDFT f k₁ = centeredDFT f k₂ := by
  rw [centeredDFT_def, centeredDFT_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ k₁ - k₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hk, sub_self]
  have hk1 : k₁ = k₂ + (n : ℤ) * q := by linarith
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ) * (j.val : ℂ) / (n : ℂ) =
      (-2 * (Real.pi : ℂ) * Complex.I * (k₂ : ℂ) * (j.val : ℂ) / (n : ℂ)) +
        ((-(q * (j.val : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hk1]; push_cast; field_simp [hn0]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Bridge identifying `centeredDFT f k` with `(n : ℂ)⁻¹ * 𝓕 f (k : ZMod n)`. -/
theorem centeredDFT_eq_zmod_dft {n : ℕ} [NeZero n] (f : Fin n → ℂ) (k : ℤ) :
    centeredDFT f k =
      (n : ℂ)⁻¹ * 𝓕 (fun x : ZMod n ↦ f ((ZMod.finEquiv n).symm x)) (k : ZMod n) := by
  rw [centeredDFT_def, ZMod.dft_apply, one_div]; congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun j ↦ ?_
  rw [finEquiv_toEquiv_apply, RingEquiv.symm_apply_apply, smul_eq_mul, finEquiv_apply_eq_intCast,
    show -(((j.val : ℤ) : ZMod n) * (k : ZMod n)) = ((-((j.val : ℤ) * k) : ℤ) : ZMod n) by
      push_cast; ring, ZMod.stdAddChar_coe]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((-((j.val : ℤ) * k) : ℤ)) : ℂ) / (n : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (j.val : ℂ) / (n : ℂ) := by push_cast; ring
  rw [hexp, mul_comm]

/-- Bridge identifying `centeredDFT f k` with `(1 / n) * stdDFT f k` for `0 ≤ k < n`. -/
theorem centeredDFT_eq_stdDFT {n : ℕ} (f : Fin n → ℂ) {k : ℤ} (hk0 : 0 ≤ k) (hkn : k < n) :
    centeredDFT f k = (1 / (n : ℂ)) * stdDFT f ⟨k.toNat, by omega⟩ := by
  rw [centeredDFT_def, stdDFT_def]
  have hcast : (k.toNat : ℂ) = (k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hk0
  simp only [hcast]

private lemma sum_exp_centered_orth {n : ℕ} (hn : 0 < n) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ∈ centeredFreqs n) (hk₂ : k₂ ∈ centeredFreqs n) :
    ∑ j : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (j.val : ℂ) / (n : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k₂ : ℂ) * (j.val : ℂ) / (n : ℂ)) =
      if k₁ = k₂ then (n : ℂ) else 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsum :
      ∑ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (j.val : ℂ) / (n : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k₂ : ℂ) * (j.val : ℂ) / (n : ℂ)) =
        ∑ z : ZMod n, ZMod.stdAddChar (z * ((k₁ - k₂ : ℤ) : ZMod n)) := by
    refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun j ↦ ?_
    rw [finEquiv_toEquiv_apply, finEquiv_apply_eq_intCast,
      show (((j.val : ℤ) : ZMod n) * ((k₁ - k₂ : ℤ) : ZMod n)) =
        ((((j.val : ℤ) * (k₁ - k₂)) : ℤ) : ZMod n) by push_cast; rfl,
      ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hsum]
  have hchar : ∑ z : ZMod n, ZMod.stdAddChar (z * ((k₁ - k₂ : ℤ) : ZMod n)) =
      if ((k₁ - k₂ : ℤ) : ZMod n) = 0 then (n : ℂ) else 0 := by
    split_ifs with h0
    · simp [h0, ZMod.card]
    · simp_rw [mul_comm _ ((k₁ - k₂ : ℤ) : ZMod n)]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h0)
  rw [hchar]
  have hiff : ((k₁ - k₂ : ℤ) : ZMod n) = 0 ↔ k₁ = k₂ :=
    ⟨fun h0 ↦ intCast_injOn_centeredFreqs n hk₁ hk₂ (sub_eq_zero.mp (by rwa [← Int.cast_sub])),
      by rintro rfl; simp⟩
  by_cases heq : k₁ = k₂
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr heq) h,
      ite_eq_left_iff.mpr fun h ↦ absurd heq h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) heq,
      ite_eq_right_iff.mpr fun h ↦ absurd h heq]

/-- Exact centered DFT/IDFT left inversion (`eq:rmk1` and `eq:rmk2`):
`centeredIDFT n (centeredDFT f) = f` for all `0 < n`. -/
theorem centeredIDFT_centeredDFT {n : ℕ} (hn : 0 < n) (f : Fin n → ℂ) :
    centeredIDFT n (centeredDFT f) = f := by
  have : NeZero n := ⟨hn.ne'⟩
  ext j; rw [centeredIDFT_def]
  have hterm : ∀ k : ℤ,
      centeredDFT f k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (n : ℂ)) =
        (n : ℂ)⁻¹ * 𝓕 (fun x : ZMod n ↦ f ((ZMod.finEquiv n).symm x)) (k : ZMod n) *
          ZMod.stdAddChar ((k : ZMod n) * ZMod.finEquiv n j) := fun k ↦ by
    rw [centeredDFT_eq_zmod_dft]; congr 1
    rw [finEquiv_apply_eq_intCast, show (k : ZMod n) * ((j.val : ℤ) : ZMod n) =
        (((k * (j.val : ℤ) : ℤ)) : ZMod n) by push_cast; rfl, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  simp_rw [hterm]
  have hswap : ∑ k ∈ centeredFreqs n, (n : ℂ)⁻¹ *
        𝓕 (fun x : ZMod n ↦ f ((ZMod.finEquiv n).symm x)) (k : ZMod n) *
        ZMod.stdAddChar ((k : ZMod n) * ZMod.finEquiv n j) =
      (n : ℂ)⁻¹ * ∑ k : ZMod n, ZMod.stdAddChar (k * ZMod.finEquiv n j) *
        𝓕 (fun x : ZMod n ↦ f ((ZMod.finEquiv n).symm x)) k := by
    rw [Finset.mul_sum, ← sum_centeredFreqs_zmod]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [hswap]
  have hinv := congrFun (ZMod.dft.symm_apply_apply (fun x : ZMod n ↦ f ((ZMod.finEquiv n).symm x)))
    (ZMod.finEquiv n j)
  rw [ZMod.invDFT_apply, smul_eq_mul, RingEquiv.symm_apply_apply] at hinv; exact hinv

/-- Exact centered DFT/IDFT right inversion on `centeredFreqs n`. -/
theorem centeredDFT_centeredIDFT {n : ℕ} (hn : 0 < n) (ĉ : ℤ → ℂ) {k : ℤ}
    (hk : k ∈ centeredFreqs n) : centeredDFT (centeredIDFT n ĉ) k = ĉ k := by
  rw [centeredDFT_def]
  have hsum : ∑ j : Fin n, centeredIDFT n ĉ j *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (n : ℂ)) =
      ∑ m ∈ centeredFreqs n, ĉ m * (if m = k then (n : ℂ) else 0) := by
    simp_rw [centeredIDFT_def, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmul : ∀ j : Fin n, ĉ m *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j.val : ℂ) / (n : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (n : ℂ)) =
        ĉ m * (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j.val : ℂ) / (n : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (n : ℂ))) :=
      fun j ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum, sum_exp_centered_orth hn hm hk]
  rw [hsum, Finset.sum_eq_single k]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hn0]
  · intro m _ hmk; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmk, mul_zero]
  · intro hnot; exact absurd hk hnot

/-- Hermitian conjugate symmetry of `centeredDFT` for real sequences (`eq:rmkdft`, line 2077). -/
theorem centeredDFT_real_conj {n : ℕ} (x : Fin n → ℝ) (k : ℤ) :
    centeredDFT (fun j ↦ (x j : ℂ)) (-k) = starRingEnd ℂ (centeredDFT (fun j ↦ (x j : ℂ)) k) := by
  rw [centeredDFT_def, centeredDFT_def, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  congr 2; push_cast; ring

theorem norm_centeredDFT_real_neg {n : ℕ} (x : Fin n → ℝ) (k : ℤ) :
    ‖centeredDFT (fun j ↦ (x j : ℂ)) (-k)‖ = ‖centeredDFT (fun j ↦ (x j : ℂ)) k‖ := by
  rw [centeredDFT_real_conj, Complex.norm_conj]

/-- At the Nyquist mode `-(m : ℤ)` for even length `n = 2 * m`, the centered DFT of a real
sequence has vanishing imaginary part. -/
theorem im_centeredDFT_real_nyquist {m : ℕ} (x : Fin (2 * m) → ℝ) :
    (centeredDFT (fun j ↦ (x j : ℂ)) (-(m : ℤ))).im = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [centeredDFT_def]
  · have : NeZero (2 * m) := ⟨by omega⟩
    have hconj : starRingEnd ℂ (centeredDFT (fun j ↦ (x j : ℂ)) (-(m : ℤ))) =
        centeredDFT (fun j ↦ (x j : ℂ)) (-(m : ℤ)) := by
      rw [← centeredDFT_real_conj, neg_neg]; refine centeredDFT_eq_of_zmod_eq _ ?_
      have h0 : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
      have hm2 : ((m : ℤ) : ZMod (2 * m)) + ((m : ℤ) : ZMod (2 * m)) = 0 := by
        calc ((m : ℤ) : ZMod (2 * m)) + ((m : ℤ) : ZMod (2 * m))
            = ((2 * m : ℕ) : ZMod (2 * m)) := by push_cast; ring
          _ = 0 := h0
      rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left hm2
    exact Complex.conj_eq_iff_im.mp hconj

end DiscreteFourierTransform

/-! ### Section 2: Trigonometric Interpolation & Fourier Spectral Calculus (§2.4, §2.4.1) -/

section TrigonometricInterpolation

/-- Equispaced discretization nodes on `[0, L]` (`eq:fournodes`, line 1117 of `test131.tex`):
`t_j = (j / n) * L`. -/
noncomputable def equispacedNode (L : ℝ) (n : ℕ) (j : Fin n) : ℝ := (j.val : ℝ) / (n : ℝ) * L

theorem equispacedNode_def (L : ℝ) (n : ℕ) (j : Fin n) :
    equispacedNode L n j = (j.val : ℝ) / (n : ℝ) * L := by rfl
theorem equispacedNode_zero (L : ℝ) {n : ℕ} (hn : 0 < n) :
    equispacedNode L n ⟨0, hn⟩ = 0 := by simp [equispacedNode_def]

theorem equispacedNode_mem_Icc {L : ℝ} (hL : 0 ≤ L) (n : ℕ) (j : Fin n) :
    equispacedNode L n j ∈ Set.Icc 0 L := by
  rw [equispacedNode_def, Set.mem_Icc]
  by_cases hn : n = 0
  · exact absurd j.isLt (by omega)
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact ⟨by positivity,
      mul_le_of_le_one_left hL ((div_le_one hpos).mpr (by exact_mod_cast j.isLt.le))⟩

/-- Truncated centered Fourier series (`eq:dft3`, line 872 of `test131.tex`) on `[0, L]`:
`t ↦ ∑_{k ∈ centeredFreqs n} ĉ_k exp(2π i k t / L)`. -/
noncomputable def trigInterp (n : ℕ) (L : ℝ) (ĉ : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ centeredFreqs n, ĉ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (L : ℂ))

theorem trigInterp_def (n : ℕ) (L : ℝ) (ĉ : ℤ → ℂ) (t : ℝ) :
    trigInterp n L ĉ t =
      ∑ k ∈ centeredFreqs n,
        ĉ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (L : ℂ)) := by rfl

@[simp] theorem trigInterp_zero (n : ℕ) (L : ℝ) (t : ℝ) : trigInterp n L 0 t = 0 := by
  simp [trigInterp_def]
theorem trigInterp_add (n : ℕ) (L : ℝ) (ĉ₁ ĉ₂ : ℤ → ℂ) (t : ℝ) :
    trigInterp n L (ĉ₁ + ĉ₂) t = trigInterp n L ĉ₁ t + trigInterp n L ĉ₂ t := by
  simp [trigInterp_def, add_mul, Finset.sum_add_distrib]
theorem trigInterp_smul (n : ℕ) (L : ℝ) (α : ℂ) (ĉ : ℤ → ℂ) (t : ℝ) :
    trigInterp n L (α • ĉ) t = α * trigInterp n L ĉ t := by
  simp [trigInterp_def, Finset.mul_sum, mul_assoc]

@[simp] theorem trigInterp_equispacedNode {n : ℕ} {L : ℝ} (hL : L ≠ 0) (ĉ : ℤ → ℂ) (j : Fin n) :
    trigInterp n L ĉ (equispacedNode L n j) = centeredIDFT n ĉ j := by
  rw [trigInterp_def, centeredIDFT_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2; have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [equispacedNode_def]; push_cast; field_simp [hLC]

theorem trigInterp_centeredDFT_equispacedNode {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : L ≠ 0)
    (f : Fin n → ℂ) (j : Fin n) :
    trigInterp n L (centeredDFT f) (equispacedNode L n j) = f j := by
  rw [trigInterp_equispacedNode hL, centeredIDFT_centeredDFT hn]

theorem periodic_trigInterp (n : ℕ) {L : ℝ} (hL : L ≠ 0) (ĉ : ℤ → ℂ) :
    Function.Periodic (trigInterp n L ĉ) L := fun t ↦ by
  rw [trigInterp_def, trigInterp_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t + L : ℝ) : ℂ) / (L : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) / (L : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hLC]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[fun_prop] theorem contDiff_trigInterp (n : ℕ) (L : ℝ) (ĉ : ℤ → ℂ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (trigInterp n L ĉ) := by
  have heq : trigInterp n L ĉ = fun t : ℝ ↦ ∑ k ∈ centeredFreqs n,
      ĉ k * Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)) * (t : ℂ)) := by
    ext t; rw [trigInterp_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2; ring
  rw [heq]; refine ContDiff.sum fun k _ ↦ contDiff_const.mul (Complex.contDiff_exp.comp ?_)
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.of_le le_top)

/-- For odd `n`, Hermitian symmetry `ĉ(-k) = conj(ĉ(k))` implies `trigInterp n L ĉ` is
real-valued everywhere on `ℝ`. -/
theorem im_trigInterp_eq_zero_of_odd {n : ℕ} (hn : Odd n) (L : ℝ) {ĉ : ℤ → ℂ}
    (hsymm : ∀ k ∈ centeredFreqs n, ĉ (-k) = starRingEnd ℂ (ĉ k)) (t : ℝ) :
    (trigInterp n L ĉ t).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_; rw [trigInterp_def, map_sum]
  refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ (neg_mem_centeredFreqs_iff_of_odd hn k).mpr hk)
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun k hk ↦ ⟨-k, (neg_mem_centeredFreqs_iff_of_odd hn k).mpr hk, neg_neg k⟩)
    (fun k hk ↦ ?_)
  rw [map_mul, ← hsymm k hk, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  congr 2; push_cast; ring

/-- For general `n`, Hermitian symmetry away from the Nyquist mode together with vanishing of
the Nyquist mode when `Even n` implies `trigInterp n L ĉ` is real-valued everywhere on `ℝ`. -/
theorem im_trigInterp_eq_zero_of_nyquist_zero {n : ℕ} (L : ℝ) {ĉ : ℤ → ℂ}
    (hsymm : ∀ k ∈ centeredFreqs n, -k ∈ centeredFreqs n → ĉ (-k) = starRingEnd ℂ (ĉ k))
    (hnyq : Even n → ĉ (-((n / 2 : ℕ) : ℤ)) = 0) (t : ℝ) :
    (trigInterp n L ĉ t).im = 0 := by
  rcases Nat.even_or_odd n with hev | hodd
  · by_cases hn0 : n = 0
    · subst hn0; simp [trigInterp_def, centeredFreqs]
    · refine Complex.conj_eq_iff_im.mp ?_
      let S : Finset ℤ := (centeredFreqs n).erase (-((n / 2 : ℕ) : ℤ))
      have hmem : -((n / 2 : ℕ) : ℤ) ∈ centeredFreqs n := by rw [mem_centeredFreqs_iff]; omega
      have hS_neg : ∀ k ∈ S, -k ∈ S := fun k hk ↦ by
        rw [Finset.mem_erase, mem_centeredFreqs_iff] at hk ⊢; obtain ⟨m, rfl⟩ := hev
        refine ⟨by omega, ⟨by omega, by omega⟩⟩
      rw [trigInterp_def, ← Finset.add_sum_erase (centeredFreqs n) _ hmem, hnyq hev, zero_mul,
        zero_add, map_sum]
      refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hS_neg k hk)
        (fun _ _ _ _ h ↦ neg_injective h)
        (fun k hk ↦ ⟨-k, hS_neg k hk, neg_neg k⟩) (fun k hk ↦ ?_)
      have hk_mem := (Finset.mem_erase.mp hk).2
      have hnk_mem := (Finset.mem_erase.mp (hS_neg k hk)).2
      rw [map_mul, ← hsymm k hk_mem hnk_mem, ← Complex.exp_conj]
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      congr 2; push_cast; ring
  · exact im_trigInterp_eq_zero_of_odd hodd L (fun k hk ↦ hsymm k hk
      ((neg_mem_centeredFreqs_iff_of_odd hodd k).mpr hk)) t

/-- Spectral differentiation multiplier (`eq:dftdiff`, line 895 of `test131.tex` without the
extraneous `1 / n`): `k ↦ (2π i k / L) * ĉ_k`. -/
noncomputable def fourierDiffCoeffs (L : ℝ) (ĉ : ℤ → ℂ) (k : ℤ) : ℂ :=
  (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)) * ĉ k

theorem fourierDiffCoeffs_def (L : ℝ) (ĉ : ℤ → ℂ) (k : ℤ) :
    fourierDiffCoeffs L ĉ k = (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)) * ĉ k := by rfl

/-- Exact spectral differentiation of `trigInterp`: `HasDerivAt` version. -/
theorem hasDerivAt_trigInterp {n : ℕ} (L : ℝ) (ĉ : ℤ → ℂ) (t : ℝ) :
    HasDerivAt (trigInterp n L ĉ) (trigInterp n L (fourierDiffCoeffs L ĉ) t) t := by
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)
  have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
  have hmul := ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hlin).const_mul (ĉ k)
  have hexp : c * (t : ℂ) = 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (L : ℂ) := by
    dsimp [c]; ring
  refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · congr 2; dsimp [c]; ring
  · rw [hexp, fourierDiffCoeffs_def]; dsimp [c]; ring

/-- Exact spectral differentiation of `trigInterp`: `deriv` version. -/
theorem deriv_trigInterp (n : ℕ) (L : ℝ) (ĉ : ℤ → ℂ) (t : ℝ) :
    deriv (trigInterp n L ĉ) t = trigInterp n L (fourierDiffCoeffs L ĉ) t :=
  (hasDerivAt_trigInterp L ĉ t).deriv

/-- Spectral integration coefficients (`eq:dftint`, lines 927–929 without extraneous `1 / n`). -/
noncomputable def fourierIntCoeffs (L : ℝ) (n : ℕ) (ĉ : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k = 0 then
    -∑ m ∈ (centeredFreqs n).erase 0, (L : ℂ) * ĉ m / (2 * Real.pi * Complex.I * (m : ℂ))
  else (L : ℂ) * ĉ k / (2 * Real.pi * Complex.I * (k : ℂ))

theorem fourierIntCoeffs_def (L : ℝ) (n : ℕ) (ĉ : ℤ → ℂ) (k : ℤ) :
    fourierIntCoeffs L n ĉ k =
      if k = 0 then
        -∑ m ∈ (centeredFreqs n).erase 0, (L : ℂ) * ĉ m / (2 * Real.pi * Complex.I * (m : ℂ))
      else (L : ℂ) * ĉ k / (2 * Real.pi * Complex.I * (k : ℂ)) := by rfl

@[simp] theorem trigInterp_fourierIntCoeffs_zero {n : ℕ} (hn : 0 < n) (L : ℝ) (ĉ : ℤ → ℂ) :
    trigInterp n L (fourierIntCoeffs L n ĉ) 0 = 0 := by
  rw [trigInterp_def, ← Finset.add_sum_erase (centeredFreqs n) _ (zero_mem_centeredFreqs hn)]
  simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
    fourierIntCoeffs_def, ↓reduceIte]
  have hsum : ∑ k ∈ (centeredFreqs n).erase 0,
      (if k = 0 then
        -∑ m ∈ (centeredFreqs n).erase 0, (L : ℂ) * ĉ m / (2 * Real.pi * Complex.I * (m : ℂ))
      else (L : ℂ) * ĉ k / (2 * Real.pi * Complex.I * (k : ℂ))) =
      ∑ k ∈ (centeredFreqs n).erase 0, (L : ℂ) * ĉ k / (2 * Real.pi * Complex.I * (k : ℂ)) :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1
  rw [hsum, neg_add_cancel]

/-- Exact spectral integration of `trigInterp` (`eq:dftint`, lines 913–929). -/
theorem integral_trigInterp {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : L ≠ 0) (ĉ : ℤ → ℂ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, trigInterp n L ĉ x =
      trigInterp n L (fourierIntCoeffs L n ĉ) t + ĉ 0 * (t : ℂ) := by
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun τ ↦ trigInterp n L (fourierIntCoeffs L n ĉ) τ + ĉ 0 * (τ : ℂ))
      (trigInterp n L ĉ x) x := fun x ↦ by
    have hadd := (hasDerivAt_trigInterp (n := n) L (fourierIntCoeffs L n ĉ) x).add
      (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul (ĉ 0) :
        HasDerivAt (fun τ : ℝ ↦ ĉ 0 * (τ : ℂ)) (ĉ 0) x)
    refine hadd.congr_deriv ?_
    rw [trigInterp_def, trigInterp_def,
      ← Finset.add_sum_erase (centeredFreqs n) _ (zero_mem_centeredFreqs hn),
      ← Finset.add_sum_erase (centeredFreqs n) _ (zero_mem_centeredFreqs hn)]
    simp only [fourierDiffCoeffs_def, Int.cast_zero, mul_zero, zero_mul, zero_div,
      Complex.exp_zero, mul_one, zero_add]
    rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    have hden : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk0]
    rw [fourierIntCoeffs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    congr 1; field_simp [hLC, hden]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
    (fun x _ ↦ hderiv x) ((contDiff_trigInterp n L ĉ 0).continuous.intervalIntegrable _ _)
  simpa [trigInterp_fourierIntCoeffs_zero hn] using hftc

theorem integral_trigInterp_of_mean_zero {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : L ≠ 0)
    {ĉ : ℤ → ℂ} (h0 : ĉ 0 = 0) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, trigInterp n L ĉ x = trigInterp n L (fourierIntCoeffs L n ĉ) t := by
  rw [integral_trigInterp hn hL, h0, zero_mul, add_zero]

/-- Periodicity of the antiderivative of `trigInterp n L ĉ` holds iff the zero mode `ĉ 0 = 0`
(lines 917–918 of `test131.tex`). -/
theorem periodic_integral_trigInterp_iff {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : L ≠ 0)
    (ĉ : ℤ → ℂ) :
    Function.Periodic (fun t ↦ ∫ x in (0 : ℝ)..t, trigInterp n L ĉ x) L ↔ ĉ 0 = 0 := by
  constructor
  · intro hper; have h0 := hper 0; dsimp only at h0
    have hp := periodic_trigInterp n hL (fourierIntCoeffs L n ĉ) 0
    rw [zero_add] at hp
    rw [zero_add, intervalIntegral.integral_same, integral_trigInterp hn hL, hp,
      trigInterp_fourierIntCoeffs_zero hn, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr hL)
  · intro h0 t; dsimp only
    rw [integral_trigInterp_of_mean_zero hn hL h0, integral_trigInterp_of_mean_zero hn hL h0]
    exact periodic_trigInterp n hL (fourierIntCoeffs L n ĉ) t

/-- Literal printed spectral differentiation formula `eq:dftdiff` (line 895 of `test131.tex`). -/
noncomputable def printedFourierDiff (n : ℕ) (L : ℝ) (ĉ : ℤ → ℂ) (t : ℝ) : ℂ :=
  (1 / (n : ℂ)) * trigInterp n L (fourierDiffCoeffs L ĉ) t

/-- Literal printed spectral integration formula `eq:dftint` (line 922 of `test131.tex`). -/
noncomputable def printedFourierInt (n : ℕ) (L : ℝ) (ĉ : ℤ → ℂ) (t : ℝ) : ℂ :=
  (1 / (n : ℂ)) * trigInterp n L (fourierIntCoeffs L n ĉ) t

/-- Erratum 3a counterexample (`eq:dftdiff`, line 895). -/
theorem erratum_printedFourierDiff_counterexample :
    let f : Fin 4 → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / 4)
    let ĉ := centeredDFT f
    (∀ k ∈ centeredFreqs 4, ĉ k = if k = 1 then 1 else 0) ∧
      (∀ x : ℝ, trigInterp 4 1 ĉ x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) ∧
      deriv (trigInterp 4 1 ĉ) 0 = 2 * Real.pi * Complex.I ∧
      printedFourierDiff 4 1 ĉ 0 = (Real.pi / 2 : ℂ) * Complex.I ∧
      printedFourierDiff 4 1 ĉ 0 ≠ deriv (trigInterp 4 1 ĉ) 0 := by
  intro f ĉ
  have hfreq : centeredFreqs 4 = {-2, -1, 0, 1} := by decide
  have hf_eq : f = centeredIDFT 4 (fun m ↦ if m = 1 then 1 else 0) := by
    ext j; rw [centeredIDFT_def, hfreq]; simp [f]
  have hĉ : ∀ k ∈ centeredFreqs 4, ĉ k = if k = 1 then 1 else 0 := fun k hk ↦ by
    rw [show ĉ k = centeredDFT f k from rfl, hf_eq, centeredDFT_centeredIDFT (by omega) _ hk]
  have hinterp : ∀ x : ℝ,
      trigInterp 4 1 ĉ x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := fun x ↦ by
    rw [trigInterp_def, Finset.sum_eq_single (1 : ℤ)]
    · rw [hĉ 1 (by decide)]; simp
    · intro k hk hk1; rw [hĉ k hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk1, zero_mul]
    · intro hnot; exact absurd (by decide : (1 : ℤ) ∈ centeredFreqs 4) hnot
  have hder : deriv (trigInterp 4 1 ĉ) 0 = 2 * Real.pi * Complex.I := by
    rw [deriv_trigInterp, trigInterp_def, Finset.sum_eq_single (1 : ℤ)]
    · rw [fourierDiffCoeffs_def, hĉ 1 (by decide)]; simp
    · intro k hk hk1
      rw [fourierDiffCoeffs_def, hĉ k hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk1, mul_zero,
        zero_mul]
    · intro hnot; exact absurd (by decide : (1 : ℤ) ∈ centeredFreqs 4) hnot
  have hpr : printedFourierDiff 4 1 ĉ 0 = (Real.pi / 2 : ℂ) * Complex.I := by
    rw [printedFourierDiff, ← deriv_trigInterp, hder]; push_cast; ring
  have hne : printedFourierDiff 4 1 ĉ 0 ≠ deriv (trigInterp 4 1 ĉ) 0 := by
    rw [hpr, hder]; intro h
    have him := congrArg Complex.im h
    rw [show ((Real.pi : ℂ) / 2) = (((Real.pi / 2 : ℝ) : ℂ)) by push_cast; rfl,
      show (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ) : ℂ)) by push_cast; rfl] at him
    simp at him; linarith [Real.pi_pos]
  exact ⟨hĉ, hinterp, hder, hpr, hne⟩

/-- Erratum 3b counterexample (`eq:dftint`, line 922). -/
theorem erratum_printedFourierInt_counterexample :
    let f : Fin 4 → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / 4)
    let ĉ := centeredDFT f
    ĉ 0 = 0 ∧
      (∫ x in (0 : ℝ)..(1 / 4 : ℝ), trigInterp 4 1 ĉ x) =
        (Complex.I - 1) / (2 * Real.pi * Complex.I) ∧
      printedFourierInt 4 1 ĉ (1 / 4) =
        (1 / 4 : ℂ) * ((Complex.I - 1) / (2 * Real.pi * Complex.I)) ∧
      printedFourierInt 4 1 ĉ (1 / 4) ≠
        ∫ x in (0 : ℝ)..(1 / 4 : ℝ), trigInterp 4 1 ĉ x := by
  intro f ĉ
  have hĉ := erratum_printedFourierDiff_counterexample.1
  have h0 : ĉ 0 = 0 := hĉ 0 (by decide); have h1 : ĉ 1 = 1 := hĉ 1 (by decide)
  have hm2 : ĉ (-2) = 0 := hĉ (-2) (by decide); have hm1 : ĉ (-1) = 0 := hĉ (-1) (by decide)
  have hfreq : centeredFreqs 4 = {-2, -1, 0, 1} := by decide
  have hi0 : fourierIntCoeffs 1 4 ĉ 0 = -(1 / (2 * Real.pi * Complex.I)) := by
    have her : (centeredFreqs 4).erase 0 = {-2, -1, 1} := by decide
    rw [fourierIntCoeffs_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, her,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hm2, hm1, h1]; simp
  have hi1 : fourierIntCoeffs 1 4 ĉ 1 = 1 / (2 * Real.pi * Complex.I) := by
    rw [fourierIntCoeffs_def, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, h1]; simp
  have hint : (∫ x in (0 : ℝ)..(1 / 4 : ℝ), trigInterp 4 1 ĉ x) =
      (Complex.I - 1) / (2 * Real.pi * Complex.I) := by
    rw [integral_trigInterp_of_mean_zero (by omega) one_ne_zero h0, trigInterp_def, hfreq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hfm2 : fourierIntCoeffs 1 4 ĉ (-2) = 0 := by
      rw [fourierIntCoeffs_def, ite_eq_right_iff.mpr (by decide), hm2, mul_zero, zero_div]
    have hfm1 : fourierIntCoeffs 1 4 ĉ (-1) = 0 := by
      rw [fourierIntCoeffs_def, ite_eq_right_iff.mpr (by decide), hm1, mul_zero, zero_div]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) /
        ((1 : ℝ) : ℂ)) = Complex.I := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) /
          ((1 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    rw [hfm2, hfm1, hi0, hi1, hexp]
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, zero_mul, zero_add]
    ring
  have hpr : printedFourierInt 4 1 ĉ (1 / 4) =
      (1 / 4 : ℂ) * ((Complex.I - 1) / (2 * Real.pi * Complex.I)) := by
    rw [printedFourierInt, ← integral_trigInterp_of_mean_zero (by omega) one_ne_zero h0, hint]
    push_cast; rfl
  have hne : printedFourierInt 4 1 ĉ (1 / 4) ≠
      ∫ x in (0 : ℝ)..(1 / 4 : ℝ), trigInterp 4 1 ĉ x := by
    rw [hpr, hint]; intro h
    have hnz : (Complex.I - 1) / (2 * Real.pi * Complex.I) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (fun hi ↦ by have := congrArg Complex.re hi; simp at this))
        (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    have h14 : (1 / 4 : ℂ) = 1 :=
      mul_right_cancel₀ hnz (by simpa using h : (1 / 4 : ℂ) * _ = 1 * _)
    norm_num at h14
  exact ⟨h0, hint, hpr, hne⟩

end TrigonometricInterpolation

/-! ### Section 3: Gaussian Filter, Circular Convolution, and Errata (§2.5) -/

section GaussianFilterAndConvolution

/-- Continuous Gaussian impulse response (`eq:filter1`, line 941 of `test131.tex`):
`g(x) = a * exp(-π * a^2 * x^2)`. -/
noncomputable def gaussianFilterKernel (a x : ℝ) : ℝ := a * Real.exp (-Real.pi * a ^ 2 * x ^ 2)

/-- Gaussian frequency multiplier (`eq:filter2`, line 950 of `test131.tex`):
`ĝ_k = exp(-π * k^2 / a^2)`. -/
noncomputable def gaussianFreqMultiplier (a : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-Real.pi * (k : ℝ) ^ 2 / a ^ 2)

/-- Spectral Gaussian filter acting on Fourier coefficients (`eq:filterf1`, line 963):
`ĥ_k = exp(-π * k^2 / a^2) * ĉ_k`. -/
noncomputable def fourierGaussianFilter (a : ℝ) (ĉ : ℤ → ℂ) (k : ℤ) : ℂ :=
  (gaussianFreqMultiplier a k : ℂ) * ĉ k

theorem gaussianFilterKernel_def (a x : ℝ) :
    gaussianFilterKernel a x = a * Real.exp (-Real.pi * a ^ 2 * x ^ 2) := by rfl
theorem gaussianFreqMultiplier_def (a : ℝ) (k : ℤ) :
    gaussianFreqMultiplier a k = Real.exp (-Real.pi * (k : ℝ) ^ 2 / a ^ 2) := by rfl
theorem fourierGaussianFilter_def (a : ℝ) (ĉ : ℤ → ℂ) (k : ℤ) :
    fourierGaussianFilter a ĉ k = (gaussianFreqMultiplier a k : ℂ) * ĉ k := by rfl

@[simp, grind =] theorem gaussianFreqMultiplier_zero (a : ℝ) :
    gaussianFreqMultiplier a 0 = 1 := by simp [gaussianFreqMultiplier_def]
@[simp, grind =] theorem gaussianFreqMultiplier_neg (a : ℝ) (k : ℤ) :
    gaussianFreqMultiplier a (-k) = gaussianFreqMultiplier a k := by
  simp [gaussianFreqMultiplier_def]

/-- Exact circular convolution normalized by `1 / n` on `Fin n`:
`(1 / n) ∑_{m=0}^{n-1} g_m f_{(j - m) mod n}`. -/
noncomputable def circularConvFin {n : ℕ} (g f : Fin n → ℂ) (j : Fin n) : ℂ :=
  if hn : 0 < n then
    (1 / (n : ℂ)) * ∑ m : Fin n, g m * f ⟨(j.val + n - m.val) % n, Nat.mod_lt _ hn⟩
  else 0

theorem circularConvFin_def {n : ℕ} (hn : 0 < n) (g f : Fin n → ℂ) (j : Fin n) :
    circularConvFin g f j =
      (1 / (n : ℂ)) * ∑ m : Fin n, g m * f ⟨(j.val + n - m.val) % n, Nat.mod_lt _ hn⟩ := by
  rw [circularConvFin]; split_ifs; rfl

private lemma finEquiv_nat_apply {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ r =>
    change (i : ZMod (r + 1)) = (i.val : ZMod (r + 1))
    apply Fin.ext; exact (Nat.mod_eq_of_lt i.isLt).symm

private lemma fin_sub_mod_eq_zmod {n : ℕ} [NeZero n] (hn : 0 < n) (j m : Fin n) :
    ZMod.finEquiv n ⟨(j.val + n - m.val) % n, Nat.mod_lt _ hn⟩ =
      ZMod.finEquiv n j - ZMod.finEquiv n m := by
  rw [finEquiv_nat_apply, finEquiv_nat_apply, finEquiv_nat_apply]
  simp only [ZMod.natCast_mod, Nat.cast_sub (by have := m.isLt; omega : m.val ≤ j.val + n),
    Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Exact circular convolution theorem for `centeredIDFT`:
`centeredIDFT n (fun k ↦ gHat k * fHat k) j` equals
`circularConvFin (centeredIDFT n gHat) (centeredIDFT n fHat) j`. -/
theorem centeredIDFT_mul_eq_circularConv {n : ℕ} (hn : 0 < n) (gHat fHat : ℤ → ℂ) (j : Fin n) :
    centeredIDFT n (fun k ↦ gHat k * fHat k) j =
      circularConvFin (centeredIDFT n gHat) (centeredIDFT n fHat) j := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [circularConvFin_def hn]
  have hconv :
      ∑ m : Fin n, centeredIDFT n gHat m *
          centeredIDFT n fHat ⟨(j.val + n - m.val) % n, Nat.mod_lt _ hn⟩ =
        ∑ k₁ ∈ centeredFreqs n, gHat k₁ * fHat k₁ *
          Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (j.val : ℂ) / (n : ℂ)) * (n : ℂ) := by
    simp_rw [centeredIDFT_def, Finset.sum_mul, Finset.mul_sum]
    have hswap :
        ∑ m : Fin n, ∑ k₁ ∈ centeredFreqs n, ∑ k₂ ∈ centeredFreqs n,
            gHat k₁ * Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (m.val : ℂ) / (n : ℂ)) *
              (fHat k₂ * Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) *
                (((j.val + n - m.val) % n : ℕ) : ℂ) / (n : ℂ))) =
          ∑ k₁ ∈ centeredFreqs n, ∑ k₂ ∈ centeredFreqs n, gHat k₁ * fHat k₂ *
              Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * (j.val : ℂ) / (n : ℂ)) *
              ∑ m : Fin n,
                Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (m.val : ℂ) / (n : ℂ)) *
                  Complex.exp (-2 * Real.pi * Complex.I * (k₂ : ℂ) * (m.val : ℂ) / (n : ℂ)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_le : m.val ≤ j.val + n := by have := m.isLt; omega
      have hq_nat : (((j.val + n - m.val) % n : ℕ) : ℤ) =
          (j.val : ℤ) - (m.val : ℤ) + (n : ℤ) * (1 - (((j.val + n - m.val) / n : ℕ) : ℤ)) := by
        have hdiv : (n : ℤ) * (((j.val + n - m.val) / n : ℕ) : ℤ) +
            (((j.val + n - m.val) % n : ℕ) : ℤ) = (j.val : ℤ) + n - m.val := by
          exact_mod_cast (show n * ((j.val + n - m.val) / n) + (j.val + n - m.val) % n =
            j.val + n - m.val from Nat.div_add_mod (j.val + n - m.val) n)
        linarith
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) *
            (((j.val + n - m.val) % n : ℕ) : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * (j.val : ℂ) / (n : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k₂ : ℂ) * (m.val : ℂ) / (n : ℂ)) := by
        have hC : (((j.val + n - m.val) % n : ℕ) : ℂ) = (j.val : ℂ) - (m.val : ℂ) +
            (n : ℂ) * ((1 - (((j.val + n - m.val) / n : ℕ) : ℤ) : ℤ) : ℂ) := by
          have := congrArg ((↑) : ℤ → ℂ) hq_nat
          simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one]
            using this
        rw [hC]
        have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (k₂ : ℂ) * ((j.val : ℂ) - (m.val : ℂ) +
              (n : ℂ) * ((1 - (((j.val + n - m.val) / n : ℕ) : ℤ) : ℤ) : ℂ)) / (n : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I * (k₂ : ℂ) * (j.val : ℂ) / (n : ℂ)) +
              (-2 * (Real.pi : ℂ) * Complex.I * (k₂ : ℂ) * (m.val : ℂ) / (n : ℂ)) +
              ((k₂ * (1 - (((j.val + n - m.val) / n : ℕ) : ℤ)) : ℤ) : ℂ) *
                (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; field_simp [hn0]; ring
        rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp]; ring
    rw [hswap]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    have hterm : ∀ k₂ ∈ centeredFreqs n, gHat k₁ * fHat k₂ *
          Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * (j.val : ℂ) / (n : ℂ)) *
          ∑ m : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (m.val : ℂ) / (n : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k₂ : ℂ) * (m.val : ℂ) / (n : ℂ)) =
        if k₁ = k₂ then gHat k₁ * fHat k₁ *
          Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (j.val : ℂ) / (n : ℂ)) * (n : ℂ)
        else 0 := fun k₂ hk₂ ↦ by
      rw [sum_exp_centered_orth hn hk₁ hk₂]; split_ifs with heq
      · subst heq; rfl
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hk₁ h]
  rw [hconv, centeredIDFT_def, Finset.mul_sum]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hn0]

theorem centeredIDFT_fourierGaussianFilter_eq_circularConv {n : ℕ} (hn : 0 < n) (a : ℝ)
    (f : Fin n → ℂ) (j : Fin n) :
    centeredIDFT n (fourierGaussianFilter a (centeredDFT f)) j =
      circularConvFin (centeredIDFT n (fun k ↦ (gaussianFreqMultiplier a k : ℂ))) f j := by
  have h := centeredIDFT_mul_eq_circularConv hn (fun k ↦ (gaussianFreqMultiplier a k : ℂ))
    (centeredDFT f) j
  have heq : fourierGaussianFilter a (centeredDFT f) =
      fun k ↦ (gaussianFreqMultiplier a k : ℂ) * centeredDFT f k := by rfl
  rw [heq, h, centeredIDFT_centeredDFT hn f]

/-- Bridge connecting `circularConvFin` to `ZMod.cyclicConv` from
`PaperLib.Analysis.Fourier.CyclicPlancherel`. -/
theorem circularConvFin_eq_zmod_cyclicConv {n : ℕ} (hn : 0 < n) (g f : Fin n → ℂ) (j : Fin n) :
    circularConvFin g f j =
      (1 / (n : ℂ)) *
        let _ : NeZero n := ⟨hn.ne'⟩
        ZMod.cyclicConv (fun z ↦ g ((ZMod.finEquiv n).symm z))
          (fun z ↦ f ((ZMod.finEquiv n).symm z)) (ZMod.finEquiv n j) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [circularConvFin_def hn, ZMod.cyclicConv_apply]
  congr 1; refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun m ↦ ?_
  rw [finEquiv_toEquiv_apply, RingEquiv.symm_apply_apply, ← fin_sub_mod_eq_zmod hn,
    RingEquiv.symm_apply_apply]

theorem fourierGaussianFilter_hermitian (a : ℝ) {ĉ : ℤ → ℂ}
    (hsymm : ∀ k : ℤ, ĉ (-k) = starRingEnd ℂ (ĉ k)) (k : ℤ) :
    fourierGaussianFilter a ĉ (-k) = starRingEnd ℂ (fourierGaussianFilter a ĉ k) := by
  rw [fourierGaussianFilter_def, fourierGaussianFilter_def, gaussianFreqMultiplier_neg,
    hsymm k, map_mul, Complex.conj_ofReal]

/-- The discrete Gaussian filter weights `centeredIDFT n (fun k ↦ (gaussianFreqMultiplier a k : ℂ))`
are purely real at every node `j : Fin n` (for all `n`, even or odd). -/
theorem im_centeredIDFT_gaussianFreqMultiplier_eq_zero (n : ℕ) (a : ℝ) (j : Fin n) :
    (centeredIDFT n (fun k ↦ (gaussianFreqMultiplier a k : ℂ)) j).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [centeredIDFT_def]
  rcases Nat.even_or_odd n with hev | hodd
  · by_cases hn0 : n = 0
    · exact absurd j.isLt (by omega)
    · let S : Finset ℤ := (centeredFreqs n).erase (-((n / 2 : ℕ) : ℤ))
      have hmem : -((n / 2 : ℕ) : ℤ) ∈ centeredFreqs n := by rw [mem_centeredFreqs_iff]; omega
      have hS_neg : ∀ k ∈ S, -k ∈ S := fun k hk ↦ by
        rw [Finset.mem_erase, mem_centeredFreqs_iff] at hk ⊢; obtain ⟨m, rfl⟩ := hev
        refine ⟨by omega, ⟨by omega, by omega⟩⟩
      rw [← Finset.add_sum_erase (centeredFreqs n) _ hmem, map_add, map_sum]; congr 1
      · have hnyq_real : Complex.exp (2 * Real.pi * Complex.I * ((-((n / 2 : ℕ) : ℤ)) : ℂ) *
              (j.val : ℂ) / (n : ℂ)) = (-1 : ℂ) ^ j.val := by
          obtain ⟨m, rfl⟩ := hev
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-(((m + m) / 2 : ℕ) : ℤ)) : ℂ) *
                (j.val : ℂ) / ((m + m : ℕ) : ℂ) =
              ((- (j.val : ℤ) : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
            rw [show (m + m) / 2 = m by omega]; push_cast; field_simp [hm0]; ring
          have hpow : (-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val = 1 := by
            rw [← mul_pow]; simp
          have hinv : ((-1 : ℂ) ^ j.val)⁻¹ = (-1 : ℂ) ^ j.val :=
            inv_eq_of_mul_eq_one_right hpow
          rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, zpow_natCast, hinv]
        push_cast at hnyq_real ⊢
        rw [hnyq_real, map_mul, Complex.conj_ofReal, map_pow, map_neg, map_one]
      · refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hS_neg k hk)
          (fun _ _ _ _ h ↦ neg_injective h)
          (fun k hk ↦ ⟨-k, hS_neg k hk, neg_neg k⟩) (fun k _ ↦ ?_)
        rw [map_mul, Complex.conj_ofReal, gaussianFreqMultiplier_neg, ← Complex.exp_conj]
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_intCast, map_natCast]
        congr 2; push_cast; ring
  · rw [map_sum]; refine Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ (neg_mem_centeredFreqs_iff_of_odd hodd k).mpr hk)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun k hk ↦ ⟨-k, (neg_mem_centeredFreqs_iff_of_odd hodd k).mpr hk, neg_neg k⟩)
      (fun k _ ↦ ?_)
    rw [map_mul, Complex.conj_ofReal, gaussianFreqMultiplier_neg, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, map_natCast]
    congr 2; push_cast; ring

/-- The filtered IDFT of any real sequence `x : Fin n → ℝ` is purely real at every grid point
(for all `n ≥ 1`, even or odd). -/
theorem im_centeredIDFT_fourierGaussianFilter_real_eq_zero {n : ℕ} (hn : 0 < n) (a : ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    (centeredIDFT n (fourierGaussianFilter a (centeredDFT (fun m ↦ (x m : ℂ)))) j).im = 0 := by
  rw [centeredIDFT_fourierGaussianFilter_eq_circularConv hn, circularConvFin_def hn,
    show (1 / (n : ℂ)) = (((1 / (n : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
    Complex.im_ofReal_mul, Complex.im_sum]
  have hsum : ∑ m : Fin n, (centeredIDFT n (fun k ↦ (gaussianFreqMultiplier a k : ℂ)) m *
        (x ⟨(j.val + n - m.val) % n, Nat.mod_lt _ hn⟩ : ℂ)).im = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add,
        im_centeredIDFT_gaussianFreqMultiplier_eq_zero, zero_mul]
  rw [hsum, mul_zero]

/-- Literal non-circular convolution formula `eq:filterf2` (line 970 of `test131.tex`):
`h_j = (1 / n) ∑_{k=0}^j g_k f_{j - k}`. -/
noncomputable def printedFilterConv {n : ℕ} (g f : Fin n → ℂ) (j : Fin n) : ℂ :=
  (1 / (n : ℂ)) *
    ∑ k : Fin n, if hk : k.val ≤ j.val then g k * f ⟨j.val - k.val, by omega⟩ else 0

/-- Erratum 4a counterexample (`eq:filterf1` vs `eq:filterf2`, lines 964–970). -/
theorem erratum_gaussianIDFT_ne_kernel_counterexample :
    let g := centeredIDFT 2 (fun k ↦ (gaussianFreqMultiplier 1 k : ℂ))
    g 0 = (1 + Real.exp (-Real.pi) : ℂ) ∧ g 1 = (1 - Real.exp (-Real.pi) : ℂ) ∧
      gaussianFilterKernel 1 0 = 1 ∧ (g 0).re ≠ gaussianFilterKernel 1 0 := by
  intro g
  have hfreq : centeredFreqs 2 = {-1, 0} := by decide
  have hg0 : g 0 = (1 + Real.exp (-Real.pi) : ℂ) := by
    change centeredIDFT 2 (fun k ↦ (gaussianFreqMultiplier 1 k : ℂ)) 0 = _
    rw [centeredIDFT_def, hfreq, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [gaussianFreqMultiplier_def, Int.cast_neg, Int.cast_one, Int.cast_zero,
      Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    norm_num; ring
  have hg1 : g 1 = (1 - Real.exp (-Real.pi) : ℂ) := by
    change centeredIDFT 2 (fun k ↦ (gaussianFreqMultiplier 1 k : ℂ)) 1 = _
    rw [centeredIDFT_def, hfreq, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [gaussianFreqMultiplier_def, Int.cast_neg, Int.cast_one, Int.cast_zero,
      Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    norm_num
    have hexp : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) / 2) = -1 := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I) / 2 = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp]; ring
  have hk0 : gaussianFilterKernel 1 0 = 1 := by simp [gaussianFilterKernel_def]
  have hne : (g 0).re ≠ gaussianFilterKernel 1 0 := by
    rw [hg0, hk0]; simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith [Real.exp_pos (-Real.pi)]
  exact ⟨hg0, hg1, hk0, hne⟩

/-- Erratum 4b counterexample (`eq:filterf2`, line 970): non-circular sum `0 ≤ k ≤ j` omits
wrap-around terms `k > j`; for `n = 3, a = 1`, `f = ![0, 0, 1]`, and `j = 0`,
`printedFilterConv g f 0 = 0` whereas the exact filtered IDFT is `(1 - exp(-π)) / 3 ≠ 0`. -/
theorem erratum_printedFilterConv_counterexample :
    let f : Fin 3 → ℂ := ![0, 0, 1]
    let g := centeredIDFT 3 (fun k ↦ (gaussianFreqMultiplier 1 k : ℂ))
    printedFilterConv g f 0 = 0 ∧
      centeredIDFT 3 (fourierGaussianFilter 1 (centeredDFT f)) 0 =
        ((1 - Real.exp (-Real.pi)) / 3 : ℂ) ∧
      printedFilterConv g f 0 ≠ centeredIDFT 3 (fourierGaussianFilter 1 (centeredDFT f)) 0 := by
  intro f g
  have hfreq : centeredFreqs 3 = {-1, 0, 1} := by decide
  have hpr : printedFilterConv g f 0 = 0 := by
    rw [printedFilterConv, Fin.sum_univ_three]; simp [f]
  have hg1 : g 1 = (1 - Real.exp (-Real.pi) : ℂ) := by
    change centeredIDFT 3 (fun k ↦ (gaussianFreqMultiplier 1 k : ℂ)) 1 = _
    rw [centeredIDFT_def, hfreq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [gaussianFreqMultiplier_def, Int.cast_neg, Int.cast_one, Int.cast_zero,
      Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    norm_num
    have hexp_sum : Complex.exp (-(2 * Real.pi * Complex.I) / 3) +
        Complex.exp (2 * Real.pi * Complex.I / 3) = (-1 : ℂ) := by
      have harg1 : -(2 * (Real.pi : ℂ) * Complex.I) / 3 =
          (-((2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      have harg2 : 2 * (Real.pi : ℂ) * Complex.I / 3 =
          (((2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg1, harg2, add_comm, show Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) +
            Complex.exp ((-((2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I) =
          2 * Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) by rw [Complex.cos, neg_mul]; ring,
        ← Complex.ofReal_cos, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    rw [show Complex.exp (-Real.pi) * Complex.exp (-(2 * Real.pi * Complex.I) / 3) +
          (1 + Complex.exp (-Real.pi) * Complex.exp (2 * Real.pi * Complex.I / 3)) =
        1 + Complex.exp (-Real.pi) * (Complex.exp (-(2 * Real.pi * Complex.I) / 3) +
          Complex.exp (2 * Real.pi * Complex.I / 3)) by ring, hexp_sum]
    ring
  have hexact : centeredIDFT 3 (fourierGaussianFilter 1 (centeredDFT f)) 0 =
      ((1 - Real.exp (-Real.pi)) / 3 : ℂ) := by
    rw [centeredIDFT_fourierGaussianFilter_eq_circularConv (by omega),
      circularConvFin_def (by omega), Fin.sum_univ_three]
    change (1 / (3 : ℂ)) * (g 0 * f 0 + g 1 * f 2 + g 2 * f 1) = _
    have hf0 : f 0 = 0 := rfl; have hf1 : f 1 = 0 := rfl; have hf2 : f 2 = 1 := by rfl
    rw [hf0, hf1, hf2, mul_zero, zero_add, mul_zero, add_zero, mul_one, hg1]; push_cast; ring
  have hne :
      printedFilterConv g f 0 ≠ centeredIDFT 3 (fourierGaussianFilter 1 (centeredDFT f)) 0 := by
    rw [hpr, hexact]; intro h
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re, Complex.div_ofNat_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re] at hre
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)]
  exact ⟨hpr, hexact, hne⟩

end GaussianFilterAndConvolution

/-! ### Section 4: Closed-Curve Angle Detrending and Smooth Filtering (§3.2.2, §3.3.2) -/

section ClosedCurveFiltering

/-- Equispaced Fourier grid node on `[0, L]`: `t_j = j * L / N`. -/
noncomputable def fourierNode (L : ℝ) (N : ℕ) (j : Fin N) : ℝ := equispacedNode L N j

theorem fourierNode_def (L : ℝ) (N : ℕ) (j : Fin N) :
    fourierNode L N j = (j.val : ℝ) * L / (N : ℝ) := by
  rw [fourierNode, equispacedNode_def, div_mul_eq_mul_div]

@[simp, grind =] theorem fourierNode_zero (L : ℝ) {N : ℕ} (hN : 0 < N) :
    fourierNode L N ⟨0, hN⟩ = 0 := by simp [fourierNode_def]

/-- Linear-slope detrending on closed-curve tangent-angle samples (`§3.3.2`, line 1216). -/
noncomputable def detrendSamples (L c : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  θ j - (c / L) * fourierNode L N j

/-- Linear-slope retrending on `[0, L]`: `θ_j = ϕ_j + (c / L) * t_j`. -/
noncomputable def retrendSamples (L c : ℝ) {N : ℕ} (ϕ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ϕ j + (c / L) * fourierNode L N j

theorem detrendSamples_def (L c : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    detrendSamples L c θ j = θ j - (c / L) * fourierNode L N j := by rfl
theorem retrendSamples_def (L c : ℝ) {N : ℕ} (ϕ : Fin N → ℝ) (j : Fin N) :
    retrendSamples L c ϕ j = ϕ j + (c / L) * fourierNode L N j := by rfl

@[simp, grind =] theorem retrendSamples_detrendSamples (L c : ℝ) {N : ℕ} (θ : Fin N → ℝ)
    (j : Fin N) : retrendSamples L c (detrendSamples L c θ) j = θ j := by
  rw [retrendSamples_def, detrendSamples_def]; ring
@[simp, grind =] theorem detrendSamples_retrendSamples (L c : ℝ) {N : ℕ} (ϕ : Fin N → ℝ)
    (j : Fin N) : detrendSamples L c (retrendSamples L c ϕ) j = ϕ j := by
  rw [detrendSamples_def, retrendSamples_def]; ring

/-- Quasi-periodicity of a lifted angle function with turning shift `c` over period `L`. -/
def IsQuasiPeriodic (θ : ℝ → ℝ) (c L : ℝ) : Prop := ∀ t : ℝ, θ (t + L) = θ t + c

theorem isQuasiPeriodic_def (θ : ℝ → ℝ) (c L : ℝ) :
    IsQuasiPeriodic θ c L ↔ ∀ t : ℝ, θ (t + L) = θ t + c := by rfl

/-- Connection between `detrendSamples` and `detrendAngle` from `Geometry.lean`. -/
theorem detrendSamples_eq_detrendAngle {L : ℝ} {θ : ℝ → ℝ} {c : ℝ} (hc : θ L - θ 0 = c)
    {N : ℕ} (j : Fin N) :
    detrendSamples L c (fun m ↦ θ (fourierNode L N m)) j =
      detrendAngle θ 0 L (fourierNode L N j) := by
  rw [detrendSamples_def, detrendAngle_def, hc, sub_zero, sub_zero]

theorem detrendSamples_of_isQuasiPeriodic (c : ℝ) {L : ℝ} {N : ℕ} (θ : ℝ → ℝ)
    (hqp : IsQuasiPeriodic θ c L) (j : Fin N) :
    detrendSamples L c (fun m ↦ θ (fourierNode L N m)) j =
      detrendAngle θ 0 L (fourierNode L N j) :=
  detrendSamples_eq_detrendAngle (by have h := hqp 0; rw [zero_add] at h; linarith) j

/-- Filtered periodic angle samples via centered DFT, Gaussian multiplier, and IDFT. -/
noncomputable def filteredClosedPeriodicAngleSamples (L c a : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  (centeredIDFT N (fourierGaussianFilter a
    (centeredDFT (fun m ↦ (detrendSamples L c θ m : ℂ)))) j).re

/-- Filtered retrended closed-curve angle samples on `Fin N` (`§3.3.2`, line 1236). -/
noncomputable def filteredClosedAngleSamples (L c a : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  retrendSamples L c (filteredClosedPeriodicAngleSamples L c a θ) j

/-- Filtered closed-curve speed samples on `Fin N` (`§3.3.2`, line 1228). -/
noncomputable def filteredClosedSpeedSamples (a : ℝ) {N : ℕ} (s' : Fin N → ℝ) (j : Fin N) : ℝ :=
  (centeredIDFT N (fourierGaussianFilter a (centeredDFT (fun m ↦ (s' m : ℂ)))) j).re

theorem filteredClosedSpeedSamples_def (a : ℝ) {N : ℕ} (s' : Fin N → ℝ) (j : Fin N) :
    filteredClosedSpeedSamples a s' j =
      (centeredIDFT N (fourierGaussianFilter a (centeredDFT (fun m ↦ (s' m : ℂ)))) j).re := by rfl

/-- Continuous periodic filtered angle component `ϕ_a(t)` on `ℝ`. -/
noncomputable def filteredClosedPeriodicAngle (L c a : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) (t : ℝ) : ℝ :=
  (trigInterp N L (fourierGaussianFilter a
    (centeredDFT (fun m ↦ (detrendSamples L c θ m : ℂ)))) t).re

/-- Continuous filtered quasi-periodic angle `θ_a(t) = ϕ_a(t) + (c / L) * t` on `ℝ`. -/
noncomputable def filteredClosedAngle (L c a : ℝ) {N : ℕ} (θ : Fin N → ℝ) (t : ℝ) : ℝ :=
  filteredClosedPeriodicAngle L c a θ t + (c / L) * t

/-- Continuous periodic filtered speed `s'_a(t)` on `ℝ`. -/
noncomputable def filteredClosedSpeed (L a : ℝ) {N : ℕ} (s' : Fin N → ℝ) (t : ℝ) : ℝ :=
  (trigInterp N L (fourierGaussianFilter a (centeredDFT (fun m ↦ (s' m : ℂ)))) t).re

@[simp] theorem filteredClosedPeriodicAngle_fourierNode {L : ℝ} (hL : L ≠ 0) (c a : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) (j : Fin N) :
    filteredClosedPeriodicAngle L c a θ (fourierNode L N j) =
      filteredClosedPeriodicAngleSamples L c a θ j := by
  rw [filteredClosedPeriodicAngle, filteredClosedPeriodicAngleSamples, fourierNode,
    trigInterp_equispacedNode hL]

@[simp] theorem filteredClosedAngle_fourierNode {L : ℝ} (hL : L ≠ 0) (c a : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) (j : Fin N) :
    filteredClosedAngle L c a θ (fourierNode L N j) = filteredClosedAngleSamples L c a θ j := by
  rw [filteredClosedAngle, filteredClosedPeriodicAngle_fourierNode hL, filteredClosedAngleSamples,
    retrendSamples_def]

@[simp] theorem filteredClosedSpeed_fourierNode {L : ℝ} (hL : L ≠ 0) (a : ℝ) {N : ℕ}
    (s' : Fin N → ℝ) (j : Fin N) :
    filteredClosedSpeed L a s' (fourierNode L N j) = filteredClosedSpeedSamples a s' j := by
  rw [filteredClosedSpeed, filteredClosedSpeedSamples, fourierNode, trigInterp_equispacedNode hL]

theorem periodic_filteredClosedPeriodicAngle {L : ℝ} (hL : L ≠ 0) (c a : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) :
    Function.Periodic (filteredClosedPeriodicAngle L c a θ) L := fun t ↦ by
  rw [filteredClosedPeriodicAngle, filteredClosedPeriodicAngle, periodic_trigInterp N hL _ t]

theorem quasiPeriodic_filteredClosedAngle {L : ℝ} (hL : L ≠ 0) (c a : ℝ) {N : ℕ}
    (θ : Fin N → ℝ) : IsQuasiPeriodic (filteredClosedAngle L c a θ) c L := fun t ↦ by
  simp only [filteredClosedAngle, periodic_filteredClosedPeriodicAngle hL c a θ t]
  field_simp [hL]; ring

theorem periodic_filteredClosedSpeed {L : ℝ} (hL : L ≠ 0) (a : ℝ) {N : ℕ} (s' : Fin N → ℝ) :
    Function.Periodic (filteredClosedSpeed L a s') L := fun t ↦ by
  rw [filteredClosedSpeed, filteredClosedSpeed, periodic_trigInterp N hL _ t]

@[fun_prop] theorem contDiff_filteredClosedPeriodicAngle (L c a : ℝ) {N : ℕ} (θ : Fin N → ℝ)
    (m : WithTop ℕ∞) : ContDiff ℝ m (filteredClosedPeriodicAngle L c a θ) :=
  Complex.reCLM.contDiff.of_le le_top |>.comp (contDiff_trigInterp N L _ m)
@[fun_prop] theorem contDiff_filteredClosedAngle (L c a : ℝ) {N : ℕ} (θ : Fin N → ℝ)
    (m : WithTop ℕ∞) : ContDiff ℝ m (filteredClosedAngle L c a θ) :=
  (contDiff_filteredClosedPeriodicAngle L c a θ m).add (contDiff_const.mul contDiff_id)
@[fun_prop] theorem contDiff_filteredClosedSpeed (L a : ℝ) {N : ℕ} (s' : Fin N → ℝ)
    (m : WithTop ℕ∞) : ContDiff ℝ m (filteredClosedSpeed L a s') :=
  Complex.reCLM.contDiff.of_le le_top |>.comp (contDiff_trigInterp N L _ m)

/-- Closed-curve smooth reconstruction from filtered speed and detrended/retrended angle
samples (`§3.3.2`, lines 1236–1242): `γ_a(t) = p₀ + ∫_0^t s'_a(τ) (cos θ_a(τ), sin θ_a(τ)) dτ`.
-/
noncomputable def filteredClosedCurve (p₀ : EuclideanSpace ℝ (Fin 2)) (L c a : ℝ) {N : ℕ}
    (s' θ : Fin N → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  reconstructCurve p₀ 0 (filteredClosedSpeed L a s') (filteredClosedAngle L c a θ) t

@[simp] theorem filteredClosedCurve_zero (p₀ : EuclideanSpace ℝ (Fin 2)) (L c a : ℝ) {N : ℕ}
    (s' θ : Fin N → ℝ) : filteredClosedCurve p₀ L c a s' θ 0 = p₀ := by
  rw [filteredClosedCurve, reconstructCurve_self]

/-- Every filtered closed curve is globally `C^∞` smooth on `ℝ`. -/
@[fun_prop] theorem contDiff_filteredClosedCurve (p₀ : EuclideanSpace ℝ (Fin 2)) (L c a : ℝ) {N : ℕ}
    (s' θ : Fin N → ℝ) : ContDiff ℝ ∞ (filteredClosedCurve p₀ L c a s' θ) :=
  contDiff_reconstructCurve_infty
    (contDiff_filteredClosedSpeed L a s' ∞) (contDiff_filteredClosedAngle L c a θ ∞)

theorem tangentVec_filteredClosedCurve (p₀ : EuclideanSpace ℝ (Fin 2)) (L c a : ℝ) {N : ℕ}
    (s' θ : Fin N → ℝ) (t : ℝ) :
    tangentVec (filteredClosedCurve p₀ L c a s' θ) t =
      filteredClosedSpeed L a s' t • unitVec (filteredClosedAngle L c a θ t) :=
  tangentVec_reconstructCurve
    (contDiff_filteredClosedSpeed L a s' 0).continuous
    (contDiff_filteredClosedAngle L c a θ 0).continuous t

end ClosedCurveFiltering

/-! ### Section 5: Non-Degenerate Closed-Curve Fourier Benchmark Witnesses -/

section Witnesses

private lemma filtered_const_trigInterp (a L α t : ℝ) :
    trigInterp 4 L (fourierGaussianFilter a (centeredDFT (fun _ : Fin 4 ↦ (α : ℂ)))) t =
      (α : ℂ) := by
  have hfreq : centeredFreqs 4 = {-2, -1, 0, 1} := by decide
  have hconst_dft : ∀ k ∈ centeredFreqs 4,
      centeredDFT (fun _ : Fin 4 ↦ (α : ℂ)) k = if k = 0 then (α : ℂ) else 0 := by
    intro k hk
    have hconst : (fun _ : Fin 4 ↦ (α : ℂ)) =
        centeredIDFT 4 (fun m ↦ if m = 0 then (α : ℂ) else 0) := by
      ext j; rw [centeredIDFT_def, hfreq]; simp
    rw [hconst, centeredDFT_centeredIDFT (by omega) _ hk]
  rw [trigInterp_def, Finset.sum_eq_single (0 : ℤ)]
  · rw [fourierGaussianFilter_def, gaussianFreqMultiplier_zero, hconst_dft 0 (by decide)]; simp
  · intro k hk hk0
    rw [fourierGaussianFilter_def, hconst_dft k hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
      mul_zero, zero_mul]
  · intro hnot; exact absurd (by decide : (0 : ℤ) ∈ centeredFreqs 4) hnot

/-- Unit-circle closed-curve witness (`N = 4, L = 2π, c = 2π`, turning number `1`): detrending the
sampled tangent angles `θ_j = t_j + π / 2` yields the constant periodic angle `π / 2`, so the
filtered speed (`1`), filtered angle (`t + π / 2`), and filtered curve reproduce the exact unit
circle `t ↦ (cos t, sin t)` for every `a` and every `t ∈ ℝ`. -/
theorem unitCircle_closed_fourier_witness (a t : ℝ) :
    let L : ℝ := 2 * Real.pi
    let c : ℝ := 2 * Real.pi
    let p₀ : EuclideanSpace ℝ (Fin 2) := planarPoint 1 0
    let s' : Fin 4 → ℝ := fun _ ↦ 1
    let θ : Fin 4 → ℝ := fun j ↦ fourierNode L 4 j + Real.pi / 2
    (∀ j : Fin 4, detrendSamples L c θ j = Real.pi / 2) ∧
      filteredClosedSpeed L a s' t = 1 ∧
      filteredClosedAngle L c a θ t = t + Real.pi / 2 ∧
      filteredClosedCurve p₀ L c a s' θ t = planarPoint (Real.cos t) (Real.sin t) := by
  intro L c p₀ s' θ
  have hL : L ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hdet : ∀ j : Fin 4, detrendSamples L c θ j = Real.pi / 2 := fun j ↦ by
    rw [detrendSamples_def, show c / L = 1 from div_self hL, one_mul]; simp [θ]
  have hdet_eq : (fun m : Fin 4 ↦ (detrendSamples L c θ m : ℂ)) =
      fun _ ↦ ((Real.pi / 2 : ℝ) : ℂ) := by ext m; rw [hdet m]
  have hs_all : filteredClosedSpeed L a s' = fun _ ↦ 1 := funext fun u ↦ by
    rw [filteredClosedSpeed, filtered_const_trigInterp a L 1 u]; simp
  have ha_all : filteredClosedAngle L c a θ = fun u ↦ u + Real.pi / 2 := funext fun u ↦ by
    rw [filteredClosedAngle, filteredClosedPeriodicAngle, hdet_eq,
      filtered_const_trigInterp a L (Real.pi / 2) u, Complex.ofReal_re,
      show c / L = 1 from div_self hL, one_mul]; ring
  have hcur : filteredClosedCurve p₀ L c a s' θ t = planarPoint (Real.cos t) (Real.sin t) := by
    rw [filteredClosedCurve, hs_all, ha_all]
    have hcx : IntervalIntegrable (fun τ : ℝ ↦ 1 * Real.cos (τ + Real.pi / 2))
        MeasureTheory.volume 0 t :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_id.add continuous_const))).intervalIntegrable _ _
    have hsy : IntervalIntegrable (fun τ : ℝ ↦ 1 * Real.sin (τ + Real.pi / 2))
        MeasureTheory.volume 0 t :=
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_id.add continuous_const))).intervalIntegrable _ _
    have hcos : ∫ τ in (0 : ℝ)..t, 1 * Real.cos (τ + Real.pi / 2) = Real.cos t - 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
        (fun τ _ ↦ by simpa [Real.cos_add_pi_div_two] using Real.hasDerivAt_cos τ) hcx
      simpa using h
    have hsin : ∫ τ in (0 : ℝ)..t, 1 * Real.sin (τ + Real.pi / 2) = Real.sin t - 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
        (fun τ _ ↦ by simpa [Real.sin_add_pi_div_two] using Real.hasDerivAt_sin τ) hsy
      simpa using h
    rw [reconstructCurve_eq_planarPoint hcx hsy, coordX_planarPoint, coordY_planarPoint, hcos, hsin]
    congr 1 <;> ring
  exact ⟨hdet, congrFun hs_all t, congrFun ha_all t, hcur⟩

/-- Explicit non-constant cosine-mode witness (`N = 4, L = 1, f(x) = cos(2π x)`) showing exact
Gaussian attenuation by `exp(-π / a^2)` on both modes `k = ±1`. -/
theorem cosine_mode_gaussian_filter_witness (a t : ℝ) :
    let f : Fin 4 → ℂ := fun j ↦ (Real.cos (2 * Real.pi * (j.val : ℝ) / 4) : ℂ)
    let filt := trigInterp 4 1 (fourierGaussianFilter a (centeredDFT f)) t
    filt = (Real.exp (-Real.pi / a ^ 2) * Real.cos (2 * Real.pi * t) : ℂ) := by
  intro f filt
  have hfreq : centeredFreqs 4 = {-2, -1, 0, 1} := by decide
  have hf_id : f = centeredIDFT 4 (fun k ↦ if k = 1 ∨ k = -1 then (1 / 2 : ℂ) else 0) := by
    ext j; rw [centeredIDFT_def, hfreq, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hsimp : (if (-2 : ℤ) = 1 ∨ (-2 : ℤ) = -1 then (1 / 2 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ) * (j.val : ℂ) / (4 : ℕ)) +
        ((if (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 then (1 / 2 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (j.val : ℂ) / (4 : ℕ)) +
        ((if (0 : ℤ) = 1 ∨ (0 : ℤ) = -1 then (1 / 2 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (j.val : ℂ) / (4 : ℕ)) +
        (if (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 then (1 / 2 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (j.val : ℂ) / (4 : ℕ)))) =
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℂ) * (j.val : ℂ) / 4) +
          (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (j.val : ℂ) / 4) := by
      norm_num
    have hexp :
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℂ) * (j.val : ℂ) / 4) +
          (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (j.val : ℂ) / 4) =
          (Real.cos (2 * Real.pi * (j.val : ℝ) / 4) : ℂ) := by
      have ha1 : 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ) * (j.val : ℂ) / 4 =
          (-((2 * Real.pi * (j.val : ℝ) / 4 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      have ha2 : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (j.val : ℂ) / 4 =
          (((2 * Real.pi * (j.val : ℝ) / 4 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [ha1, ha2, ← mul_add, add_comm,
        show Complex.exp (((2 * Real.pi * (j.val : ℝ) / 4 : ℝ) : ℂ) * Complex.I) +
            Complex.exp ((-((2 * Real.pi * (j.val : ℝ) / 4 : ℝ) : ℂ)) * Complex.I) =
          2 * Complex.cos ((2 * Real.pi * (j.val : ℝ) / 4 : ℝ) : ℂ) by
            rw [Complex.cos, neg_mul]; ring,
        ← Complex.ofReal_cos]; ring
    rw [hsimp, hexp]
  have hdft : ∀ k ∈ centeredFreqs 4,
      centeredDFT f k = if k = 1 ∨ k = -1 then (1 / 2 : ℂ) else 0 := fun k hk ↦ by
    rw [hf_id, centeredDFT_centeredIDFT (by omega) _ hk]
  change trigInterp 4 1 (fourierGaussianFilter a (centeredDFT f)) t = _
  rw [trigInterp_def, hfreq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [fourierGaussianFilter_def, hdft (-2) (by decide), hdft (-1) (by decide),
    hdft 0 (by decide), hdft 1 (by decide), gaussianFreqMultiplier_def]
  norm_num
  have ha1 : -(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
      (-((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  have ha2 : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      (((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [ha1, ha2, show ∀ A B C : ℂ, A * (1 / 2) * B + A * (1 / 2) * C = A * ((C + B) / 2) by
      intros; ring,
    show (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) +
        Complex.exp ((-((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I)) / 2 =
      Complex.cos ((2 * Real.pi * t : ℝ) : ℂ) by rw [Complex.cos, neg_mul],
    ← Complex.ofReal_cos]; push_cast; ring

end Witnesses

end Papers.arxiv_2301_04241

