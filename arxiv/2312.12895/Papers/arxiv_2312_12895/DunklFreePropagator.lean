module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.WeberIntegrals
public import Papers.arxiv_2312_12895.DunklKernelBessel
public import Papers.arxiv_2312_12895.DunklMeasure
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import PaperLib.Analysis.Fourier.BesselHankel.Kernel
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2312_12895.BesselKernel
import Papers.arxiv_2312_12895.DunklKernelAsymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Regularized Free Dunkl Propagator, Spectral Representations, and Semigroup Identity

Formalization of the regularized free-particle Wigner-Dunkl propagator `dunklFreeKernel`
(`\eqref{Kdef}`, `\eqref{KfreeE}`, `\eqref{K0free}`, `\eqref{KfreeI}`), the missing-`1/2` erratum
in `\eqref{KfreeI}`, the spectral representations (`\eqref{Kspectral}`, `\eqref{Kspectral2}`),
integrability, unit normalization, and the Chapman–Kolmogorov identity (`\eqref{KCrelation}`) from
Section 4 of Georg Junker, *"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"*
(`arXiv:2312.12895v1`), under standard Lean axioms.

## Main declarations

* `dunklFreeKernel`, `dunklFreeKernel_eq_KfreeE`, `dunklFreeKernel_zero_order`,
  `dunklFreeKernel_eq_besselI`, `dunklFreeKernel_missing_half_counterexample`: free Dunkl
  propagator formulas and Erratum #4 witness.
* `integrable_dunklFreeKernel_spectral`, `dunklFreeKernel_eq_spectral`,
  `dunklFreeKernel_eq_spectral_besselJ`: spectral integral representations (`\eqref{Kspectral}`,
  `\eqref{Kspectral2}`).
* `integrable_dunklFreeKernel`, `integral_dunklFreeKernel_eq_one`, `dunklFreeKernel_add`:
  integrability, unit normalization, and Chapman–Kolmogorov semigroup identity
  (`\eqref{KCrelation}`).

## Formalization Notes

* `\eqref{KfreeI}` omits the overall factor `1 / 2`: `dunklFreeKernel_eq_besselI` proves the
  corrected formula with `(1 / 2 : ℂ)` and `dunklFreeKernel_missing_half_counterexample` exhibits
  the explicit counterexample `ν = 0, ħ = 1, t = 1, m = Complex.I, x = 1, y = 1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2312_12895

private lemma div_I_mul_re {ħ t : ℝ} (hht : 0 < ħ * t) (m : ℂ) :
    (m / (Complex.I * ((ħ * t : ℝ) : ℂ))).re = m.im / (ħ * t) := by
  have hhtC : ((ħ * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.ne'
  rw [show m / (Complex.I * ((ħ * t : ℝ) : ℂ)) = (-Complex.I * m) * (((ħ * t)⁻¹ : ℝ) : ℂ) by
      push_cast; field_simp [Complex.I_ne_zero, hhtC]; rw [Complex.I_sq]; ring,
    Complex.re_mul_ofReal, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, div_eq_mul_inv]

private lemma re_I_mul_div_two_mul_pos {ħ t : ℝ} (hht : 0 < ħ * t) {m : ℂ} (hm : 0 < m.im) :
    0 < (Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)).re := by
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  rw [Complex.div_re]; simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_div, zero_add, Complex.mul_im,
    one_mul, Complex.re_ofNat, Complex.im_ofNat]
  have : 0 < Complex.normSq (2 * m) := Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hm0)
  positivity

private lemma dunklNormConst_inv_mul_Gamma {ν : ℝ} (hν : -1 / 2 < ν) :
    (dunklNormConst ν)⁻¹ * Real.Gamma (ν + 1 / 2) = (2 : ℝ) ^ (-(ν + 1 / 2)) := by
  have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [dunklNormConst_def, mul_inv, mul_assoc, inv_mul_cancel₀ hG, mul_one,
    Real.rpow_neg two_pos.le]

private lemma dunklNormConst_inv_mul_Gamma_three_halves {ν : ℝ} (hν : -1 / 2 < ν) :
    (dunklNormConst ν)⁻¹ * Real.Gamma (ν + 3 / 2) / (2 * ν + 1) =
      (2 : ℝ) ^ (-(ν + 1 / 2)) / 2 := by
  have hG3 : Real.Gamma (ν + 3 / 2) = (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) := by
    rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring]; exact Real.Gamma_add_one (by linarith)
  have h12 : (ν + 1 / 2) / (2 * ν + 1) = 1 / 2 := by rw [div_eq_iff (by linarith)]; ring
  calc (dunklNormConst ν)⁻¹ * Real.Gamma (ν + 3 / 2) / (2 * ν + 1)
      = ((dunklNormConst ν)⁻¹ * Real.Gamma (ν + 1 / 2)) * ((ν + 1 / 2) / (2 * ν + 1)) := by
        rw [hG3]; ring
    _ = (2 : ℝ) ^ (-(ν + 1 / 2)) / 2 := by
        rw [dunklNormConst_inv_mul_Gamma hν, h12]; ring

/-! ### 1. Complex Regularized Free Dunkl Propagator (`\eqref{Kdef}`, `\eqref{KfreeE}`) -/

/-- Complex regularized free Dunkl propagator `K_ν(x, y; t)` for `0 < ħ * t` and `m ≠ 0`
(`\eqref{Kdef}`, `\eqref{KfreeE}`). Returns `0` outside the regular region `0 < ħ * t ∧ m ≠ 0`. -/
def dunklFreeKernel (ν ħ t : ℝ) (m : ℂ) (x y : ℝ) : ℂ :=
  if 0 < ħ * t ∧ m ≠ 0 then
    ((dunklNormConst ν)⁻¹ : ℂ) *
      (m / (Complex.I * ((ħ * t : ℝ) : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
      Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ))) *
      dunklKernel ν (m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)))
  else 0

/-- Definitional unfolding of `dunklFreeKernel`. -/
theorem dunklFreeKernel_def (ν ħ t : ℝ) (m : ℂ) (x y : ℝ) :
    dunklFreeKernel ν ħ t m x y =
      if 0 < ħ * t ∧ m ≠ 0 then
        ((dunklNormConst ν)⁻¹ : ℂ) *
          (m / (Complex.I * ((ħ * t : ℝ) : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
          Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ))) *
          dunklKernel ν (m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)))
      else 0 := by rfl

@[simp]
theorem dunklFreeKernel_of_nonpos (ν ħ t : ℝ) (ht : ħ * t ≤ 0) (m : ℂ) (x y : ℝ) :
    dunklFreeKernel ν ħ t m x y = 0 := by
  simp [dunklFreeKernel_def, not_lt.mpr ht]

@[simp]
theorem dunklFreeKernel_zero_mass (ν ħ t x y : ℝ) :
    dunklFreeKernel ν ħ t 0 x y = 0 := by
  simp [dunklFreeKernel_def]

/-- Symmetry of `dunklFreeKernel` in `x` and `y`. -/
theorem dunklFreeKernel_comm (ν ħ t : ℝ) (m : ℂ) (x y : ℝ) :
    dunklFreeKernel ν ħ t m x y = dunklFreeKernel ν ħ t m y x := by
  simp only [dunklFreeKernel_def, add_comm (x ^ 2) (y ^ 2), mul_comm x y]

/-- Reflection invariance `K_ν(-x, -y; t) = K_ν(x, y; t)`. -/
theorem dunklFreeKernel_neg_neg (ν ħ t : ℝ) (m : ℂ) (x y : ℝ) :
    dunklFreeKernel ν ħ t m (-x) (-y) = dunklFreeKernel ν ħ t m x y := by
  simp only [dunklFreeKernel_def, neg_sq, neg_mul_neg]

/-- Verbatim `\eqref{KfreeE}` representation of `dunklFreeKernel`. -/
theorem dunklFreeKernel_eq_KfreeE {ν : ℝ} (_hν : -1 / 2 < ν) {ħ t : ℝ} (ht : 0 < ħ * t)
    {m : ℂ} (hm : m ≠ 0) (x y : ℝ) :
    dunklFreeKernel ν ħ t m x y =
      (((2 * Real.pi) ^ (ν + 1 / 2) / dunklNormConst ν : ℝ) : ℂ) *
        (m / (2 * Real.pi * Complex.I * (ħ : ℂ) * (t : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I / (ħ : ℂ) * (m / (2 * (t : ℂ))) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) *
        dunklKernel ν (m * ((x * y : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (t : ℂ))) := by
  rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hm⟩ h]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpow : (((2 * Real.pi) ^ (ν + 1 / 2) : ℝ) : ℂ) *
      (m / (2 * Real.pi * Complex.I * (ħ : ℂ) * (t : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) =
      (m / (Complex.I * ((ħ * t : ℝ) : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) := by
    rw [show m / (2 * Real.pi * Complex.I * (ħ : ℂ) * (t : ℂ)) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (m / (Complex.I * ((ħ * t : ℝ) : ℂ))) by push_cast; ring,
      TauCeti.ofReal_mul_cpow (inv_nonneg.mpr hpi.le),
      ← Complex.ofReal_cpow (inv_nonneg.mpr hpi.le), ← mul_assoc, ← Complex.ofReal_mul,
      Real.inv_rpow hpi.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpi _).ne',
      Complex.ofReal_one, one_mul]
  have hht := mul_ne_zero_iff.mp ht.ne'
  have hexp : Complex.I / (ħ : ℂ) * (m / (2 * (t : ℂ))) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) =
      -m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ)) := by
    have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.2
    push_cast; field_simp [Complex.I_ne_zero, hħC, htC]; rw [Complex.I_sq]; ring
  rw [← hpow, hexp, show m * ((x * y : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (t : ℂ)) =
    m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)) by push_cast; ring,
    Complex.ofReal_div]; ring

/-- Undeformed (`ν = 0`) free propagator formula (`\eqref{K0free}`). -/
theorem dunklFreeKernel_zero_order {ħ t : ℝ} (ht : 0 < ħ * t) {m : ℂ} (hm : m ≠ 0) (x y : ℝ) :
    dunklFreeKernel 0 ħ t m x y =
      (m / (2 * Real.pi * Complex.I * (ħ : ℂ) * (t : ℂ))) ^ ((1 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I / (ħ : ℂ) * (m / (2 * (t : ℂ))) * (((x - y) ^ 2 : ℝ) : ℂ)) := by
  rw [dunklFreeKernel_eq_KfreeE (by norm_num : (-1 / 2 : ℝ) < 0) ht hm x y, zero_add,
    dunklNormConst_zero, Real.sqrt_eq_rpow, div_self (Real.rpow_pos_of_pos (by positivity) _).ne',
    Complex.ofReal_one, one_mul, dunklKernel_zero_order, mul_assoc, ← Complex.exp_add]
  congr 2
  have hht := mul_ne_zero_iff.mp ht.ne'
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.1
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.2
  push_cast; field_simp [Complex.I_ne_zero, hħC, htC]; rw [Complex.I_sq]; ring

/-- Corrected modified-Bessel representation of `dunklFreeKernel` (`\eqref{KfreeI}` with the
missing `1 / 2` restored). -/
theorem dunklFreeKernel_eq_besselI {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ} (ht : 0 < ħ * t)
    {m : ℂ} (hm : m ≠ 0) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    dunklFreeKernel ν ħ t m x y =
      (1 / 2 : ℂ) * (m / (Complex.I * (ħ : ℂ) * (t : ℂ) * ((|x * y| ^ (ν - 1 / 2) : ℝ) : ℂ))) *
        Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * (ħ : ℂ) * (t : ℂ))) *
        (Complex.besselI ((ν - 1 / 2 : ℝ) : ℂ)
            (m * ((|x * y| : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (t : ℂ))) +
          ((if 0 < x * y then (1 : ℝ) else -1 : ℝ) : ℂ) *
            Complex.besselI ((ν + 1 / 2 : ℝ) : ℂ)
              (m * ((|x * y| : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (t : ℂ)))) := by
  set w : ℂ := m / (Complex.I * ((ħ * t : ℝ) : ℂ))
  have hw0 : w ≠ 0 := div_ne_zero hm (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hxy : 0 < |x * y| := abs_pos.mpr (mul_ne_zero hx hy)
  have hbes (r : ℝ) : Complex.besselI (r : ℂ) (w * ((|x * y| : ℝ) : ℂ)) =
      (((|x * y| / 2) ^ r : ℝ) : ℂ) * w ^ (r : ℂ) *
        Complex.regularizedHGFun 0 {(r : ℂ) + 1} ((w * ((x * y : ℝ) : ℂ)) ^ 2 / 4) := by
    rw [Complex.besselI_def,
      show w * ((|x * y| : ℝ) : ℂ) / 2 = (((|x * y| / 2 : ℝ) : ℂ) * w) by push_cast; ring,
      TauCeti.ofReal_mul_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
      show (((|x * y| / 2 : ℝ) : ℂ) * w) ^ 2 = (w * ((x * y : ℝ) : ℂ)) ^ 2 / 4 by
        rw [mul_pow, ← Complex.ofReal_pow, div_pow, sq_abs]; push_cast; ring]
  have hw_add : w * w ^ ((ν - 1 / 2 : ℝ) : ℂ) = w ^ ((ν + 1 / 2 : ℝ) : ℂ) := by
    rw [show ((ν + 1 / 2 : ℝ) : ℂ) = ((ν - 1 / 2 : ℝ) : ℂ) + 1 by push_cast; ring,
      Complex.cpow_add _ _ hw0, Complex.cpow_one, mul_comm]
  have hsgn : (if 0 < x * y then (1 : ℝ) else -1) * |x * y| = x * y := by
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) (mul_ne_zero hx hy))]; ring
  have h2ν1 : (2 : ℝ) ^ (-(ν - 1 / 2)) = 2 * (2 : ℝ) ^ (-(ν + 1 / 2)) := by
    rw [show -(ν - 1 / 2) = 1 + -(ν + 1 / 2) by ring, Real.rpow_add two_pos, Real.rpow_one]
  have h2ν2 : (2 : ℝ) ^ (-(ν + 1 / 2)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hxy_ne : |x * y| ^ (ν - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hxy _).ne'
  have hp1 : 1 / 2 * ((|x * y| ^ (ν - 1 / 2))⁻¹ * (|x * y| / 2) ^ (ν - 1 / 2)) =
      (dunklNormConst ν)⁻¹ * Real.Gamma (ν + 1 / 2) := by
    rw [dunklNormConst_inv_mul_Gamma hν, Real.div_rpow hxy.le zero_le_two,
      div_eq_mul_inv (_ ^ _), ← Real.rpow_neg two_pos.le, h2ν1]; field_simp [hxy_ne, h2ν2]
  have hp2 : 1 / 2 * ((|x * y| ^ (ν - 1 / 2))⁻¹ * (|x * y| / 2) ^ (ν + 1 / 2)) *
      (if 0 < x * y then (1 : ℝ) else -1) =
      (dunklNormConst ν)⁻¹ * Real.Gamma (ν + 3 / 2) / (2 * ν + 1) * (x * y) := by
    rw [dunklNormConst_inv_mul_Gamma_three_halves hν, Real.div_rpow hxy.le zero_le_two,
      div_eq_mul_inv (_ ^ _), ← Real.rpow_neg two_pos.le, show ν + 1 / 2 = (ν - 1 / 2) + 1 by ring,
      Real.rpow_add_one hxy.ne']
    calc 1 / 2 * ((|x * y| ^ (ν - 1 / 2))⁻¹ *
          (|x * y| ^ (ν - 1 / 2) * |x * y| * (2 : ℝ) ^ (-((ν - 1 / 2) + 1)))) *
          (if 0 < x * y then (1 : ℝ) else -1)
        = (2 : ℝ) ^ (-((ν - 1 / 2) + 1)) / 2 * ((if 0 < x * y then (1 : ℝ) else -1) * |x * y|) *
          ((|x * y| ^ (ν - 1 / 2))⁻¹ * |x * y| ^ (ν - 1 / 2)) := by ring
      _ = (2 : ℝ) ^ (-((ν - 1 / 2) + 1)) / 2 * (x * y) := by
          rw [hsgn, inv_mul_cancel₀ hxy_ne, mul_one]
  rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hm⟩ h,
    dunklKernel_eq_regularizedHGFun hν,
    show m * ((|x * y| : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (t : ℂ)) = w * ((|x * y| : ℝ) : ℂ) by
      dsimp [w]; push_cast; ring, hbes (ν - 1 / 2), hbes (ν + 1 / 2),
    show m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)) = w * ((x * y : ℝ) : ℂ) by
      dsimp [w]; push_cast; ring,
    show Complex.Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl,
    show Complex.Gamma ((ν : ℂ) + 3 / 2) = (Real.Gamma (ν + 3 / 2) : ℂ) by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl,
    show ((ν - 1 / 2 : ℝ) : ℂ) + 1 = (ν : ℂ) + 1 / 2 by push_cast; ring,
    show ((ν + 1 / 2 : ℝ) : ℂ) + 1 = (ν : ℂ) + 3 / 2 by push_cast; ring,
    show m / (Complex.I * (ħ : ℂ) * (t : ℂ) * ((|x * y| ^ (ν - 1 / 2) : ℝ) : ℂ)) =
      w * (((|x * y| ^ (ν - 1 / 2))⁻¹ : ℝ) : ℂ) by dsimp [w]; push_cast; ring,
    show -m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * (ħ : ℂ) * (t : ℂ)) =
      -m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ)) by push_cast; ring]
  have hc1 : ((1 / 2 * ((|x * y| ^ (ν - 1 / 2))⁻¹ * (|x * y| / 2) ^ (ν - 1 / 2)) : ℝ) : ℂ) =
      ((dunklNormConst ν)⁻¹ : ℂ) * (Real.Gamma (ν + 1 / 2) : ℂ) := by exact_mod_cast hp1
  have hc2 : ((1 / 2 * ((|x * y| ^ (ν - 1 / 2))⁻¹ * (|x * y| / 2) ^ (ν + 1 / 2)) *
      (if 0 < x * y then (1 : ℝ) else -1) : ℝ) : ℂ) =
      ((dunklNormConst ν)⁻¹ : ℂ) * (Real.Gamma (ν + 3 / 2) : ℂ) / (2 * (ν : ℂ) + 1) *
        ((x * y : ℝ) : ℂ) := by exact_mod_cast hp2
  set E := Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ)))
  set F1 := Complex.regularizedHGFun 0 {(ν : ℂ) + 1 / 2} ((w * ((x * y : ℝ) : ℂ)) ^ 2 / 4)
  set F3 := Complex.regularizedHGFun 0 {(ν : ℂ) + 3 / 2} ((w * ((x * y : ℝ) : ℂ)) ^ 2 / 4)
  calc ((dunklNormConst ν)⁻¹ : ℂ) * w ^ ((ν + 1 / 2 : ℝ) : ℂ) * E *
        ((Real.Gamma (ν + 1 / 2) : ℂ) * F1 +
          w * ((x * y : ℝ) : ℂ) / (2 * (ν : ℂ) + 1) * (Real.Gamma (ν + 3 / 2) : ℂ) * F3)
      = (((dunklNormConst ν)⁻¹ : ℂ) * (Real.Gamma (ν + 1 / 2) : ℂ)) * w ^ ((ν + 1 / 2 : ℝ) : ℂ) *
          E * F1 +
        (((dunklNormConst ν)⁻¹ : ℂ) * (Real.Gamma (ν + 3 / 2) : ℂ) / (2 * (ν : ℂ) + 1) *
          ((x * y : ℝ) : ℂ)) * w * w ^ ((ν + 1 / 2 : ℝ) : ℂ) * E * F3 := by ring
    _ = _ := by rw [← hc1, ← hc2, ← hw_add]; push_cast; ring

/-- **Erratum #4 counterexample**: at `ν = 0`, `ħ = 1`, `t = 1`, `m = Complex.I`, `x = 1`, `y = 1`
(which satisfies all standing assumptions `-1 / 2 < ν`, `0 < ħ`, `0 < t`, `0 < m.im`, `x ≠ 0`,
`y ≠ 0`), the printed `\eqref{KfreeI}` expression without `1 / 2` equals
`2 * dunklFreeKernel 0 1 1 Complex.I 1 1` and strictly differs from the true value. -/
theorem dunklFreeKernel_missing_half_counterexample :
    let printedRHS : ℂ :=
      Complex.I / (Complex.I * (1 : ℂ) * (1 : ℂ) *
          ((|(1 : ℝ) * 1| ^ ((0 : ℝ) - 1 / 2) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((1 : ℝ) ^ 2 + 1 ^ 2 : ℝ) : ℂ) /
          (2 * Complex.I * (1 : ℂ) * (1 : ℂ))) *
        (Complex.besselI (((0 : ℝ) - 1 / 2 : ℝ) : ℂ)
            (Complex.I * ((|(1 : ℝ) * 1| : ℝ) : ℂ) / (Complex.I * (1 : ℂ) * (1 : ℂ))) +
          ((if (0 : ℝ) < 1 * 1 then (1 : ℝ) else -1 : ℝ) : ℂ) *
            Complex.besselI (((0 : ℝ) + 1 / 2 : ℝ) : ℂ)
              (Complex.I * ((|(1 : ℝ) * 1| : ℝ) : ℂ) / (Complex.I * (1 : ℂ) * (1 : ℂ))))
    printedRHS = 2 * dunklFreeKernel 0 1 1 Complex.I 1 1 ∧
      printedRHS ≠ dunklFreeKernel 0 1 1 Complex.I 1 1 := by
  intro printedRHS
  have heq := dunklFreeKernel_eq_besselI (ν := 0) (by norm_num) (ħ := 1) (t := 1) (by norm_num)
    Complex.I_ne_zero (x := 1) (y := 1) one_ne_zero one_ne_zero
  have h2 : printedRHS = 2 * dunklFreeKernel 0 1 1 Complex.I 1 1 := by
    have heq' : dunklFreeKernel 0 1 1 Complex.I 1 1 = (1 / 2 : ℂ) * printedRHS := by
      rw [heq]; dsimp only [printedRHS]; simp only [Complex.ofReal_one]; ring
    linear_combination -2 * heq'
  refine ⟨h2, fun hne ↦ ?_⟩
  have hk0 : dunklFreeKernel 0 1 1 Complex.I 1 1 = 0 := by rw [h2] at hne; linear_combination hne
  have hval := dunklFreeKernel_zero_order (ħ := 1) (t := 1) (by norm_num) Complex.I_ne_zero 1 1
  rw [hk0] at hval
  have hnz : (Complex.I / (2 * Real.pi * Complex.I * 1 * 1)) ^ ((1 / 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I / 1 * (Complex.I / (2 * 1)) * (((1 - 1 : ℝ) ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl ?_)) (Complex.exp_ne_zero _)
    rw [show Complex.I / (2 * (Real.pi : ℂ) * Complex.I * 1 * 1) = (2 * (Real.pi : ℂ))⁻¹ by
      field_simp [Complex.I_ne_zero]]
    exact inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact hnz hval.symm

/-! ### 2. Spectral Integral Representations (`\eqref{Kspectral}`, `\eqref{Kspectral2}`) -/

private lemma integrable_dunklMeasure_of_isEvenFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : ℝ} {g : ℝ → E} (hg : IsEvenFun g)
    (hi : IntegrableOn (fun k : ℝ ↦ (k ^ (2 * ν)) • g k) (Set.Ioi 0) volume) :
    Integrable g (dunklMeasure ν) := by
  rw [integrable_dunklMeasure_iff]
  have hIoi : IntegrableOn (fun k : ℝ ↦ (|k| ^ (2 * ν)) • g k) (Set.Ioi 0) volume :=
    hi.congr_fun (fun k (hk : 0 < k) ↦ by rw [abs_of_pos hk]) measurableSet_Ioi
  have hIci : IntegrableOn (fun k : ℝ ↦ (|k| ^ (2 * ν)) • g k) (Set.Ici 0) volume := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hIic : IntegrableOn (fun k : ℝ ↦ (|k| ^ (2 * ν)) • g k) (Set.Iic 0) volume := by
    have hmap : (volume : Measure ℝ) = Measure.map (Homeomorph.neg ℝ) volume :=
      (Measure.map_neg_eq_self (volume : Measure ℝ)).symm
    rw [hmap, (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff,
      show (Homeomorph.neg ℝ : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici 0 by ext x; simp]
    refine hIci.congr_fun (fun k _ ↦ ?_) measurableSet_Ici
    change |k| ^ (2 * ν) • g k = |-k| ^ (2 * ν) • g (-k)
    rw [abs_neg, (isEvenFun_def _).mp hg k]
  simpa [Set.Iic_union_Ici, integrableOn_univ] using hIic.union hIci

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {γ c : ℝ} (hγ : -1 < γ) (hc : 0 < c) :
    Integrable fun k : ℝ ↦ |k| ^ γ * Real.exp (-c * k ^ 2) := by
  have hi := integrable_dunklMeasure_of_isEvenFun (ν := γ / 2)
    (g := fun k ↦ Real.exp (-c * k ^ 2)) ((isEvenFun_def _).mpr fun k ↦ by simp)
    ((integrableOn_rpow_mul_exp_neg_mul_sq hc hγ).congr_fun
      (fun k _ ↦ by simp [smul_eq_mul, show 2 * (γ / 2) = γ by ring]) measurableSet_Ioi)
  rw [integrable_dunklMeasure_iff] at hi
  exact hi.congr (ae_of_all _ fun k ↦ by simp [smul_eq_mul, show 2 * (γ / 2) = γ by ring])

/-- Integrability of the spectral integrand of `dunklFreeKernel` (`\eqref{Kspectral}`) against
`dunklMeasure ν` for `-1 / 2 < ν`, `0 < ħ * t`, and `0 < m.im`. -/
theorem integrable_dunklFreeKernel_spectral {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ} (ht : 0 < ħ * t)
    {m : ℂ} (hm : 0 < m.im) (x y : ℝ) :
    Integrable (fun k : ℝ ↦
      Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
        dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) *
        starRingEnd ℂ (dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)))) (dunklMeasure ν) := by
  set α : ℂ := Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)
  have hα : 0 < α.re := re_I_mul_div_two_mul_pos ht hm
  let a : ℝ := |y| / (2 * ν + 1)
  let b : ℝ := |x| / (2 * ν + 1)
  have hdom : Integrable (fun k : ℝ ↦
      |k| ^ (2 * ν) * Real.exp (-α.re * k ^ 2) +
        (a + b) * (|k| ^ (2 * ν + 1) * Real.exp (-α.re * k ^ 2)) +
        a * b * (|k| ^ (2 * ν + 2) * Real.exp (-α.re * k ^ 2))) volume :=
    ((integrable_abs_rpow_mul_exp_neg_mul_sq (by linarith) hα).add
      ((integrable_abs_rpow_mul_exp_neg_mul_sq (by linarith) hα).const_mul _)).add
      ((integrable_abs_rpow_mul_exp_neg_mul_sq (by linarith) hα).const_mul _)
  rw [integrable_dunklMeasure_iff]
  have hE : Continuous fun u : ℂ ↦ dunklKernel ν u := (differentiable_dunklKernel hν).continuous
  have hm_meas : Measurable (fun k : ℝ ↦ (|k| ^ (2 * ν)) •
      (Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
        dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) *
        starRingEnd ℂ (dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ))))) :=
    (continuous_abs.measurable.pow_const _).smul
      (((Complex.continuous_exp.comp (by fun_prop)).mul (hE.comp (by fun_prop))).mul
        (Complex.continuous_conj.comp (hE.comp (by fun_prop)))).measurable
  refine hdom.mono' hm_meas.aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr (by simp : volume {k : ℝ | ¬k ≠ 0} = 0)] with k hk0
  have hk : 0 < |k| := abs_pos.mpr hk0
  have h1 := norm_dunklKernel_I_mul_ofReal_le hν (k * y)
  have h2 := norm_dunklKernel_I_mul_ofReal_le hν (k * x)
  rw [Complex.ofReal_mul, ← mul_assoc, abs_mul, mul_comm |k| |y|, mul_div_right_comm] at h1
  rw [Complex.ofReal_mul, ← mul_assoc, abs_mul, mul_comm |k| |x|, mul_div_right_comm] at h2
  have hexp_re : (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)).re = -α.re * k ^ 2 := by
    rw [show -Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m) = -α * (k : ℂ) ^ 2 by
      dsimp [α]; ring, ← Complex.ofReal_pow, neg_mul, Complex.neg_re, Complex.re_mul_ofReal,
      ← neg_mul]
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg k) _), norm_mul, norm_mul,
    Complex.norm_conj, Complex.norm_exp, hexp_re]
  have hprod : ‖dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))‖ *
      ‖dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤ (1 + a * |k|) * (1 + b * |k|) :=
    mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hp1 : |k| ^ (2 * ν + 1) = |k| ^ (2 * ν) * |k| := by rw [Real.rpow_add hk, Real.rpow_one]
  have hp2 : |k| ^ (2 * ν + 2) = |k| ^ (2 * ν) * k ^ 2 := by
    rw [Real.rpow_add hk, Real.rpow_two, sq_abs]
  calc |k| ^ (2 * ν) * (Real.exp (-α.re * k ^ 2) *
          ‖dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))‖ *
          ‖dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ))‖)
      ≤ |k| ^ (2 * ν) * (Real.exp (-α.re * k ^ 2) * ((1 + a * |k|) * (1 + b * |k|))) := by
        rw [mul_assoc (Real.exp _)]; gcongr
    _ = _ := by rw [hp1, hp2, ← sq_abs k]; ring

/-- Spectral integral representation of `dunklFreeKernel` (`\eqref{Kspectral}`) for all
`-1 / 2 < ν`, `0 < ħ * t`, `0 < m.im`, and all `x, y : ℝ`. -/
theorem dunklFreeKernel_eq_spectral {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ} (ht : 0 < ħ * t)
    {m : ℂ} (hm : 0 < m.im) (x y : ℝ) :
    dunklFreeKernel ν ħ t m x y =
      ((dunklNormConst ν ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ k : ℝ,
          Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
            dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) *
            starRingEnd ℂ (dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)))
          ∂(dunklMeasure ν) := by
  set α : ℂ := Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)
  set w : ℂ := m / (Complex.I * ((ħ * t : ℝ) : ℂ))
  have hα : 0 < α.re := re_I_mul_div_two_mul_pos ht hm
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hhtC : ((ħ * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hw_eq : w = (2 * α)⁻¹ := by dsimp [w, α]; field_simp [hm0, Complex.I_ne_zero, hhtC]
  have h2α_arg : (2 * α).arg ≠ Real.pi := fun h ↦ by
    have hre := (Complex.arg_eq_pi_iff.mp h).1; simp at hre; linarith
  have hw_pow : w ^ ((ν + 1 / 2 : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-(ν + 1 / 2)) : ℝ) : ℂ) * α ^ (-((ν + 1 / 2 : ℝ) : ℂ)) := by
    rw [hw_eq, Complex.inv_cpow (2 * α) _ h2α_arg, show (2 : ℂ) * α = ((2 : ℝ) : ℂ) * α by norm_num,
      TauCeti.ofReal_mul_cpow zero_le_two, ← Complex.ofReal_cpow zero_le_two, mul_inv,
      ← Complex.ofReal_inv, ← Real.rpow_neg two_pos.le, ← Complex.cpow_neg]
  let f : ℝ → ℂ := fun k ↦
    Complex.exp (-α * (k : ℂ) ^ 2) * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) *
      starRingEnd ℂ (dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)))
  let C₀ : ℝ := dunklNormConst ν / 2
  let f₁ : ℝ → ℂ := fun k ↦ ((C₀ ^ 2 : ℝ) : ℂ) * Complex.exp (-α * (k : ℂ) ^ 2) *
    (MeasureTheory.hankelKernel1D (2 * ν) (|y| * |k|) : ℂ) *
    (MeasureTheory.hankelKernel1D (2 * ν) (|x| * |k|) : ℂ)
  let f₂ : ℝ → ℂ := fun k ↦ ((C₀ ^ 2 * (x * y) : ℝ) : ℂ) * Complex.exp (-α * (k : ℂ) ^ 2) *
    (k : ℂ) ^ 2 * (MeasureTheory.hankelKernel1D (2 * ν + 2) (|y| * |k|) : ℂ) *
    (MeasureTheory.hankelKernel1D (2 * ν + 2) (|x| * |k|) : ℂ)
  let fo : ℝ → ℂ := fun k ↦ Complex.I * ((C₀ ^ 2 : ℝ) : ℂ) * (k : ℂ) *
    Complex.exp (-α * (k : ℂ) ^ 2) *
    ((y : ℂ) * (MeasureTheory.hankelKernel1D (2 * ν + 2) (|y| * |k|) : ℂ) *
        (MeasureTheory.hankelKernel1D (2 * ν) (|x| * |k|) : ℂ) -
      (x : ℂ) * (MeasureTheory.hankelKernel1D (2 * ν) (|y| * |k|) : ℂ) *
        (MeasureTheory.hankelKernel1D (2 * ν + 2) (|x| * |k|) : ℂ))
  have hf_split (k : ℝ) : f k = (f₁ k + f₂ k) + fo k := by
    have hEy := dunklKernel_I_mul_ofReal_eq_hankelKernel1D hν (k * y)
    have hEx : starRingEnd ℂ (dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ))) =
        ((C₀ * MeasureTheory.hankelKernel1D (2 * ν) |k * x| : ℝ) : ℂ) -
          Complex.I * ((C₀ * (k * x) *
            MeasureTheory.hankelKernel1D (2 * ν + 2) |k * x| : ℝ) : ℂ) := by
      rw [mul_assoc, ← Complex.ofReal_mul, ← dunklKernel_neg_I_mul_ofReal hν,
        show -Complex.I * ((k * x : ℝ) : ℂ) = Complex.I * ((-(k * x) : ℝ) : ℂ) by push_cast; ring,
        dunklKernel_I_mul_ofReal_eq_hankelKernel1D hν (-(k * x)), abs_neg]
      dsimp [C₀]; push_cast; ring
    dsimp [f, f₁, f₂, fo]
    rw [mul_assoc Complex.I (k : ℂ) (y : ℂ), ← Complex.ofReal_mul, hEy, hEx, abs_mul,
      mul_comm |k| |y|, abs_mul, mul_comm |k| |x|]
    dsimp [C₀]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hf_int : Integrable f (dunklMeasure ν) :=
    (integrable_dunklFreeKernel_spectral hν ht hm x y).congr
      (ae_of_all _ fun k ↦ by dsimp [f, α]; ring_nf)
  have hf_neg : Integrable (fun k ↦ f (-k)) (dunklMeasure ν) :=
    (measurePreserving_neg_dunklMeasure ν).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hf_int
  have h1_even : IsEvenFun f₁ := (isEvenFun_def _).mpr fun k ↦ by simp [f₁]
  have h2_even : IsEvenFun f₂ := (isEvenFun_def _).mpr fun k ↦ by simp [f₂]
  have ho_odd : IsOddFun fo := (isOddFun_def _).mpr fun k ↦ by simp [fo]
  have hf12_int : Integrable (fun k ↦ f₁ k + f₂ k) (dunklMeasure ν) := by
    refine ((hf_int.add hf_neg).div_const 2).congr (ae_of_all _ fun k ↦ ?_)
    have h1 := (isEvenFun_def _).mp h1_even k
    have h2 := (isEvenFun_def _).mp h2_even k
    have ho := (isOddFun_def _).mp ho_odd k
    change (f k + f (-k)) / 2 = f₁ k + f₂ k
    rw [hf_split k, hf_split (-k), h1, h2, ho]; ring
  have hf1_int : Integrable f₁ (dunklMeasure ν) := by
    refine integrable_dunklMeasure_of_isEvenFun h1_even ?_
    refine IntegrableOn.congr_fun ((integrableOn_cexp_neg_mul_sq_mul_hankelKernel1D_mul
      (by linarith : -1 < 2 * ν) hα (abs_nonneg y) (abs_nonneg x)).const_mul ((C₀ ^ 2 : ℝ) : ℂ))
      (fun k (hk : 0 < k) ↦ by dsimp [f₁]; rw [abs_of_pos hk, mul_comm |y| k, mul_comm |x| k]; ring)
      measurableSet_Ioi
  have hf2_int : Integrable f₂ (dunklMeasure ν) :=
    (hf12_int.sub hf1_int).congr (ae_of_all _ fun k ↦ by rw [Pi.sub_apply]; ring)
  have hint_eq : ∫ k : ℝ, Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
        dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) *
        starRingEnd ℂ (dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ))) ∂(dunklMeasure ν) =
      ∫ k : ℝ, f₁ k ∂(dunklMeasure ν) + ∫ k : ℝ, f₂ k ∂(dunklMeasure ν) := by
    have hc : ∫ k : ℝ, Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
        dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) *
        starRingEnd ℂ (dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ))) ∂(dunklMeasure ν) =
        ∫ k : ℝ, f k ∂(dunklMeasure ν) :=
      integral_congr_ae (ae_of_all _ fun k ↦ by dsimp [f, α]; ring_nf)
    rw [hc, integral_congr_ae (ae_of_all _ hf_split),
      integral_add hf12_int (hf_int.sub hf12_int |>.congr (ae_of_all _ fun k ↦ by
        rw [Pi.sub_apply, hf_split k]; ring)),
      integral_dunklMeasure_of_isOddFun ν ho_odd, add_zero, integral_add hf1_int hf2_int]
  have hf1_val : ∫ k : ℝ, f₁ k ∂(dunklMeasure ν) =
      (2 : ℝ) • (((C₀ ^ 2 : ℝ) : ℂ) * ((((2 : ℝ) ^ (-(2 * ν)) : ℝ) : ℂ) *
        α ^ (-(((2 * ν + 1) / 2 : ℝ) : ℂ)) *
        Complex.exp (-((|y| ^ 2 + |x| ^ 2 : ℝ) : ℂ) / (4 * α)) *
        Complex.regularizedHGFun 0 {(((2 * ν + 1) / 2 : ℝ) : ℂ)}
          ((((|y| * |x| : ℝ) : ℂ) / (4 * α)) ^ 2))) := by
    rw [integral_dunklMeasure_of_isEvenFun ν h1_even, integral_besselMeasure1D_eq_setIntegral,
      ← integral_cexp_neg_mul_sq_mul_hankelKernel1D_mul (by linarith : -1 < 2 * ν) hα
        (abs_nonneg y) (abs_nonneg x), ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun k (hk : 0 < k) ↦ ?_
    dsimp [f₁]; rw [abs_of_pos hk]; ring
  have hf2_val : ∫ k : ℝ, f₂ k ∂(dunklMeasure ν) =
      (2 : ℝ) • (((C₀ ^ 2 * (x * y) : ℝ) : ℂ) * ((((2 : ℝ) ^ (-(2 * ν + 2)) : ℝ) : ℂ) *
        α ^ (-(((2 * ν + 2 + 1) / 2 : ℝ) : ℂ)) *
        Complex.exp (-((|y| ^ 2 + |x| ^ 2 : ℝ) : ℂ) / (4 * α)) *
        Complex.regularizedHGFun 0 {(((2 * ν + 2 + 1) / 2 : ℝ) : ℂ)}
          ((((|y| * |x| : ℝ) : ℂ) / (4 * α)) ^ 2))) := by
    rw [integral_dunklMeasure_of_isEvenFun ν h2_even, integral_besselMeasure1D_eq_setIntegral,
      ← integral_cexp_neg_mul_sq_mul_hankelKernel1D_mul (by linarith : -1 < 2 * ν + 2) hα
        (abs_nonneg y) (abs_nonneg x), ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun k (hk : 0 < k) ↦ ?_
    dsimp [f₂]; rw [abs_of_pos hk, Real.rpow_add hk, Real.rpow_two]; push_cast; ring
  have hnc : dunklNormConst ν ≠ 0 := (dunklNormConst_pos hν).ne'
  have hc1R : (dunklNormConst ν ^ 2)⁻¹ * (2 * (C₀ ^ 2 * (2 : ℝ) ^ (-(2 * ν)))) =
      (dunklNormConst ν)⁻¹ * (2 : ℝ) ^ (-(ν + 1 / 2)) * Real.Gamma (ν + 1 / 2) := by
    rw [mul_right_comm _ _ (Real.Gamma _), dunklNormConst_inv_mul_Gamma hν]
    have h2 : (2 : ℝ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (-(ν + 1 / 2)) =
        2⁻¹ * (2 : ℝ) ^ (-(2 * ν)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    dsimp [C₀]; rw [h2]; field_simp [hnc]
  have hc2R : (dunklNormConst ν ^ 2)⁻¹ * (2 * (C₀ ^ 2 * (x * y) * (2 : ℝ) ^ (-(2 * ν + 2)))) =
      (dunklNormConst ν)⁻¹ * (2 : ℝ) ^ (-(ν + 1 / 2)) * Real.Gamma (ν + 3 / 2) /
        (2 * ν + 1) * (x * y / 2) := by
    rw [show (dunklNormConst ν)⁻¹ * (2 : ℝ) ^ (-(ν + 1 / 2)) * Real.Gamma (ν + 3 / 2) /
        (2 * ν + 1) * (x * y / 2) =
      ((dunklNormConst ν)⁻¹ * Real.Gamma (ν + 3 / 2) / (2 * ν + 1)) *
        (2 : ℝ) ^ (-(ν + 1 / 2)) * (x * y / 2) by ring,
      dunklNormConst_inv_mul_Gamma_three_halves hν]
    have h2 : (2 : ℝ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (-(ν + 1 / 2)) =
        2 * (2 : ℝ) ^ (-(2 * ν + 2)) := by
      rw [← Real.rpow_add two_pos, show -(ν + 1 / 2) + -(ν + 1 / 2) = 1 + -(2 * ν + 2) by ring,
        Real.rpow_add two_pos, Real.rpow_one]
    dsimp [C₀]; rw [show (dunklNormConst ν ^ 2)⁻¹ *
      (2 * ((dunklNormConst ν / 2) ^ 2 * (x * y) * (2 : ℝ) ^ (-(2 * ν + 2)))) =
      (dunklNormConst ν ^ 2 / dunklNormConst ν ^ 2) * (x * y / 4) *
        (2 * (2 : ℝ) ^ (-(2 * ν + 2))) by ring, div_self (pow_ne_zero 2 hnc), one_mul, ← h2]
    ring
  have hα2 : α ^ (-(((2 * ν + 2 + 1) / 2 : ℝ) : ℂ)) =
      α ^ (-((ν + 1 / 2 : ℝ) : ℂ)) * (2 * w) := by
    rw [show -(((2 * ν + 2 + 1) / 2 : ℝ) : ℂ) = -((ν + 1 / 2 : ℝ) : ℂ) + (-1) by push_cast; ring,
      Complex.cpow_add _ _ hα_ne, Complex.cpow_neg_one, hw_eq]; field_simp [hα_ne]
  have hsq : (((|y| * |x| : ℝ) : ℂ) / (4 * α)) ^ 2 = (w * ((x * y : ℝ) : ℂ)) ^ 2 / 4 := by
    rw [hw_eq, div_pow, ← Complex.ofReal_pow, mul_pow, sq_abs, sq_abs]; push_cast; ring
  have hexp_eq : -((|y| ^ 2 + |x| ^ 2 : ℝ) : ℂ) / (4 * α) =
      -m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ)) := by
    rw [sq_abs, sq_abs, show α = Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m) from rfl]
    push_cast; field_simp [hm0, Complex.I_ne_zero, hhtC]; ring
  have hc1C : ((dunklNormConst ν ^ 2 : ℝ)⁻¹ : ℂ) * ((2 : ℂ) * (((C₀ ^ 2 : ℝ) : ℂ) *
      (((2 : ℝ) ^ (-(2 * ν)) : ℝ) : ℂ))) =
      ((dunklNormConst ν)⁻¹ : ℂ) * (((2 : ℝ) ^ (-(ν + 1 / 2)) : ℝ) : ℂ) *
        (Real.Gamma (ν + 1 / 2) : ℂ) := by
    have : (((dunklNormConst ν ^ 2)⁻¹ * (2 * (C₀ ^ 2 * (2 : ℝ) ^ (-(2 * ν)))) : ℝ) : ℂ) =
        (((dunklNormConst ν)⁻¹ * (2 : ℝ) ^ (-(ν + 1 / 2)) *
          Real.Gamma (ν + 1 / 2) : ℝ) : ℂ) := by exact_mod_cast hc1R
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using this
  have hc2C : ((dunklNormConst ν ^ 2 : ℝ)⁻¹ : ℂ) * ((2 : ℂ) * (((C₀ ^ 2 * (x * y) : ℝ) : ℂ) *
      (((2 : ℝ) ^ (-(2 * ν + 2)) : ℝ) : ℂ))) =
      ((dunklNormConst ν)⁻¹ : ℂ) * (((2 : ℝ) ^ (-(ν + 1 / 2)) : ℝ) : ℂ) *
        (Real.Gamma (ν + 3 / 2) : ℂ) / (2 * (ν : ℂ) + 1) * (((x * y : ℝ) : ℂ) / 2) := by
    have : (((dunklNormConst ν ^ 2)⁻¹ *
        (2 * (C₀ ^ 2 * (x * y) * (2 : ℝ) ^ (-(2 * ν + 2)))) : ℝ) : ℂ) =
        (((dunklNormConst ν)⁻¹ * (2 : ℝ) ^ (-(ν + 1 / 2)) * Real.Gamma (ν + 3 / 2) /
          (2 * ν + 1) * (x * y / 2) : ℝ) : ℂ) := by exact_mod_cast hc2R
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_ofNat] using this
  rw [hint_eq, hf1_val, hf2_val, Complex.real_smul, Complex.real_smul, dunklFreeKernel_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hm0⟩ h, dunklKernel_eq_regularizedHGFun hν,
    show m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)) = w * ((x * y : ℝ) : ℂ) by
      dsimp [w]; ring, hw_pow, hα2, hsq, hexp_eq,
    show ((2 * ν + 1) / 2 : ℝ) = ν + 1 / 2 by ring,
    show ((2 * ν + 2 + 1) / 2 : ℝ) = ν + 3 / 2 by ring,
    show Complex.Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl,
    show Complex.Gamma ((ν : ℂ) + 3 / 2) = (Real.Gamma (ν + 3 / 2) : ℂ) by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 3 / 2 = ((ν + 3 / 2 : ℝ) : ℂ) by push_cast; ring]
  set E := Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ)))
  set R1 := Complex.regularizedHGFun 0 {((ν + 1 / 2 : ℝ) : ℂ)} ((w * ((x * y : ℝ) : ℂ)) ^ 2 / 4)
  set R3 := Complex.regularizedHGFun 0 {((ν + 3 / 2 : ℝ) : ℂ)} ((w * ((x * y : ℝ) : ℂ)) ^ 2 / 4)
  have ht1 : ((dunklNormConst ν)⁻¹ : ℂ) *
      ((((2 : ℝ) ^ (-(ν + 1 / 2)) : ℝ) : ℂ) * α ^ (-((ν + 1 / 2 : ℝ) : ℂ))) * E *
      ((Real.Gamma (ν + 1 / 2) : ℂ) * R1) =
      ((dunklNormConst ν ^ 2 : ℝ)⁻¹ : ℂ) * ((2 : ℂ) * (((C₀ ^ 2 : ℝ) : ℂ) *
        (((2 : ℝ) ^ (-(2 * ν)) : ℝ) : ℂ) * α ^ (-((ν + 1 / 2 : ℝ) : ℂ)) * E * R1)) := by
    calc _ = (((dunklNormConst ν)⁻¹ : ℂ) * (((2 : ℝ) ^ (-(ν + 1 / 2)) : ℝ) : ℂ) *
          (Real.Gamma (ν + 1 / 2) : ℂ)) * (α ^ (-((ν + 1 / 2 : ℝ) : ℂ)) * E * R1) := by ring
      _ = _ := by rw [← hc1C]; ring
  have ht2 : ((dunklNormConst ν)⁻¹ : ℂ) *
      ((((2 : ℝ) ^ (-(ν + 1 / 2)) : ℝ) : ℂ) * α ^ (-((ν + 1 / 2 : ℝ) : ℂ))) * E *
      (w * ((x * y : ℝ) : ℂ) / (2 * (ν : ℂ) + 1) * (Real.Gamma (ν + 3 / 2) : ℂ) * R3) =
      ((dunklNormConst ν ^ 2 : ℝ)⁻¹ : ℂ) * ((2 : ℂ) * (((C₀ ^ 2 * (x * y) : ℝ) : ℂ) *
        (((2 : ℝ) ^ (-(2 * ν + 2)) : ℝ) : ℂ) * (α ^ (-((ν + 1 / 2 : ℝ) : ℂ)) * (2 * w)) *
        E * R3)) := by
    calc _ = (((dunklNormConst ν)⁻¹ : ℂ) * (((2 : ℝ) ^ (-(ν + 1 / 2)) : ℝ) : ℂ) *
          (Real.Gamma (ν + 3 / 2) : ℂ) / (2 * (ν : ℂ) + 1) * (((x * y : ℝ) : ℂ) / 2)) *
          ((α ^ (-((ν + 1 / 2 : ℝ) : ℂ)) * (2 * w)) * E * R3) := by ring
      _ = _ := by rw [← hc2C]; ring
  rw [mul_add (((dunklNormConst ν)⁻¹ : ℂ) * _ * E), mul_add ((dunklNormConst ν ^ 2 : ℝ)⁻¹ : ℂ),
    ht1, ht2]; push_cast; ring

/-- Bessel-`J` half-line spectral representation of `dunklFreeKernel` (`\eqref{Kspectral2}`) for
`-1 / 2 < ν`, `0 < ħ * t`, `0 < m.im`, and `x ≠ 0, y ≠ 0`. -/
theorem dunklFreeKernel_eq_spectral_besselJ {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ} (ht : 0 < ħ * t)
    {m : ℂ} (hm : 0 < m.im) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    dunklFreeKernel ν ħ t m x y =
      (((4 : ℝ) ^ ν * Real.Gamma (ν + 1 / 2) ^ 2 /
          (dunklNormConst ν ^ 2 * |x * y| ^ (ν - 1 / 2)) : ℝ) : ℂ) *
        ∫ k in Set.Ioi (0 : ℝ),
          (k : ℂ) * Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
            ((Real.besselJ (ν - 1 / 2) (k * |x|) : ℂ) *
                (Real.besselJ (ν - 1 / 2) (k * |y|) : ℂ) +
              ((if 0 < x * y then (1 : ℝ) else -1 : ℝ) : ℂ) *
                (Real.besselJ (ν + 1 / 2) (k * |x|) : ℂ) *
                (Real.besselJ (ν + 1 / 2) (k * |y|) : ℂ)) := by
  set α : ℂ := Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)
  have hα : 0 < α.re := re_I_mul_div_two_mul_pos ht hm
  have hax : 0 < |x| := abs_pos.mpr hx
  have hay : 0 < |y| := abs_pos.mpr hy
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hint1 := integrableOn_cexp_neg_mul_sq_mul_besselJ_mul (by linarith : -1 < ν - 1 / 2)
    hα hax hay
  have hint2 := (integrableOn_cexp_neg_mul_sq_mul_besselJ_mul (by linarith : -1 < ν + 1 / 2)
    hα hax hay).const_mul ((if 0 < x * y then (1 : ℝ) else -1 : ℝ) : ℂ)
  have hcongr : ∫ k in Set.Ioi (0 : ℝ),
      (k : ℂ) * Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
        ((Real.besselJ (ν - 1 / 2) (k * |x|) : ℂ) *
            (Real.besselJ (ν - 1 / 2) (k * |y|) : ℂ) +
          ((if 0 < x * y then (1 : ℝ) else -1 : ℝ) : ℂ) *
            (Real.besselJ (ν + 1 / 2) (k * |x|) : ℂ) *
            (Real.besselJ (ν + 1 / 2) (k * |y|) : ℂ)) =
      (∫ k in Set.Ioi (0 : ℝ), (k : ℂ) * Complex.exp (-α * (k : ℂ) ^ 2) *
          (Real.besselJ (ν - 1 / 2) (|x| * k) : ℂ) *
          (Real.besselJ (ν - 1 / 2) (|y| * k) : ℂ)) +
        ((if 0 < x * y then (1 : ℝ) else -1 : ℝ) : ℂ) *
          ∫ k in Set.Ioi (0 : ℝ), (k : ℂ) * Complex.exp (-α * (k : ℂ) ^ 2) *
            (Real.besselJ (ν + 1 / 2) (|x| * k) : ℂ) *
            (Real.besselJ (ν + 1 / 2) (|y| * k) : ℂ) := by
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [show -Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m) = -α * (k : ℂ) ^ 2 by
      dsimp [α]; ring, mul_comm k |x|, mul_comm k |y|]; ring
  rw [hcongr, integral_cexp_neg_mul_sq_mul_besselJ_mul (by linarith : -1 < ν - 1 / 2) hα hax hay,
    integral_cexp_neg_mul_sq_mul_besselJ_mul (by linarith : -1 < ν + 1 / 2) hα hax hay,
    dunklFreeKernel_eq_besselI hν ht hm0 hx hy]
  have h2α : 1 / (2 * α) = m / (Complex.I * (ħ : ℂ) * (t : ℂ)) := by
    have hht := mul_ne_zero_iff.mp ht.ne'
    have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.2
    dsimp [α]; push_cast; field_simp [hm0, Complex.I_ne_zero, hħC, htC]
  have h4α : -((|x| ^ 2 + |y| ^ 2 : ℝ) : ℂ) / (4 * α) =
      -m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * (ħ : ℂ) * (t : ℂ)) := by
    rw [sq_abs, sq_abs, show (4 * α) = 2 * (2 * α) by ring,
      show -((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * (2 * α)) =
        -((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2 * (1 / (2 * α)) by ring, h2α]; ring
  have hxy_arg : ((|x| * |y| : ℝ) : ℂ) / (2 * α) =
      m * ((|x * y| : ℝ) : ℂ) / (Complex.I * (ħ : ℂ) * (t : ℂ)) := by
    rw [← abs_mul, div_eq_mul_one_div, h2α]; ring
  have hc_real : (4 : ℝ) ^ ν * Real.Gamma (ν + 1 / 2) ^ 2 /
      (dunklNormConst ν ^ 2 * |x * y| ^ (ν - 1 / 2)) =
      (1 / 2 : ℝ) * (|x * y| ^ (ν - 1 / 2))⁻¹ := by
    have h4 : (4 : ℝ) ^ ν = (2 : ℝ) ^ (2 * ν) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    have h2sq : ((2 : ℝ) ^ (ν + 1 / 2)) ^ 2 = (2 : ℝ) ^ (2 * ν) * 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le,
        show (ν + 1 / 2) * (2 : ℕ) = 2 * ν + 1 by push_cast; ring, Real.rpow_add_one two_pos.ne']
    have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h2v : (2 : ℝ) ^ (2 * ν) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [dunklNormConst_def, mul_pow, h4, h2sq]
    calc (2 : ℝ) ^ (2 * ν) * Real.Gamma (ν + 1 / 2) ^ 2 /
          ((2 : ℝ) ^ (2 * ν) * 2 * Real.Gamma (ν + 1 / 2) ^ 2 * |x * y| ^ (ν - 1 / 2))
        = (1 / 2 : ℝ) * (|x * y| ^ (ν - 1 / 2))⁻¹ *
            (((2 : ℝ) ^ (2 * ν) / (2 : ℝ) ^ (2 * ν)) *
              (Real.Gamma (ν + 1 / 2) ^ 2 / Real.Gamma (ν + 1 / 2) ^ 2)) := by ring
      _ = _ := by rw [div_self h2v, div_self (pow_ne_zero 2 hG), mul_one, mul_one]
  have hcC : (((4 : ℝ) ^ ν * Real.Gamma (ν + 1 / 2) ^ 2 /
        (dunklNormConst ν ^ 2 * |x * y| ^ (ν - 1 / 2)) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (((|x * y| ^ (ν - 1 / 2) : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, ← hc_real]
  rw [h2α, h4α, hxy_arg, hcC]; ring

/-! ### 3. Integrability, Normalization, and Chapman–Kolmogorov Identity (`\eqref{KCrelation}`) -/

private lemma rpow_add_le_two_pow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have h1 := Real.rpow_le_rpow (add_nonneg ha hb)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b) hp
  rw [Real.mul_rpow two_pos.le (le_trans ha (le_max_left a b))] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
  · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

private lemma integrable_poly_mul_exp_dunklMeasure {ν c : ℝ} (hν : -1 / 2 < ν) (hc : 0 < c)
    (n : ℕ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ n * Real.exp (-c * y ^ 2)) (dunklMeasure ν) := by
  rw [integrable_dunklMeasure_iff]
  have hdom : Integrable (fun y : ℝ ↦ (2 : ℝ) ^ n *
      (|y| ^ (2 * ν) * Real.exp (-c * y ^ 2) +
        |y| ^ (2 * ν + (n : ℝ)) * Real.exp (-c * y ^ 2))) volume :=
    ((integrable_abs_rpow_mul_exp_neg_mul_sq (by linarith) hc).add
      (integrable_abs_rpow_mul_exp_neg_mul_sq (by linarith [Nat.cast_nonneg (α := ℝ) n])
        hc)).const_mul _
  have hc0 : Continuous fun y : ℝ ↦ (1 + |y|) ^ n * Real.exp (-c * y ^ 2) := by fun_prop
  refine hdom.mono' ((continuous_abs.measurable.pow_const _).smul
    hc0.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ 0} = 0)] with y hy0
  have h1 : (1 + |y|) ^ n ≤ (2 : ℝ) ^ n * (1 + |y| ^ n) := by
    simpa [Real.rpow_natCast] using
      rpow_add_le_two_pow_mul zero_le_one (abs_nonneg y) (Nat.cast_nonneg n)
  have hp : |y| ^ (2 * ν + (n : ℝ)) = |y| ^ (2 * ν) * |y| ^ n := by
    rw [Real.rpow_add (abs_pos.mpr hy0), Real.rpow_natCast]
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  calc |y| ^ (2 * ν) * ((1 + |y|) ^ n * Real.exp (-c * y ^ 2))
      ≤ |y| ^ (2 * ν) * ((2 : ℝ) ^ n * (1 + |y| ^ n) * Real.exp (-c * y ^ 2)) := by gcongr
    _ = _ := by rw [hp]; ring

private lemma norm_deriv_dunklKernel_le {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖deriv (dunklKernel ν) z‖ ≤ C * (1 + ‖z‖) * Real.exp |z.re| := by
  have hcont : Continuous (deriv (dunklKernel ν)) :=
    continuousOn_univ.mp ((analyticOnNhd_dunklKernel hν).deriv.continuousOn)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont.continuousOn
  let C₀ : ℝ := max M 0
  have hC₀ : 0 ≤ C₀ := le_max_right M 0
  have h2ν : 0 < 2 * ν + 1 := by linarith
  let C : ℝ := C₀ + (1 + 2 * |ν|) * (1 + 1 / (2 * ν + 1))
  refine ⟨C, add_nonneg hC₀ (by positivity), fun z ↦ ?_⟩
  have hexp : 1 ≤ Real.exp |z.re| := Real.one_le_exp (abs_nonneg _)
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hMb : ‖deriv (dunklKernel ν) z‖ ≤ C₀ :=
      (hM z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz1)).trans (le_max_left _ _)
    have hC0 : C₀ ≤ C := le_add_of_nonneg_right (by positivity)
    have h1z : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ‖deriv (dunklKernel ν) z‖ ≤ C₀ * 1 * 1 := by linarith
      _ ≤ C * (1 + ‖z‖) * Real.exp |z.re| := by gcongr
  · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hd : deriv (dunklKernel ν) z =
        dunklKernel ν z - (ν : ℂ) / z * (dunklKernel ν z - dunklKernel ν (-z)) := by
      have hsub := congrArg (z⁻¹ * ·) (eq_sub_iff_add_eq.mpr (mul_deriv_dunklKernel_add hν z))
      rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hz0,
        one_mul] at hsub
      rw [hsub]; ring
    have hb1 := norm_dunklKernel_le hν z
    have hb2 := norm_dunklKernel_le hν (-z)
    rw [norm_neg, Complex.neg_re, abs_neg] at hb2
    have hinv : |ν| / ‖z‖ ≤ |ν| := div_le_self (abs_nonneg ν) hz1.le
    have h1z : 1 + ‖z‖ / (2 * ν + 1) ≤ (1 + 1 / (2 * ν + 1)) * (1 + ‖z‖) := by
      have h0 : 0 ≤ 1 / (2 * ν + 1) := by positivity
      rw [show ‖z‖ / (2 * ν + 1) = (1 / (2 * ν + 1)) * ‖z‖ by ring]; nlinarith [norm_nonneg z]
    have hd_bd : ‖deriv (dunklKernel ν) z‖ ≤
        (1 + 2 * |ν|) * (1 + ‖z‖ / (2 * ν + 1)) * Real.exp |z.re| := by
      calc ‖deriv (dunklKernel ν) z‖
          ≤ ‖dunklKernel ν z‖ + |ν| / ‖z‖ * (‖dunklKernel ν z‖ + ‖dunklKernel ν (-z)‖) := by
            rw [hd]; refine (norm_sub_le _ _).trans ?_; gcongr
            rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ (1 + ‖z‖ / (2 * ν + 1)) * Real.exp |z.re| +
              |ν| * (2 * ((1 + ‖z‖ / (2 * ν + 1)) * Real.exp |z.re|)) := by gcongr; linarith
        _ = (1 + 2 * |ν|) * (1 + ‖z‖ / (2 * ν + 1)) * Real.exp |z.re| := by ring
    calc ‖deriv (dunklKernel ν) z‖
        ≤ (1 + 2 * |ν|) * ((1 + 1 / (2 * ν + 1)) * (1 + ‖z‖)) * Real.exp |z.re| :=
          hd_bd.trans (by gcongr)
      _ ≤ C * (1 + ‖z‖) * Real.exp |z.re| := by
          rw [← mul_assoc (1 + 2 * |ν|)]; dsimp [C]; gcongr; exact le_add_of_nonneg_left hC₀

private lemma exp_quad_norm_le {w : ℂ} {wmin M_re x y : ℝ} (hwmin : wmin ≤ w.re)
    (hwmax : w.re ≤ M_re) (hwpos : 0 < w.re) :
    ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
      Real.exp |(w * ((x * y : ℝ) : ℂ)).re| ≤
      Real.exp (M_re / 2 * x ^ 2) * Real.exp (-(wmin / 4) * y ^ 2) := by
  have hexp : ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ =
      Real.exp (-w.re * (x ^ 2 + y ^ 2) / 2) := by
    rw [Complex.norm_exp, show -w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2 =
      (-w / 2) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) by ring, Complex.re_mul_ofReal,
      show (-w / 2).re = -w.re / 2 by simp [Complex.div_ofNat_re]]; ring_nf
  rw [hexp, Complex.re_mul_ofReal, abs_mul, abs_of_pos hwpos, abs_mul, ← Real.exp_add,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ w.re / 4 * (|y| - 2 * |x|) ^ 2 := by positivity
  have halg : -w.re * (x ^ 2 + y ^ 2) / 2 + w.re * (|x| * |y|) =
      w.re / 2 * x ^ 2 - w.re / 4 * y ^ 2 - w.re / 4 * (|y| - 2 * |x|) ^ 2 := by
    nlinarith [sq_abs x, sq_abs y]
  have h1 : w.re / 2 * x ^ 2 ≤ M_re / 2 * x ^ 2 := by gcongr
  have h2 : wmin / 4 * y ^ 2 ≤ w.re / 4 * y ^ 2 := by gcongr
  linarith

private def dunklFreeKernelDeriv (ν ħ t x : ℝ) (m : ℂ) (y : ℝ) : ℂ :=
  let w : ℂ := m / (Complex.I * ((ħ * t : ℝ) : ℂ))
  let w' : ℂ := (Complex.I * ((ħ * t : ℝ) : ℂ))⁻¹
  ((dunklNormConst ν)⁻¹ : ℂ) * (
    ((((ν + 1 / 2 : ℝ) : ℂ) * w ^ (((ν + 1 / 2 : ℝ) : ℂ) - 1) * w') *
      Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2) *
      dunklKernel ν (w * ((x * y : ℝ) : ℂ))) +
    (w ^ ((ν + 1 / 2 : ℝ) : ℂ) *
      (-w' * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2 *
        Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)) *
      dunklKernel ν (w * ((x * y : ℝ) : ℂ))) +
    (w ^ ((ν + 1 / 2 : ℝ) : ℂ) * Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2) *
      (w' * ((x * y : ℝ) : ℂ) * deriv (dunklKernel ν) (w * ((x * y : ℝ) : ℂ)))))

private lemma continuous_dunklFreeKernelDeriv {ν : ℝ} (hν : -1 / 2 < ν) (ħ t x : ℝ) (m : ℂ) :
    Continuous (dunklFreeKernelDeriv ν ħ t x m) := by
  have hE : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν).continuous
  have hdE : Continuous (deriv (dunklKernel ν)) :=
    continuousOn_univ.mp ((analyticOnNhd_dunklKernel hν).deriv.continuousOn)
  unfold dunklFreeKernelDeriv
  fun_prop

private lemma hasDerivAt_dunklFreeKernel {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ} (ht : 0 < ħ * t)
    {m : ℂ} (hm : 0 < m.im) (x y : ℝ) :
    HasDerivAt (fun u : ℂ ↦ dunklFreeKernel ν ħ t u x y) (dunklFreeKernelDeriv ν ħ t x m y) m := by
  let w : ℂ → ℂ := fun u ↦ u / (Complex.I * ((ħ * t : ℝ) : ℂ))
  let w' : ℂ := (Complex.I * ((ħ * t : ℝ) : ℂ))⁻¹
  have hw_re_pos : 0 < (w m).re := by rw [div_I_mul_re ht m]; positivity
  have hw_slit : w m ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw_re_pos)
  have hev : (fun u : ℂ ↦ ((dunklNormConst ν)⁻¹ : ℂ) * (w u) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
      Complex.exp (-w u * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2) *
      dunklKernel ν (w u * ((x * y : ℝ) : ℂ))) =ᶠ[𝓝 m]
      fun u : ℂ ↦ dunklFreeKernel ν ħ t u x y := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hm]
      with u (hu : 0 < u.im)
    rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, fun e ↦ by simp [e] at hu⟩ h]
    dsimp [w]; push_cast; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
  have hw_d : HasDerivAt w w' m := by
    simpa [w, w', div_eq_mul_inv] using (hasDerivAt_id' m).mul_const w'
  have hpow_d := hw_d.cpow_const (c := ((ν + 1 / 2 : ℝ) : ℂ)) hw_slit
  have hexp_d : HasDerivAt (fun u ↦ Complex.exp (-w u * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2))
      (-w' * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2 *
        Complex.exp (-w m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)) m :=
    ((hw_d.neg.mul_const ((x ^ 2 + y ^ 2 : ℝ) : ℂ)).div_const 2).cexp.congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hker_d := ((differentiable_dunklKernel hν _).hasDerivAt).comp m
    (hw_d.mul_const ((x * y : ℝ) : ℂ))
  exact (((hpow_d.const_mul ((dunklNormConst ν)⁻¹ : ℂ)).mul hexp_d).mul hker_d).congr_deriv
    (by unfold dunklFreeKernelDeriv; dsimp [w, w']; ring)

private lemma norm_cpow_ofReal_le_max {z : ℂ} {a b : ℝ} (ha : 0 < a) (hlo : a ≤ ‖z‖)
    (hhi : ‖z‖ ≤ b) (e : ℝ) :
    ‖z ^ (e : ℂ)‖ ≤ max (a ^ e) (b ^ e) := by
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hlo).ne'
  rw [Complex.norm_cpow_of_ne_zero hz, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one]
  rcases le_total e 0 with he | he
  · exact (Real.rpow_le_rpow_of_nonpos ha hlo he).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow (ha.le.trans hlo) hhi he).trans (le_max_right _ _)

private lemma norm_exp_mul_dunklKernel_le {ν : ℝ} (hν : -1 / 2 < ν) {w : ℂ}
    {wmin M_re wmax x y : ℝ} (hwmin : wmin ≤ w.re) (hwmax : w.re ≤ M_re) (hwpos : 0 < w.re)
    (hwn : ‖w‖ ≤ wmax) :
    ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ * ‖dunklKernel ν (w * ((x * y : ℝ) : ℂ))‖ ≤
      (1 + wmax * |x| / (2 * ν + 1)) * Real.exp (M_re / 2 * x ^ 2) * (1 + |y|) *
        Real.exp (-(wmin / 4) * y ^ 2) := by
  have h2ν : 0 < 2 * ν + 1 := by linarith
  have hwmax0 : 0 ≤ wmax := (norm_nonneg w).trans hwn
  have hBw : 0 ≤ wmax * |x| / (2 * ν + 1) := by positivity
  have hE_le : ‖dunklKernel ν (w * ((x * y : ℝ) : ℂ))‖ ≤
      (1 + wmax * |x| / (2 * ν + 1)) * (1 + |y|) * Real.exp |(w * ((x * y : ℝ) : ℂ)).re| := by
    refine (norm_dunklKernel_le hν _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h1 : ‖w‖ * (|x| * |y|) / (2 * ν + 1) ≤ wmax * |x| / (2 * ν + 1) * |y| := by
      rw [← mul_assoc, mul_div_right_comm]; gcongr
    nlinarith [abs_nonneg y, hBw]
  have hexp_q := exp_quad_norm_le hwmin hwmax hwpos (x := x) (y := y)
  calc _ ≤ ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
        ((1 + wmax * |x| / (2 * ν + 1)) * (1 + |y|) * Real.exp |(w * ((x * y : ℝ) : ℂ)).re|) := by
        gcongr
    _ = (1 + wmax * |x| / (2 * ν + 1)) * (1 + |y|) *
        (‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
          Real.exp |(w * ((x * y : ℝ) : ℂ)).re|) := by ring
    _ ≤ (1 + wmax * |x| / (2 * ν + 1)) * (1 + |y|) *
        (Real.exp (M_re / 2 * x ^ 2) * Real.exp (-(wmin / 4) * y ^ 2)) := by gcongr
    _ = _ := by ring

private lemma norm_exp_mul_deriv_dunklKernel_le {ν Cd : ℝ} (hCd : 0 ≤ Cd)
    (hd_le : ∀ z : ℂ, ‖deriv (dunklKernel ν) z‖ ≤ Cd * (1 + ‖z‖) * Real.exp |z.re|)
    {w : ℂ} {wmin M_re wmax x y : ℝ} (hwmin : wmin ≤ w.re) (hwmax : w.re ≤ M_re)
    (hwpos : 0 < w.re) (hwn : ‖w‖ ≤ wmax) :
    ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
        ‖deriv (dunklKernel ν) (w * ((x * y : ℝ) : ℂ))‖ ≤
      Cd * (1 + wmax * |x|) * Real.exp (M_re / 2 * x ^ 2) * (1 + |y|) *
        Real.exp (-(wmin / 4) * y ^ 2) := by
  have hwmax0 : 0 ≤ wmax := (norm_nonneg w).trans hwn
  have hn : 1 + ‖w * ((x * y : ℝ) : ℂ)‖ ≤ (1 + wmax * |x|) * (1 + |y|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h1 : ‖w‖ * |x| * |y| ≤ wmax * |x| * |y| := by gcongr
    have h2 : 0 ≤ wmax * |x| := by positivity
    nlinarith [abs_nonneg y]
  have hexp_q := exp_quad_norm_le hwmin hwmax hwpos (x := x) (y := y)
  calc _ ≤ ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
        (Cd * ((1 + wmax * |x|) * (1 + |y|)) * Real.exp |(w * ((x * y : ℝ) : ℂ)).re|) := by
        gcongr; exact (hd_le _).trans (by gcongr)
    _ = Cd * (1 + wmax * |x|) * (1 + |y|) *
        (‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
          Real.exp |(w * ((x * y : ℝ) : ℂ)).re|) := by ring
    _ ≤ Cd * (1 + wmax * |x|) * (1 + |y|) *
        (Real.exp (M_re / 2 * x ^ 2) * Real.exp (-(wmin / 4) * y ^ 2)) := by gcongr
    _ = _ := by ring

private lemma norm_dunklFreeKernelDeriv_le_of_bounds {ν ħ t x : ℝ} (hν : -1 / 2 < ν)
    (ht : 0 < ħ * t) {m : ℂ} {y P0 P1 K1 K2 c : ℝ} (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hp0 : ‖(m / (Complex.I * ((ħ * t : ℝ) : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ ≤ P0)
    (hp1 : ‖(m / (Complex.I * ((ħ * t : ℝ) : ℂ))) ^ (((ν + 1 / 2 : ℝ) : ℂ) - 1)‖ ≤ P1)
    (hEK : ‖Complex.exp (-(m / (Complex.I * ((ħ * t : ℝ) : ℂ))) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
        ‖dunklKernel ν ((m / (Complex.I * ((ħ * t : ℝ) : ℂ))) * ((x * y : ℝ) : ℂ))‖ ≤
        K1 * (1 + |y|) * Real.exp (-c * y ^ 2))
    (hEd : ‖Complex.exp (-(m / (Complex.I * ((ħ * t : ℝ) : ℂ))) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
        ‖deriv (dunklKernel ν) ((m / (Complex.I * ((ħ * t : ℝ) : ℂ))) * ((x * y : ℝ) : ℂ))‖ ≤
        K2 * (1 + |y|) * Real.exp (-c * y ^ 2)) :
    ‖dunklFreeKernelDeriv ν ħ t x m y‖ ≤
      (dunklNormConst ν)⁻¹ *
        (|ν + 1 / 2| * P1 / (ħ * t) * K1 + P0 * (x ^ 2 + 1) / (2 * (ħ * t)) * K1 +
          P0 * (|x| / (ħ * t)) * K2) * (1 + |y|) ^ 3 * Real.exp (-c * y ^ 2) := by
  set w : ℂ := m / (Complex.I * ((ħ * t : ℝ) : ℂ))
  set w' : ℂ := (Complex.I * ((ħ * t : ℝ) : ℂ))⁻¹
  have hw' : ‖w'‖ = (ħ * t)⁻¹ := by
    dsimp [w']; rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
  have hy2 : y ^ 2 ≤ (1 + |y|) ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
  have h12 : 1 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
  have hxy_le : x ^ 2 + y ^ 2 ≤ (x ^ 2 + 1) * (1 + |y|) ^ 2 := by nlinarith [sq_nonneg x]
  have h1y3 : 1 + |y| ≤ (1 + |y|) ^ 3 := by nlinarith [abs_nonneg y, sq_nonneg (1 + |y|)]
  have hy13 : |y| * (1 + |y|) ≤ (1 + |y|) ^ 3 := by nlinarith [abs_nonneg y]
  have ht1 : ‖((((ν + 1 / 2 : ℝ) : ℂ) * w ^ (((ν + 1 / 2 : ℝ) : ℂ) - 1) * w') *
        Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2) *
        dunklKernel ν (w * ((x * y : ℝ) : ℂ)))‖ ≤
      |ν + 1 / 2| * P1 / (ħ * t) * K1 * (1 + |y|) ^ 3 * Real.exp (-c * y ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hw']
    calc _ = (|ν + 1 / 2| * ‖w ^ (((ν + 1 / 2 : ℝ) : ℂ) - 1)‖ * (ħ * t)⁻¹) *
          (‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
            ‖dunklKernel ν (w * ((x * y : ℝ) : ℂ))‖) := by ring
      _ ≤ (|ν + 1 / 2| * P1 * (ħ * t)⁻¹) * (K1 * (1 + |y|) * Real.exp (-c * y ^ 2)) := by gcongr
      _ = |ν + 1 / 2| * P1 / (ħ * t) * K1 * (1 + |y|) * Real.exp (-c * y ^ 2) := by ring
      _ ≤ _ := by gcongr
  have ht2 : ‖(w ^ ((ν + 1 / 2 : ℝ) : ℂ) *
        (-w' * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2 *
          Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)) *
        dunklKernel ν (w * ((x * y : ℝ) : ℂ)))‖ ≤
      P0 * (x ^ 2 + 1) / (2 * (ħ * t)) * K1 * (1 + |y|) ^ 3 * Real.exp (-c * y ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul, norm_neg, hw', Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg (by positivity)]
    calc _ = (‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ * ((ħ * t)⁻¹ * (x ^ 2 + y ^ 2) / 2)) *
          (‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
            ‖dunklKernel ν (w * ((x * y : ℝ) : ℂ))‖) := by ring
      _ ≤ (P0 * ((ħ * t)⁻¹ * ((x ^ 2 + 1) * (1 + |y|) ^ 2) / 2)) *
          (K1 * (1 + |y|) * Real.exp (-c * y ^ 2)) := by gcongr
      _ = _ := by ring
  have ht3 : ‖(w ^ ((ν + 1 / 2 : ℝ) : ℂ) *
        Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2) *
        (w' * ((x * y : ℝ) : ℂ) * deriv (dunklKernel ν) (w * ((x * y : ℝ) : ℂ))))‖ ≤
      P0 * (|x| / (ħ * t)) * K2 * (1 + |y|) ^ 3 * Real.exp (-c * y ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hw', Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc _ = (‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ * ((ħ * t)⁻¹ * |x|)) * |y| *
          (‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
            ‖deriv (dunklKernel ν) (w * ((x * y : ℝ) : ℂ))‖) := by ring
      _ ≤ (P0 * ((ħ * t)⁻¹ * |x|)) * |y| * (K2 * (1 + |y|) * Real.exp (-c * y ^ 2)) := by gcongr
      _ = P0 * (|x| / (ħ * t)) * K2 * (|y| * (1 + |y|)) * Real.exp (-c * y ^ 2) := by ring
      _ ≤ _ := by gcongr
  unfold dunklFreeKernelDeriv
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (dunklNormConst_pos hν).le]
  have hKnc : 0 ≤ (dunklNormConst ν)⁻¹ := inv_nonneg.mpr (dunklNormConst_pos hν).le
  refine (mul_le_mul_of_nonneg_left
    (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add ht1 ht2) ht3)) hKnc).trans_eq (by ring)

private lemma dunklFreeKernel_hasDerivAt_and_bound {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ}
    (ht : 0 < ħ * t) {m₀ : ℂ} (hm₀ : 0 < m₀.im) (x : ℝ) :
    ∃ (C : ℝ) (dK : ℂ → ℝ → ℂ), 0 ≤ C ∧
      (∀ m ∈ Metric.ball m₀ (m₀.im / 2), ∀ y : ℝ,
        HasDerivAt (fun w : ℂ ↦ dunklFreeKernel ν ħ t w x y) (dK m y) m ∧
        ‖dunklFreeKernel ν ħ t m x y‖ ≤
          C * (1 + |y|) * Real.exp (-(m₀.im / (8 * (ħ * t))) * y ^ 2) ∧
        ‖dK m y‖ ≤ C * (1 + |y|) ^ 3 * Real.exp (-(m₀.im / (8 * (ħ * t))) * y ^ 2) ∧
        Continuous (dK m)) := by
  obtain ⟨Cd, hCd, hd_le⟩ := norm_deriv_dunklKernel_le hν
  set r : ℝ := m₀.im / 2
  have hr : 0 < r := half_pos hm₀
  have h2ν : 0 < 2 * ν + 1 := by linarith
  set wmin : ℝ := r / (ħ * t)
  set wmax : ℝ := (‖m₀‖ + r) / (ħ * t)
  set M_re : ℝ := 3 * r / (ħ * t)
  have hwmin : 0 < wmin := by positivity
  set P0 : ℝ := max (wmin ^ (ν + 1 / 2)) (wmax ^ (ν + 1 / 2))
  set P1 : ℝ := max (wmin ^ (ν - 1 / 2)) (wmax ^ (ν - 1 / 2))
  have hP0 : 0 ≤ P0 := le_max_of_le_left (by positivity)
  have hP1 : 0 ≤ P1 := le_max_of_le_left (by positivity)
  set K1 : ℝ := (1 + wmax * |x| / (2 * ν + 1)) * Real.exp (M_re / 2 * x ^ 2)
  set K2 : ℝ := Cd * (1 + wmax * |x|) * Real.exp (M_re / 2 * x ^ 2)
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  set C_ker : ℝ := (dunklNormConst ν)⁻¹ * P0 * K1
  set C_der : ℝ := (dunklNormConst ν)⁻¹ *
    (|ν + 1 / 2| * P1 / (ħ * t) * K1 + P0 * (x ^ 2 + 1) / (2 * (ħ * t)) * K1 +
      P0 * (|x| / (ħ * t)) * K2)
  have hKnc : 0 ≤ (dunklNormConst ν)⁻¹ := inv_nonneg.mpr (dunklNormConst_pos hν).le
  refine ⟨max C_ker C_der, dunklFreeKernelDeriv ν ħ t x,
    le_max_of_le_left (by positivity), fun m hm y ↦ ?_⟩
  have hball_im : r ≤ m.im ∧ m.im ≤ 3 * r := by
    have hdist := (Complex.abs_im_le_norm (m - m₀)).trans_lt (mem_ball_iff_norm.mp hm)
    rw [Complex.sub_im] at hdist
    dsimp [r] at hdist ⊢; constructor <;> linarith [(abs_lt.mp hdist).1, (abs_lt.mp hdist).2]
  have hm_im : 0 < m.im := hr.trans_le hball_im.1
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm_im
  have hball_norm : r ≤ ‖m‖ ∧ ‖m‖ ≤ ‖m₀‖ + r := by
    refine ⟨hball_im.1.trans ((le_abs_self m.im).trans (Complex.abs_im_le_norm m)), ?_⟩
    have h1 : ‖m‖ = ‖(m - m₀) + m₀‖ := by ring_nf
    rw [h1]; exact (norm_add_le _ _).trans (by linarith [mem_ball_iff_norm.mp hm])
  set w : ℂ := m / (Complex.I * ((ħ * t : ℝ) : ℂ))
  have hw_re : wmin ≤ w.re ∧ w.re ≤ M_re := by
    dsimp [w, wmin, M_re]; rw [div_I_mul_re ht m]
    exact ⟨by gcongr; exact hball_im.1, by gcongr; exact hball_im.2⟩
  have hw_re_pos : 0 < w.re := hwmin.trans_le hw_re.1
  have hw_norm : wmin ≤ ‖w‖ ∧ ‖w‖ ≤ wmax := by
    have hwn : ‖w‖ = ‖m‖ / (ħ * t) := by
      dsimp [w]; rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
    rw [hwn]; dsimp [wmin, wmax]
    exact ⟨by gcongr; exact hball_norm.1, by gcongr; exact hball_norm.2⟩
  have hc_eq : wmin / 4 = m₀.im / (8 * (ħ * t)) := by dsimp [wmin, r]; ring
  have hwp0 : ‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ ≤ P0 :=
    norm_cpow_ofReal_le_max hwmin hw_norm.1 hw_norm.2 (ν + 1 / 2)
  have hwp1 : ‖w ^ (((ν + 1 / 2 : ℝ) : ℂ) - 1)‖ ≤ P1 := by
    rw [show (((ν + 1 / 2 : ℝ) : ℂ) - 1) = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact norm_cpow_ofReal_le_max hwmin hw_norm.1 hw_norm.2 (ν - 1 / 2)
  have hEK : ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
      ‖dunklKernel ν (w * ((x * y : ℝ) : ℂ))‖ ≤
      K1 * (1 + |y|) * Real.exp (-(m₀.im / (8 * (ħ * t))) * y ^ 2) := by
    simpa only [hc_eq] using norm_exp_mul_dunklKernel_le hν hw_re.1 hw_re.2 hw_re_pos hw_norm.2
  have hEd : ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
      ‖deriv (dunklKernel ν) (w * ((x * y : ℝ) : ℂ))‖ ≤
      K2 * (1 + |y|) * Real.exp (-(m₀.im / (8 * (ħ * t))) * y ^ 2) := by
    simpa only [hc_eq] using
      norm_exp_mul_deriv_dunklKernel_le hCd hd_le hw_re.1 hw_re.2 hw_re_pos hw_norm.2
  have hker_bd : ‖dunklFreeKernel ν ħ t m x y‖ ≤
      max C_ker C_der * (1 + |y|) * Real.exp (-(m₀.im / (8 * (ħ * t))) * y ^ 2) := by
    rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hm0⟩ h,
      show m / (Complex.I * ((ħ * t : ℝ) : ℂ)) = w from rfl,
      show -m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ)) =
        -w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2 by dsimp [w]; ring,
      show m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)) =
        w * ((x * y : ℝ) : ℂ) by dsimp [w]; ring,
      norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (dunklNormConst_pos hν).le, mul_assoc ((dunklNormConst ν)⁻¹ * _)]
    calc (dunklNormConst ν)⁻¹ * ‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ *
          (‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
            ‖dunklKernel ν (w * ((x * y : ℝ) : ℂ))‖)
        ≤ (dunklNormConst ν)⁻¹ * P0 *
            (K1 * (1 + |y|) * Real.exp (-(m₀.im / (8 * (ħ * t))) * y ^ 2)) := by gcongr
      _ = C_ker * (1 + |y|) * Real.exp (-(m₀.im / (8 * (ħ * t))) * y ^ 2) := by
          dsimp [C_ker]; ring
      _ ≤ max C_ker C_der * (1 + |y|) * Real.exp (-(m₀.im / (8 * (ħ * t))) * y ^ 2) := by
          gcongr; exact le_max_left _ _
  have hd_bd : ‖dunklFreeKernelDeriv ν ħ t x m y‖ ≤
      max C_ker C_der * (1 + |y|) ^ 3 * Real.exp (-(m₀.im / (8 * (ħ * t))) * y ^ 2) := by
    refine (norm_dunklFreeKernelDeriv_le_of_bounds hν ht hP0 hP1 hK1 hK2 hwp0 hwp1 hEK hEd).trans ?_
    gcongr; exact le_max_right _ _
  exact ⟨hasDerivAt_dunklFreeKernel hν ht hm_im x y, hker_bd, hd_bd,
    continuous_dunklFreeKernelDeriv hν ħ t x m⟩

private lemma continuous_dunklFreeKernel {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ} (ht : 0 < ħ * t)
    {m : ℂ} (hm : m ≠ 0) (x : ℝ) :
    Continuous (fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y) := by
  have hE : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν).continuous
  have heq : (fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y) = fun y : ℝ ↦
      ((dunklNormConst ν)⁻¹ : ℂ) *
        (m / (Complex.I * ((ħ * t : ℝ) : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
        Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ))) *
        dunklKernel ν (m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ))) := by
    ext y; rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hm⟩ h]
  rw [heq]; fun_prop

/-- Integrability of `y ↦ dunklFreeKernel ν ħ t m x y` with respect to `dunklMeasure ν`
for `-1 / 2 < ν`, `0 < ħ * t`, and `0 < m.im`. -/
theorem integrable_dunklFreeKernel {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ} (ht : 0 < ħ * t)
    {m : ℂ} (hm : 0 < m.im) (x : ℝ) :
    Integrable (fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y) (dunklMeasure ν) := by
  obtain ⟨C, _, _, h⟩ := dunklFreeKernel_hasDerivAt_and_bound hν ht hm x
  have hm0 : m ≠ 0 := fun e ↦ by simp [e] at hm
  refine (integrable_poly_mul_exp_dunklMeasure hν (by positivity : 0 < m.im / (8 * (ħ * t)))
    1).const_mul C |>.mono' (continuous_dunklFreeKernel hν ht hm0 x).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
  simpa [pow_one, mul_assoc] using (h m (Metric.mem_ball_self (half_pos hm)) y).2.1

private lemma integrable_dunklFreeKernel_mul {ν : ℝ} (hν : -1 / 2 < ν) {ħ t₁ t₂ : ℝ}
    (ht₁ : 0 < ħ * t₁) (ht₂ : 0 < ħ * t₂) {m : ℂ} (hm : 0 < m.im) (x y : ℝ) :
    Integrable (fun z : ℝ ↦ dunklFreeKernel ν ħ t₂ m x z * dunklFreeKernel ν ħ t₁ m z y)
      (dunklMeasure ν) := by
  obtain ⟨C₂, _, _, h₂⟩ := dunklFreeKernel_hasDerivAt_and_bound hν ht₂ hm x
  obtain ⟨C₁, _, _, h₁⟩ := dunklFreeKernel_hasDerivAt_and_bound hν ht₁ hm y
  have hm0 : m ≠ 0 := fun e ↦ by simp [e] at hm
  have hc1 : Continuous (fun z ↦ dunklFreeKernel ν ħ t₁ m z y) := by
    simp_rw [dunklFreeKernel_comm ν ħ t₁ m _ y]; exact continuous_dunklFreeKernel hν ht₁ hm0 y
  let c : ℝ := m.im / (8 * (ħ * t₂)) + m.im / (8 * (ħ * t₁))
  have hc_pos : 0 < c := add_pos (div_pos hm (by positivity)) (div_pos hm (by positivity))
  refine (integrable_poly_mul_exp_dunklMeasure hν hc_pos 2).const_mul (C₂ * C₁) |>.mono'
    ((continuous_dunklFreeKernel hν ht₂ hm0 x).mul hc1).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hb₂ := (h₂ m (Metric.mem_ball_self (half_pos hm)) z).2.1
  have hb₁ := (h₁ m (Metric.mem_ball_self (half_pos hm)) z).2.1
  rw [dunklFreeKernel_comm ν ħ t₁ m y z] at hb₁; rw [norm_mul]
  calc ‖dunklFreeKernel ν ħ t₂ m x z‖ * ‖dunklFreeKernel ν ħ t₁ m z y‖
      ≤ (C₂ * (1 + |z|) * Real.exp (-(m.im / (8 * (ħ * t₂))) * z ^ 2)) *
          (C₁ * (1 + |z|) * Real.exp (-(m.im / (8 * (ħ * t₁))) * z ^ 2)) :=
        mul_le_mul hb₂ hb₁ (norm_nonneg _) (by positivity)
    _ = C₂ * C₁ * ((1 + |z|) ^ 2 * Real.exp (-c * z ^ 2)) := by
        have : Real.exp (-(m.im / (8 * (ħ * t₂))) * z ^ 2) *
            Real.exp (-(m.im / (8 * (ħ * t₁))) * z ^ 2) = Real.exp (-c * z ^ 2) := by
          rw [← Real.exp_add]; dsimp [c]; ring_nf
        linear_combination C₂ * C₁ * (1 + |z|) ^ 2 * this

private lemma analyticOnNhd_integral_dunklFreeKernel {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ}
    (ht : 0 < ħ * t) (x : ℝ) :
    AnalyticOnNhd ℂ (fun m : ℂ ↦ ∫ y : ℝ, dunklFreeKernel ν ħ t m x y ∂(dunklMeasure ν))
      {m : ℂ | 0 < m.im} := by
  have hU_open : IsOpen {m : ℂ | 0 < m.im} := isOpen_lt continuous_const Complex.continuous_im
  refine DifferentiableOn.analyticOnNhd (fun m₀ (hm₀ : 0 < m₀.im) ↦ ?_) hU_open
  obtain ⟨C, _, _, hbd⟩ := dunklFreeKernel_hasDerivAt_and_bound hν ht hm₀ x
  have h_meas : ∀ᶠ m in 𝓝 m₀,
      AEStronglyMeasurable (fun y ↦ dunklFreeKernel ν ħ t m x y) (dunklMeasure ν) := by
    filter_upwards [(hU_open.mem_nhds hm₀)] with m (hm : 0 < m.im)
    exact (integrable_dunklFreeKernel hν ht hm x).1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds m₀ (half_pos hm₀)) h_meas (integrable_dunklFreeKernel hν ht hm₀ x)
    (hbd m₀ (Metric.mem_ball_self (half_pos hm₀)) 0).2.2.2.aestronglyMeasurable
    (ae_of_all _ fun y m hm ↦ by simpa [mul_assoc] using (hbd m hm y).2.2.1)
    (by simpa [mul_assoc] using (integrable_poly_mul_exp_dunklMeasure hν
      (by positivity : 0 < m₀.im / (8 * (ħ * t))) 3).const_mul C)
    (ae_of_all _ fun y m hm ↦ (hbd m hm y).1)).2.differentiableAt.differentiableWithinAt

private lemma eqOn_im_gt_of_I_mul {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {m : ℂ | 0 < m.im})
    (hg : AnalyticOnNhd ℂ g {m : ℂ | 0 < m.im})
    (hI : ∀ s : ℝ, 0 < s → f (Complex.I * (s : ℂ)) = g (Complex.I * (s : ℂ))) :
    Set.EqOn f g {m : ℂ | 0 < m.im} := by
  have hfreq : ∃ᶠ m in 𝓝[≠] Complex.I, f m = g m := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨U₀, hU₀_open, hIU₀, hsub⟩ := mem_nhdsWithin.mp hs
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₀_open Complex.I hIU₀
    let ε : ℝ := min (1 / 2) (r / 2)
    have hε : 0 < ε := lt_min (by norm_num) (half_pos hr)
    refine ⟨Complex.I * ((1 + ε : ℝ) : ℂ), hsub ⟨hball ?_, fun h ↦ ?_⟩, hI (1 + ε) (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show Complex.I * ((1 + ε : ℝ) : ℂ) - Complex.I = Complex.I * (ε : ℂ) by push_cast; ring,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      linarith [min_le_right (1 / 2) (r / 2)]
    · have him := congrArg Complex.im h; simp at him; linarith
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_im_gt 0).isPreconnected
    (by simp : (Complex.I : ℂ) ∈ {m : ℂ | 0 < m.im}) hfreq

private lemma dunklFreeKernel_I_mul_ofReal {ν : ℝ} (hν : -1 / 2 < ν) {ħ t s : ℝ} (ht : 0 < ħ * t)
    (hs : 0 < s) (x y : ℝ) :
    dunklFreeKernel ν ħ t (Complex.I * (s : ℂ)) x y =
      ((besselTransitionDensity (ν - 1 / 2) (ħ * t / s) x y +
        x * y * besselTransitionDensity (ν + 1 / 2) (ħ * t / s) x y : ℝ) : ℂ) := by
  set τ : ℝ := ħ * t / s
  have hτ : 0 < τ := div_pos ht hs
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hm0 : Complex.I * (s : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hsC
  have hhtC : ((ħ * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hw_eq : Complex.I * (s : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)) = ((τ⁻¹ : ℝ) : ℂ) := by
    dsimp [τ]; push_cast; field_simp [Complex.I_ne_zero, hsC, hhtC]
  have hpow : (((τ⁻¹ : ℝ) : ℂ)) ^ ((ν + 1 / 2 : ℝ) : ℂ) = (((2 * τ) ^ (-(ν + 1 / 2)) *
      (2 : ℝ) ^ (ν + 1 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow (inv_nonneg.mpr hτ.le)]
    exact_mod_cast (by
      rw [Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le, Real.mul_rpow two_pos.le hτ.le,
        Real.rpow_neg two_pos.le, Real.rpow_neg hτ.le, mul_right_comm,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne', one_mul] :
      τ⁻¹ ^ (ν + 1 / 2) = (2 * τ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2))
  have hexp_arg : -(Complex.I * (s : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) /
      (2 * Complex.I * ((ħ * t : ℝ) : ℂ)) = ((-(x ^ 2 + y ^ 2) / (2 * τ) : ℝ) : ℂ) := by
    dsimp [τ]; push_cast; field_simp [Complex.I_ne_zero, hsC, hhtC]
  have hz_arg : Complex.I * (s : ℂ) * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)) =
      ((x * y / τ : ℝ) : ℂ) := by
    dsimp [τ]; push_cast; field_simp [Complex.I_ne_zero, hsC, hhtC]
  have hz_sq : (((x * y / τ : ℝ) : ℂ) ^ 2 / 4) = (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hF1 : (Complex.regularizedHGFun 0 {((ν + 1 / 2 : ℝ) : ℂ)}
      (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ)) =
      (((Complex.regularizedHGFun 0 {((ν - 1 / 2 + 1 : ℝ) : ℂ)}
        (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact
      Complex.regularizedHGFun_zero_singleton_ofReal_im _ _)
  have hF3 : (Complex.regularizedHGFun 0 {((ν + 3 / 2 : ℝ) : ℂ)}
      (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ)) =
      (((Complex.regularizedHGFun 0 {((ν + 1 / 2 + 1 : ℝ) : ℂ)}
        (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    rw [show ν + 1 / 2 + 1 = ν + 3 / 2 by ring]
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact
      Complex.regularizedHGFun_zero_singleton_ofReal_im _ _)
  rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hm0⟩ h,
    hw_eq, hpow, hexp_arg, hz_arg, dunklKernel_eq_regularizedHGFun hν, hz_sq,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 3 / 2 = ((ν + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, hF1, hF3, ← Complex.ofReal_exp]
  have h2v : (2 : ℝ) ^ (ν + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hc1 : (dunklNormConst ν)⁻¹ * ((2 * τ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) *
      Real.Gamma (ν + 1 / 2) = (2 * τ) ^ (-(ν - 1 / 2 + 1)) := by
    calc _ = ((dunklNormConst ν)⁻¹ * Real.Gamma (ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2) *
          (2 * τ) ^ (-(ν + 1 / 2)) := by ring
      _ = _ := by
          rw [dunklNormConst_inv_mul_Gamma hν, Real.rpow_neg two_pos.le,
            inv_mul_cancel₀ h2v, one_mul, show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]
  have hc2 : (dunklNormConst ν)⁻¹ * ((2 * τ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) *
      (x * y / τ / (2 * ν + 1)) * Real.Gamma (ν + 3 / 2) =
      x * y * (2 * τ) ^ (-(ν + 1 / 2 + 1)) := by
    have h2τp : (2 * τ) ^ (-(ν + 1 / 2)) * (2 * τ)⁻¹ = (2 * τ) ^ (-(ν + 1 / 2 + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; ring
    calc _ = ((dunklNormConst ν)⁻¹ * Real.Gamma (ν + 3 / 2) / (2 * ν + 1)) *
          (2 : ℝ) ^ (ν + 1 / 2) * (2 * τ) ^ (-(ν + 1 / 2)) * (x * y / τ) := by ring
      _ = (2 : ℝ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2) *
          (x * y * ((2 * τ) ^ (-(ν + 1 / 2)) * (2 * τ)⁻¹)) := by
          rw [dunklNormConst_inv_mul_Gamma_three_halves hν]; ring
      _ = _ := by rw [Real.rpow_neg two_pos.le, inv_mul_cancel₀ h2v, one_mul, h2τp]
  rw [besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h,
    besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
  exact_mod_cast (by
    set R1 := (Complex.regularizedHGFun 0 {((ν - 1 / 2 + 1 : ℝ) : ℂ)}
      (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ)).re
    set R3 := (Complex.regularizedHGFun 0 {((ν + 1 / 2 + 1 : ℝ) : ℂ)}
      (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ)).re
    set E := Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ))
    calc (dunklNormConst ν)⁻¹ * ((2 * τ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) * E *
          (Real.Gamma (ν + 1 / 2) * R1 + x * y / τ / (2 * ν + 1) * Real.Gamma (ν + 3 / 2) * R3)
        = ((dunklNormConst ν)⁻¹ * ((2 * τ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) *
            Real.Gamma (ν + 1 / 2)) * E * R1 +
          ((dunklNormConst ν)⁻¹ * ((2 * τ) ^ (-(ν + 1 / 2)) * (2 : ℝ) ^ (ν + 1 / 2)) *
            (x * y / τ / (2 * ν + 1)) * Real.Gamma (ν + 3 / 2)) * E * R3 := by ring
      _ = _ := by rw [hc1, hc2]; ring)

/-- Exact unit normalization of `dunklFreeKernel` with respect to `dunklMeasure ν` for all
`-1 / 2 < ν`, `0 < ħ * t`, `0 < m.im`, and `x : ℝ`. -/
theorem integral_dunklFreeKernel_eq_one {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ} (ht : 0 < ħ * t)
    {m : ℂ} (hm : 0 < m.im) (x : ℝ) :
    ∫ y : ℝ, dunklFreeKernel ν ħ t m x y ∂(dunklMeasure ν) = 1 := by
  refine eqOn_im_gt_of_I_mul (analyticOnNhd_integral_dunklFreeKernel hν ht x)
    analyticOnNhd_const (fun s hs ↦ ?_) hm
  set τ : ℝ := ħ * t / s
  have hτ : 0 < τ := div_pos ht hs
  let f₁ : ℝ → ℂ := fun y ↦ (besselTransitionDensity (ν - 1 / 2) τ x y : ℂ)
  let f₂ : ℝ → ℂ := fun y ↦ ((x * y * besselTransitionDensity (ν + 1 / 2) τ x y : ℝ) : ℂ)
  have hf_int : Integrable (fun y ↦ f₁ y + f₂ y) (dunklMeasure ν) := by
    refine (integrable_dunklFreeKernel hν ht (m := Complex.I * (s : ℂ)) (by simpa using hs)
      x).congr (ae_of_all _ fun y ↦ ?_)
    dsimp [f₁, f₂]; rw [dunklFreeKernel_I_mul_ofReal hν ht hs x y]; push_cast; rfl
  have hf_neg : Integrable (fun y ↦ f₁ (-y) + f₂ (-y)) (dunklMeasure ν) :=
    (measurePreserving_neg_dunklMeasure ν).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hf_int
  have hf1_even : IsEvenFun f₁ := (isEvenFun_def _).mpr fun y ↦ by
    dsimp [f₁]; rw [besselTransitionDensity_neg_right]
  have hf2_odd : IsOddFun f₂ := (isOddFun_def _).mpr fun y ↦ by
    dsimp [f₂]; rw [besselTransitionDensity_neg_right]; push_cast; ring
  have hf1_int : Integrable f₁ (dunklMeasure ν) := by
    refine ((hf_int.add hf_neg).div_const 2).congr (ae_of_all _ fun y ↦ ?_)
    change ((f₁ y + f₂ y) + (f₁ (-y) + f₂ (-y))) / 2 = f₁ y
    rw [(isEvenFun_def _).mp hf1_even y, (isOddFun_def _).mp hf2_odd y]; ring
  have hf2_int : Integrable f₂ (dunklMeasure ν) :=
    (hf_int.sub hf1_int).congr (ae_of_all _ fun y ↦ by rw [Pi.sub_apply]; ring)
  have hcongr : ∫ y : ℝ, dunklFreeKernel ν ħ t (Complex.I * (s : ℂ)) x y ∂(dunklMeasure ν) =
      ∫ y : ℝ, f₁ y + f₂ y ∂(dunklMeasure ν) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp [f₁, f₂]; rw [dunklFreeKernel_I_mul_ofReal hν ht hs x y]; push_cast; rfl)
  rw [hcongr, integral_add hf1_int hf2_int, integral_dunklMeasure_of_isOddFun ν hf2_odd, add_zero,
    integral_dunklMeasure_of_isEvenFun ν hf1_even, integral_besselMeasure1D_eq_setIntegral]
  have hR : ∫ y in Set.Ioi (0 : ℝ), (y ^ (2 * ν)) • f₁ y = (((∫ y in Set.Ioi (0 : ℝ),
      y ^ (2 * ν) * besselTransitionDensity (ν - 1 / 2) τ x y : ℝ) : ℂ)) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [f₁]; push_cast; rfl
  rw [hR, Complex.real_smul]
  have h1 :
      2 * ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * ν) * besselTransitionDensity (ν - 1 / 2) τ x y = 1 := by
    trans ∫ y in Set.Ioi (0 : ℝ), 2 * y ^ (2 * (ν - 1 / 2) + 1) *
        besselTransitionDensity (ν - 1 / 2) τ x y
    · rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        rw [show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]; ring
    · exact integral_mul_besselTransitionDensity (by linarith : -1 < ν - 1 / 2) hτ x
  exact_mod_cast h1

/-- **Chapman–Kolmogorov semigroup identity** (`\eqref{KCrelation}`) for `dunklFreeKernel`:
valid for ALL `-1 / 2 < ν`, `0 < ħ`, `0 < t₁`, `0 < t₂`, `0 < m.im`, and all `x, y : ℝ`. -/
theorem dunklFreeKernel_add {ν : ℝ} (hν : -1 / 2 < ν) {ħ t₁ t₂ : ℝ} (hħ : 0 < ħ)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) {m : ℂ} (hm : 0 < m.im) (x y : ℝ) :
    dunklFreeKernel ν ħ (t₁ + t₂) m x y =
      ∫ z : ℝ, dunklFreeKernel ν ħ t₂ m x z * dunklFreeKernel ν ħ t₁ m z y ∂(dunklMeasure ν) := by
  have hht₁ : 0 < ħ * t₁ := mul_pos hħ ht₁
  have hht₂ : 0 < ħ * t₂ := mul_pos hħ ht₂
  have hht₁₂ : 0 < ħ * (t₁ + t₂) := mul_pos hħ (add_pos ht₁ ht₂)
  have hand_lhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ dunklFreeKernel ν ħ (t₁ + t₂) w x y)
      {w : ℂ | 0 < w.im} := by
    refine DifferentiableOn.analyticOnNhd (fun w₀ (hw₀ : 0 < w₀.im) ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_im)
    exact (hasDerivAt_dunklFreeKernel hν hht₁₂ hw₀ x y).differentiableAt.differentiableWithinAt
  have hand_rhs : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ z : ℝ, dunklFreeKernel ν ħ t₂ w x z *
        dunklFreeKernel ν ħ t₁ w z y ∂(dunklMeasure ν)) {w : ℂ | 0 < w.im} := by
    have hU_open : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    refine DifferentiableOn.analyticOnNhd (fun w₀ (hw₀ : 0 < w₀.im) ↦ ?_) hU_open
    obtain ⟨C₂, dK₂, hC₂, hbd₂⟩ := dunklFreeKernel_hasDerivAt_and_bound hν hht₂ hw₀ x
    obtain ⟨C₁, dK₁, hC₁, hbd₁⟩ := dunklFreeKernel_hasDerivAt_and_bound hν hht₁ hw₀ y
    let dP : ℂ → ℝ → ℂ := fun w z ↦
      dK₂ w z * dunklFreeKernel ν ħ t₁ w z y + dunklFreeKernel ν ħ t₂ w x z * dK₁ w z
    have h_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable
        (fun z ↦ dunklFreeKernel ν ħ t₂ w x z * dunklFreeKernel ν ħ t₁ w z y)
        (dunklMeasure ν) := by
      filter_upwards [hU_open.mem_nhds hw₀] with w (hw : 0 < w.im)
      exact (integrable_dunklFreeKernel_mul hν hht₁ hht₂ hw x y).1
    have hd_meas : AEStronglyMeasurable (dP w₀) (dunklMeasure ν) := by
      have hw₀0 : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀
      have hc1 : Continuous (fun z ↦ dunklFreeKernel ν ħ t₁ w₀ z y) := by
        simp_rw [dunklFreeKernel_comm ν ħ t₁ w₀ _ y]
        exact continuous_dunklFreeKernel hν hht₁ hw₀0 y
      exact (((hbd₂ w₀ (Metric.mem_ball_self (half_pos hw₀)) 0).2.2.2.mul hc1).add
        ((continuous_dunklFreeKernel hν hht₂ hw₀0 x).mul
          (hbd₁ w₀ (Metric.mem_ball_self (half_pos hw₀)) 0).2.2.2)).aestronglyMeasurable
    let c : ℝ := w₀.im / (8 * (ħ * t₂)) + w₀.im / (8 * (ħ * t₁))
    have hc_pos : 0 < c := add_pos (div_pos hw₀ (by positivity)) (div_pos hw₀ (by positivity))
    have h_dom : ∀ᵐ z ∂(dunklMeasure ν), ∀ w ∈ Metric.ball w₀ (w₀.im / 2),
        ‖dP w z‖ ≤ (2 * C₂ * C₁) * ((1 + |z|) ^ 4 * Real.exp (-c * z ^ 2)) := by
      refine ae_of_all _ fun z w hw ↦ ?_
      have hb₂ := hbd₂ w hw z; have hb₁ := hbd₁ w hw z
      have hk1 := hb₁.2.1; rw [dunklFreeKernel_comm ν ħ t₁ w y z] at hk1
      have hexp : Real.exp (-(w₀.im / (8 * (ħ * t₂))) * z ^ 2) *
          Real.exp (-(w₀.im / (8 * (ħ * t₁))) * z ^ 2) = Real.exp (-c * z ^ 2) := by
        rw [← Real.exp_add]; dsimp [c]; ring_nf
      dsimp [dP]
      calc ‖dK₂ w z * dunklFreeKernel ν ħ t₁ w z y + dunklFreeKernel ν ħ t₂ w x z * dK₁ w z‖
          ≤ ‖dK₂ w z‖ * ‖dunklFreeKernel ν ħ t₁ w z y‖ +
              ‖dunklFreeKernel ν ħ t₂ w x z‖ * ‖dK₁ w z‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ (C₂ * (1 + |z|) ^ 3 * Real.exp (-(w₀.im / (8 * (ħ * t₂))) * z ^ 2)) *
              (C₁ * (1 + |z|) * Real.exp (-(w₀.im / (8 * (ħ * t₁))) * z ^ 2)) +
            (C₂ * (1 + |z|) * Real.exp (-(w₀.im / (8 * (ħ * t₂))) * z ^ 2)) *
              (C₁ * (1 + |z|) ^ 3 * Real.exp (-(w₀.im / (8 * (ħ * t₁))) * z ^ 2)) :=
            add_le_add (mul_le_mul hb₂.2.2.1 hk1 (norm_nonneg _) (by positivity))
              (mul_le_mul hb₂.2.1 hb₁.2.2.1 (norm_nonneg _) (by positivity))
        _ = (2 * C₂ * C₁) * ((1 + |z|) ^ 4 * (Real.exp (-(w₀.im / (8 * (ħ * t₂))) * z ^ 2) *
              Real.exp (-(w₀.im / (8 * (ħ * t₁))) * z ^ 2))) := by ring
        _ = _ := by rw [hexp]
    have h_diff : ∀ᵐ z ∂(dunklMeasure ν), ∀ w ∈ Metric.ball w₀ (w₀.im / 2),
        HasDerivAt (fun u ↦ dunklFreeKernel ν ħ t₂ u x z * dunklFreeKernel ν ħ t₁ u z y)
          (dP w z) w := by
      refine ae_of_all _ fun z w hw ↦ ?_
      have hd₂ := (hbd₂ w hw z).1
      have hd₁ : HasDerivAt (fun u ↦ dunklFreeKernel ν ħ t₁ u z y) (dK₁ w z) w := by
        simp_rw [dunklFreeKernel_comm ν ħ t₁ _ z y]; exact (hbd₁ w hw z).1
      exact hd₂.mul hd₁
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds w₀ (half_pos hw₀)) h_meas
      (integrable_dunklFreeKernel_mul hν hht₁ hht₂ hw₀ x y) hd_meas h_dom
      ((integrable_poly_mul_exp_dunklMeasure hν hc_pos 4).const_mul (2 * C₂ * C₁))
      h_diff).2.differentiableAt.differentiableWithinAt
  refine eqOn_im_gt_of_I_mul hand_lhs hand_rhs (fun s hs ↦ ?_) hm
  set τ₁ : ℝ := ħ * t₁ / s; set τ₂ : ℝ := ħ * t₂ / s
  have hτ₁ : 0 < τ₁ := div_pos hht₁ hs; have hτ₂ : 0 < τ₂ := div_pos hht₂ hs
  have hτ₁₂ : τ₁ + τ₂ = ħ * (t₁ + t₂) / s := by dsimp [τ₁, τ₂]; ring
  let A₂ : ℝ → ℝ := fun z ↦ besselTransitionDensity (ν - 1 / 2) τ₂ x z
  let B₂ : ℝ → ℝ := fun z ↦ besselTransitionDensity (ν + 1 / 2) τ₂ x z
  let A₁ : ℝ → ℝ := fun z ↦ besselTransitionDensity (ν - 1 / 2) τ₁ z y
  let B₁ : ℝ → ℝ := fun z ↦ besselTransitionDensity (ν + 1 / 2) τ₁ z y
  let f₁ : ℝ → ℂ := fun z ↦ ((A₂ z * A₁ z : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun z ↦ ((x * y * (z ^ 2 * B₂ z * B₁ z) : ℝ) : ℂ)
  let fo : ℝ → ℂ := fun z ↦ ((x * z * B₂ z * A₁ z + y * z * A₂ z * B₁ z : ℝ) : ℂ)
  let P (a b z : ℝ) : ℂ := dunklFreeKernel ν ħ t₂ (Complex.I * (s : ℂ)) a z *
    dunklFreeKernel ν ħ t₁ (Complex.I * (s : ℂ)) z b
  have hKR (a b z : ℝ) : P a b z =
      (((besselTransitionDensity (ν - 1 / 2) τ₂ a z +
          a * z * besselTransitionDensity (ν + 1 / 2) τ₂ a z) *
        (besselTransitionDensity (ν - 1 / 2) τ₁ z b +
          z * b * besselTransitionDensity (ν + 1 / 2) τ₁ z b) : ℝ) : ℂ) := by
    dsimp [P]; rw [dunklFreeKernel_I_mul_ofReal hν hht₂ hs a z,
      dunklFreeKernel_I_mul_ofReal hν hht₁ hs z b]; push_cast; rfl
  have hI (a b : ℝ) : Integrable (P a b) (dunklMeasure ν) :=
    integrable_dunklFreeKernel_mul hν hht₁ hht₂ (by simpa using hs) a b
  have hf1_int : Integrable f₁ (dunklMeasure ν) := by
    refine (((((hI x y).add (hI (-x) y)).add ((hI x (-y)).add (hI (-x) (-y)))).div_const 4)).congr
      (ae_of_all _ fun z ↦ ?_)
    change (P x y z + P (-x) y z + (P x (-y) z + P (-x) (-y) z)) / 4 = f₁ z
    rw [hKR x y z, hKR (-x) y z, hKR x (-y) z, hKR (-x) (-y) z]
    dsimp [f₁, A₂, B₂, A₁, B₁]; simp only [besselTransitionDensity_neg_left,
      besselTransitionDensity_neg_right]; push_cast; ring
  have hf2_int : Integrable f₂ (dunklMeasure ν) := by
    refine (((((hI x y).sub (hI (-x) y)).sub ((hI x (-y)).sub (hI (-x) (-y)))).div_const 4)).congr
      (ae_of_all _ fun z ↦ ?_)
    change (P x y z - P (-x) y z - (P x (-y) z - P (-x) (-y) z)) / 4 = f₂ z
    rw [hKR x y z, hKR (-x) y z, hKR x (-y) z, hKR (-x) (-y) z]
    dsimp [f₂, A₂, B₂, A₁, B₁]; simp only [besselTransitionDensity_neg_left,
      besselTransitionDensity_neg_right]; push_cast; ring
  have hsplit (z : ℝ) : P x y z = (f₁ z + f₂ z) + fo z := by
    rw [hKR x y z]; dsimp [f₁, f₂, fo, A₂, B₂, A₁, B₁]; push_cast; ring
  have hf1_even : IsEvenFun f₁ := (isEvenFun_def _).mpr fun z ↦ by
    dsimp [f₁, A₂, A₁]; rw [besselTransitionDensity_neg_right, besselTransitionDensity_neg_left]
  have hf2_even : IsEvenFun f₂ := (isEvenFun_def _).mpr fun z ↦ by
    dsimp [f₂, B₂, B₁]
    rw [besselTransitionDensity_neg_right, besselTransitionDensity_neg_left, neg_sq]
  have hfo_odd : IsOddFun fo := (isOddFun_def _).mpr fun z ↦ by
    dsimp [fo, A₂, B₂, A₁, B₁]; simp only [besselTransitionDensity_neg_left,
      besselTransitionDensity_neg_right]; push_cast; ring
  have hfo_int : Integrable fo (dunklMeasure ν) :=
    ((hI x y).sub (hf1_int.add hf2_int)).congr (ae_of_all _ fun z ↦ by
      rw [Pi.sub_apply, Pi.add_apply, hsplit z]; ring)
  have hint_eq : ∫ z : ℝ, P x y z ∂(dunklMeasure ν) =
      ∫ z : ℝ, f₁ z ∂(dunklMeasure ν) + ∫ z : ℝ, f₂ z ∂(dunklMeasure ν) := by
    rw [integral_congr_ae (ae_of_all _ hsplit)]
    have hadd := integral_add (hf1_int.add hf2_int) hfo_int
    dsimp only [Pi.add_apply] at hadd
    rw [hadd, integral_dunklMeasure_of_isOddFun ν hfo_odd, add_zero, integral_add hf1_int hf2_int]
  have hf1_val : ∫ z : ℝ, f₁ z ∂(dunklMeasure ν) =
      (besselTransitionDensity (ν - 1 / 2) (τ₁ + τ₂) x y : ℂ) := by
    rw [integral_dunklMeasure_of_isEvenFun ν hf1_even, integral_besselMeasure1D_eq_setIntegral]
    have hR : ∫ z in Set.Ioi (0 : ℝ), (z ^ (2 * ν)) • f₁ z =
        (((∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) * (A₂ z * A₁ z) : ℝ) : ℂ)) := by
      rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by dsimp [f₁]; push_cast; rfl
    rw [hR, Complex.real_smul,
      besselTransitionDensity_add (by linarith : -1 < ν - 1 / 2) hτ₁ hτ₂ x y]
    exact_mod_cast (by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      dsimp [A₂, A₁]; rw [show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]; ring)
  have hf2_val : ∫ z : ℝ, f₂ z ∂(dunklMeasure ν) =
      ((x * y * besselTransitionDensity (ν + 1 / 2) (τ₁ + τ₂) x y : ℝ) : ℂ) := by
    rw [integral_dunklMeasure_of_isEvenFun ν hf2_even, integral_besselMeasure1D_eq_setIntegral]
    have hR : ∫ z in Set.Ioi (0 : ℝ), (z ^ (2 * ν)) • f₂ z =
        (((∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) * (x * y * (z ^ 2 * B₂ z * B₁ z)) : ℝ) : ℂ)) := by
      rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by dsimp [f₂]; push_cast; rfl
    rw [hR, Complex.real_smul,
      besselTransitionDensity_add (by linarith : -1 < ν + 1 / 2) hτ₁ hτ₂ x y]
    exact_mod_cast (by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      dsimp [B₂, B₁]
      rw [show 2 * (ν + 1 / 2) + 1 = 2 * ν + 2 by ring, Real.rpow_add hz, Real.rpow_two]; ring)
  change ∫ z : ℝ, P x y z ∂(dunklMeasure ν) = _ at hint_eq
  rw [hint_eq, hf1_val, hf2_val, dunklFreeKernel_I_mul_ofReal hν hht₁₂ hs x y, ← hτ₁₂]
  push_cast; rfl

end Papers.arxiv_2312_12895

end
