module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Rosenberg, "A Note on Reproducing
   Kernels for Sobolev Spaces", arXiv:2307.08696, https://arxiv.org/abs/2307.08696. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2307_08696.HalfIntegerBessel
public import Papers.arxiv_2307_08696.SobolevRKHS

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Contour.HungerbuhlerWasem
import TauCeti.Analysis.Contour.JordanLemma
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Winding
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# One-Dimensional Reproducing Kernel and Euclidean Dimension Reduction

Formalization of the one-dimensional reproducing kernel of `H_s(ℝ)` (`s ≥ 1` an integer) and the
isotropic Euclidean dimension-reduction identity expressing the `n`-dimensional Fourier integral
`(2π)^(-n) ∫_{ℝ^n} exp(i ⟪x - y, ξ⟫) (1 + ‖ξ‖²)^(-s) dξ` (`n ≥ 2`, real `s > n / 2`) in terms
of a one-dimensional Fourier integral of order `s - (n - 1) / 2`, a radial Beta integral
`∫_0^∞ (1 + r²)^(-s) r^(n - 2) dr`, and the sphere volume `vol(S^(n - 2))`.

## Main declarations

* `Papers.arxiv_2307_08696.integral_cexp_mul_one_add_sq_pow_contour`: contour-residue evaluation
  of `(1 / (2π)) ∫_ℝ exp(i a ξ) (1 + ξ²)^(-(m + 1)) dξ` for `m : ℕ` and `0 < a` via upper
  half-disc contours, Cauchy's residue theorem, and Jordan's lemma.
* `Papers.arxiv_2307_08696.integral_cos_mul_one_add_sq_pow`: real cosine Fourier evaluation
  `(1 / (2π)) ∫_ℝ cos(a ξ) (1 + ξ²)^(-(m + 1)) dξ` for all `m : ℕ` and `a : ℝ`.
* `Papers.arxiv_2307_08696.reproducingKernel_fin1`,
  `Papers.arxiv_2307_08696.reproducingKernel_fin1_of_ne`,
  `Papers.arxiv_2307_08696.reproducingKernel_fin1_self`, and
  `Papers.arxiv_2307_08696.bessel_remark_integral_eq`: global, off-diagonal, diagonal, and
  Watson-Bessel evaluations of the 1D Sobolev reproducing kernel.
* `Papers.arxiv_2307_08696.exists_specialOrthogonal_mulVec_eq`: existence of a special orthogonal
  matrix `B ∈ SO(n)` aligning the last standard basis vector with a nonzero direction `x - y`.
* `Papers.arxiv_2307_08696.integral_cexp_inner_factorization`,
  `Papers.arxiv_2307_08696.reproducingKernel_eq_factorization`, and
  `Papers.arxiv_2307_08696.integral_Ioi_one_add_sq_rpow_mul_pow`: multi-dimensional Fourier
  factorization into 1D Fourier, radial Beta, and `(n - 1)`-sphere surface-measure factors.

## Source correspondence

* `dxi.tex` (`arXiv:2307.08696v1`, Section 2):
  - Lemma 2.1: `reproducingKernel_fin1_of_ne`, `reproducingKernel_fin1`,
    `reproducingKernel_fin1_self`, and `integral_cexp_mul_one_add_sq_pow_contour`.
  - Remark 2.2: `bessel_remark_integral_eq`.
  - Eq. `(2)`: `exists_specialOrthogonal_mulVec_eq`,
    `integral_cexp_inner_factorization`, `reproducingKernel_eq_factorization`, and
    `integral_Ioi_one_add_sq_rpow_mul_pow`.

## Formalization Notes

None for the results in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Contour
open scoped ComplexConjugate InnerProductSpace Interval Matrix Nat Real Topology

namespace Papers.arxiv_2307_08696

section OneDimContour

private lemma iteratedDeriv_cexp_const_mul (c : ℂ) (j : ℕ) (z : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ Complex.exp (c * w)) z = c ^ j * Complex.exp (c * z) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : (iteratedDeriv j fun w : ℂ ↦ Complex.exp (c * w)) =
        fun w : ℂ ↦ c ^ j * Complex.exp (c * w) := funext ih
    rw [heq]
    have h1 : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    have h2 : HasDerivAt (fun w : ℂ ↦ c ^ j * Complex.exp (c * w))
        (c ^ j * (Complex.exp (c * z) * c)) z :=
      ((Complex.hasDerivAt_exp (c * z)).comp z h1).const_mul (c ^ j)
    rw [h2.deriv]
    ring

private lemma iteratedDeriv_add_const_zpow (w : ℂ) (m k : ℕ) {z : ℂ} (hz : z + w ≠ 0) :
    iteratedDeriv k (fun u : ℂ ↦ (u + w) ^ (-((m + 1 : ℕ) : ℤ))) z =
      (-1 : ℂ) ^ k * (((m + k)! : ℂ) / (m ! : ℂ)) *
        (z + w) ^ (-((m + 1 + k : ℕ) : ℤ)) := by
  induction k generalizing m z with
  | zero =>
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    simp [hm_ne]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : (iteratedDeriv k fun u : ℂ ↦ (u + w) ^ (-((m + 1 : ℕ) : ℤ))) =ᶠ[𝓝 z]
        fun u : ℂ ↦ (-1 : ℂ) ^ k * (((m + k)! : ℂ) / (m ! : ℂ)) *
          (u + w) ^ (-((m + 1 + k : ℕ) : ℤ)) := by
      have hopen : IsOpen {u : ℂ | u + w ≠ 0} :=
        isOpen_ne.preimage (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hz] with u hu
      exact ih m hu
    rw [heq.deriv_eq]
    have hzpow : HasDerivAt
        (fun u : ℂ ↦ (-1 : ℂ) ^ k * (((m + k)! : ℂ) / (m ! : ℂ)) *
          (u + w) ^ (-((m + 1 + k : ℕ) : ℤ)))
        ((-1 : ℂ) ^ k * (((m + k)! : ℂ) / (m ! : ℂ)) *
          (((-((m + 1 + k : ℕ) : ℤ) : ℂ)) * (z + w) ^ (-((m + 1 + k : ℕ) : ℤ) - 1))) z := by
      convert (((hasDerivAt_zpow (-((m + 1 + k : ℕ) : ℤ)) (z + w)
        (Or.inl hz)).comp z ((hasDerivAt_id z).add_const w)).const_mul
        ((-1 : ℂ) ^ k * (((m + k)! : ℂ) / (m ! : ℂ)))) using 1
      · ext u; simp [add_comm]
      · push_cast; ring
    rw [hzpow.deriv]
    have hexp : (-((m + 1 + k : ℕ) : ℤ) : ℤ) - 1 = -((m + 1 + (k + 1) : ℕ) : ℤ) := by
      push_cast; ring
    have hfac : (m + (k + 1))! = (m + 1 + k) * (m + k)! := by
      rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ]
      ring
    rw [hexp, hfac, pow_succ]
    push_cast
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm_ne]

private lemma residue_cexp_mul_one_add_sq_pow_I (m : ℕ) (a : ℝ) :
    residue (fun z : ℂ ↦
        Complex.exp (Complex.I * (a : ℂ) * z) * (1 + z ^ 2) ^ (-((m + 1 : ℕ) : ℤ)))
      Complex.I =
      (-Complex.I : ℂ) * (Real.exp (-a) : ℂ) / ((2 : ℂ) ^ (m + 1) * (m ! : ℂ)) *
        (halfIntegerBesselDesingPoly m a : ℂ) := by
  let g : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * (a : ℂ) * z) * (z + Complex.I) ^ (-((m + 1 : ℕ) : ℤ))
  have hne : (Complex.I + Complex.I : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hg_an : AnalyticAt ℂ g Complex.I := by
    refine AnalyticAt.mul ?_ ?_
    · exact (analyticAt_const.mul analyticAt_id).cexp
    · exact (analyticAt_id.add analyticAt_const).zpow hne
  have hcongr : (fun z : ℂ ↦
      Complex.exp (Complex.I * (a : ℂ) * z) * (1 + z ^ 2) ^ (-((m + 1 : ℕ) : ℤ))) =
      fun z : ℂ ↦ g z / (z - Complex.I) ^ (m + 1) := by
    ext z
    have hsq : (1 + z ^ 2 : ℂ) = (z - Complex.I) * (z + Complex.I) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    have hzpow1 : ((z - Complex.I) * (z + Complex.I)) ^ (-((m + 1 : ℕ) : ℤ)) =
        (z - Complex.I) ^ (-((m + 1 : ℕ) : ℤ)) *
          (z + Complex.I) ^ (-((m + 1 : ℕ) : ℤ)) :=
      mul_zpow (z - Complex.I) (z + Complex.I) (-((m + 1 : ℕ) : ℤ))
    have hzpow2 : (z - Complex.I) ^ (-((m + 1 : ℕ) : ℤ)) = ((z - Complex.I) ^ (m + 1))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    dsimp only [g]
    rw [hsq, hzpow1, hzpow2]
    ring
  rw [hcongr, residue_div_sub_pow_of_analyticAt hg_an m]
  have hf1 : ContDiff ℂ m (fun z : ℂ ↦ Complex.exp (Complex.I * (a : ℂ) * z)) :=
    (analyticOnNhd_const.mul analyticOnNhd_id).cexp.contDiff
  have hf2 : ContDiffAt ℂ m (fun z : ℂ ↦ (z + Complex.I) ^ (-((m + 1 : ℕ) : ℤ))) Complex.I :=
    ((analyticAt_id.add analyticAt_const).zpow hne).contDiffAt
  have hg_eq : g = (fun z : ℂ ↦ Complex.exp (Complex.I * (a : ℂ) * z)) *
      (fun z : ℂ ↦ (z + Complex.I) ^ (-((m + 1 : ℕ) : ℤ))) := rfl
  rw [hg_eq, iteratedDeriv_mul hf1.contDiffAt hf2]
  have hI2 : (Complex.I + Complex.I : ℂ) = 2 * Complex.I := by ring
  have hexpI : Complex.exp (Complex.I * (a : ℂ) * Complex.I) = Complex.exp (-(a : ℂ)) := by
    congr 1
    calc Complex.I * (a : ℂ) * Complex.I
        = (Complex.I * Complex.I) * (a : ℂ) := by ring
      _ = (-1) * (a : ℂ) := by rw [Complex.I_mul_I]
      _ = -(a : ℂ) := by ring
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((m.choose k : ℂ) *
        iteratedDeriv k (fun z : ℂ ↦ Complex.exp (Complex.I * (a : ℂ) * z)) Complex.I *
        iteratedDeriv (m - k) (fun z : ℂ ↦ (z + Complex.I) ^ (-((m + 1 : ℕ) : ℤ))) Complex.I) /
        (m ! : ℂ) =
      (-Complex.I : ℂ) * (Real.exp (-a) : ℂ) / ((2 : ℂ) ^ (m + 1) * (m ! : ℂ)) *
        ((((((m + (m - k))! : ℝ) / (((m - k)! : ℝ) * (k ! : ℝ))) *
          (2 : ℝ)⁻¹ ^ (m - k) * a ^ k : ℝ) : ℂ)) := by
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iteratedDeriv_cexp_const_mul, iteratedDeriv_add_const_zpow Complex.I m (m - k) hne,
      hexpI, hI2]
    have hchoose : (m.choose k : ℂ) = (m ! : ℂ) / ((k ! : ℂ) * ((m - k)! : ℂ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hk_le
      have hcast : (m.choose k : ℂ) * (k ! : ℂ) * ((m - k)! : ℂ) = (m ! : ℂ) := by
        exact_mod_cast hnat
      have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmk_ne : ((m - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      field_simp
      linear_combination hcast
    have h2I : (2 * Complex.I) ^ (-((m + 1 + (m - k) : ℕ) : ℤ)) =
        ((2 : ℂ) ^ (m + 1 + (m - k)))⁻¹ * (Complex.I ^ (m + 1 + (m - k)))⁻¹ := by
      rw [zpow_neg, zpow_natCast, mul_pow, mul_inv]
    have hIpow : Complex.I ^ k * (-1 : ℂ) ^ (m - k) * (Complex.I ^ (m + 1 + (m - k)))⁻¹ =
        (-Complex.I : ℂ) := by
      have hpow_add : Complex.I ^ (m + 1 + (m - k)) =
          Complex.I ^ k * Complex.I * Complex.I ^ (2 * (m - k)) := by
        rw [show m + 1 + (m - k) = k + 1 + 2 * (m - k) by omega, pow_add, pow_add, pow_one]
      have hI2k : Complex.I ^ (2 * (m - k)) = (-1 : ℂ) ^ (m - k) := by
        rw [pow_mul, Complex.I_sq]
      rw [hpow_add, hI2k]
      have hne1 : Complex.I ^ k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      have hne2 : (-1 : ℂ) ^ (m - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne1, hne2, Complex.I_ne_zero]
      rw [Complex.I_sq, neg_neg]
    rw [hchoose, mul_pow, h2I]
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk_ne : ((m - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hIpow_ne : Complex.I ^ (m + 1 + (m - k)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    calc ((m ! : ℂ) / ((k ! : ℂ) * ((m - k)! : ℂ)) *
          (Complex.I ^ k * (a : ℂ) ^ k * Complex.exp (-(a : ℂ))) *
          ((-1 : ℂ) ^ (m - k) * (((m + (m - k))! : ℂ) / (m ! : ℂ)) *
            (((2 : ℂ) ^ (m + 1 + (m - k)))⁻¹ * (Complex.I ^ (m + 1 + (m - k)))⁻¹))) /
          (m ! : ℂ)
        = (Complex.I ^ k * (-1 : ℂ) ^ (m - k) * (Complex.I ^ (m + 1 + (m - k)))⁻¹) *
            Complex.exp (-(a : ℂ)) / ((2 : ℂ) ^ (m + 1) * (m ! : ℂ)) *
            ((((m + (m - k))! : ℂ) / (((m - k)! : ℂ) * (k ! : ℂ))) *
              ((2 : ℂ)⁻¹ ^ (m - k) * (a : ℂ) ^ k)) := by
            rw [pow_add (2 : ℂ) (m + 1) (m - k), mul_inv, ← inv_pow]
            field_simp [hk_ne, hmk_ne, hm_ne, hIpow_ne]
            have hhalf2 : ∀ r : ℕ, ((1 / 2 : ℂ) ^ r) * (2 : ℂ) ^ r = 1 := fun r ↦ by
              rw [← mul_pow]
              norm_num
            rw [mul_assoc _ ((1 / 2 : ℂ) ^ (m + 1)), hhalf2, mul_one,
              mul_assoc _ ((2 : ℂ) ^ (m - k)), mul_comm ((2 : ℂ) ^ (m - k)), hhalf2, mul_one]
      _ = (-Complex.I : ℂ) * (Real.exp (-a) : ℂ) / ((2 : ℂ) ^ (m + 1) * (m ! : ℂ)) *
            ((((((m + (m - k))! : ℝ) / (((m - k)! : ℝ) * (k ! : ℝ))) *
              (2 : ℝ)⁻¹ ^ (m - k) * a ^ k : ℝ) : ℂ)) := by
            rw [hIpow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
            push_cast
            ring
  have hsum_eq :
      (∑ k ∈ Finset.range (m + 1),
        ((((((m + (m - k))! : ℝ) / (((m - k)! : ℝ) * (k ! : ℝ))) *
          (2 : ℝ)⁻¹ ^ (m - k) * a ^ k : ℝ) : ℂ))) =
      (halfIntegerBesselDesingPoly m a : ℂ) := by
    rw [halfIntegerBesselDesingPoly_def, Complex.ofReal_sum]
    rw [← Finset.sum_range_reflect (fun k : ℕ ↦
      ((((((m + k)! : ℝ) / ((k ! : ℝ) * ((m - k)! : ℝ))) *
        (2 : ℝ)⁻¹ ^ k * a ^ (m - k) : ℝ) : ℂ))) (m + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hk_le]
  rw [Finset.sum_div, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_eq]

private lemma integrable_cexp_mul_one_add_sq_pow (m : ℕ) (a : ℝ) :
    Integrable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (a : ℂ) * (ξ : ℂ)) *
        (1 + (ξ : ℂ) ^ 2) ^ (-((m + 1 : ℕ) : ℤ))) := by
  have h1 : Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-1 : ℤ)) := by
    simpa using integrable_inv_one_add_sq
  have hinv_pt : ∀ ξ : ℝ, (1 + (ξ : ℂ) ^ 2) ^ (-((m + 1 : ℕ) : ℤ)) =
      ((1 + (ξ : ℂ) ^ 2) ^ (m + 1))⁻¹ := fun ξ ↦ by
    rw [zpow_neg, zpow_natCast]
  refine h1.mono' ?_ (.of_forall fun ξ ↦ ?_)
  · simp_rw [hinv_pt]
    refine ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul ?_).aestronglyMeasurable
    refine ((continuous_const.add (Complex.continuous_ofReal.pow 2)).pow (m + 1)).inv₀
      fun u ↦ pow_ne_zero _ ?_
    intro hzero
    have hzero' : ((1 + u ^ 2 : ℝ) : ℂ) = 0 := by
      simpa [sq] using hzero
    have hre := Complex.ofReal_eq_zero.mp hzero'
    linarith [sq_nonneg u]
  · have harg : Complex.I * (a : ℂ) * (ξ : ℂ) = ((a * ξ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hre : (1 + (ξ : ℂ) ^ 2) = ((1 + ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul, zpow_neg, zpow_natCast,
      norm_inv, norm_pow, hre, Complex.norm_of_nonneg (by positivity), zpow_neg_one]
    have hge : (1 : ℝ) ≤ 1 + ξ ^ 2 := le_add_of_nonneg_right (sq_nonneg ξ)
    have hpow : (1 + ξ ^ 2 : ℝ) ≤ (1 + ξ ^ 2 : ℝ) ^ (m + 1) :=
      le_self_pow₀ hge (by omega)
    exact inv_anti₀ (by positivity) hpow

/-- **Lemma 2.1 (Contour-Residue Proof)**: for every `m : ℕ` and `0 < a`, contour integration
over the upper half-disc boundary `halfDiscBoundary R` (`R → ∞`), Cauchy's residue theorem at
`z = i`, and Jordan's lemma evaluate `(2π)⁻¹ ∫_ℝ exp(i a ξ) (1 + ξ²)^(-(m + 1)) dξ` to
`exp (-a) / (2^(m + 1) m!) * halfIntegerBesselDesingPoly m a`. -/
theorem integral_cexp_mul_one_add_sq_pow_contour (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (1 / (2 * π : ℂ)) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (a : ℂ) * (ξ : ℂ)) *
          (1 + (ξ : ℂ) ^ 2) ^ (-((m + 1 : ℕ) : ℤ)) =
      ((Real.exp (-a) / (2 ^ (m + 1) * (m ! : ℝ)) *
        halfIntegerBesselDesingPoly m a : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * (a : ℂ) * z) * (1 + z ^ 2) ^ (-((m + 1 : ℕ) : ℤ))
  let Ω : Set ℂ := {z : ℂ | (-1 : ℝ) < z.im}
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy c d hc hd hcd
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      zero_mul, add_zero, add_zero]
    by_cases hc0 : c = 0
    · subst hc0
      rw [zero_add] at hcd
      subst hcd
      simpa using hy
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have h1 : c * (-1 : ℝ) < c * x.im := mul_lt_mul_of_pos_left hx hc_pos
      have h2 : d * (-1 : ℝ) ≤ d * y.im := mul_le_mul_of_nonneg_left hy.le hd
      linarith
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have h0Ω : (0 : ℂ) ∈ Ω := by simp [Ω]
  have hdiff : DifferentiableOn ℂ f (Ω \ (({Complex.I} : Finset ℂ) : Set ℂ)) := by
    intro z hz
    refine AnalyticAt.differentiableWithinAt ?_
    refine ((analyticAt_const.mul analyticAt_id).cexp).mul ?_
    refine (analyticAt_const.add (analyticAt_id.pow 2)).zpow ?_
    intro hzero
    have hsq : (z - Complex.I) * (z + Complex.I) = 0 := by
      calc (z - Complex.I) * (z + Complex.I) = 1 + z ^ 2 := by
            ring_nf; rw [Complex.I_sq]; ring
        _ = 0 := hzero
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact hz.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (sub_eq_zero.mp h1)))
    · have him : z.im = -1 := by
        have := congrArg Complex.im h2
        simp at this
        linarith
      have hgt : (-1 : ℝ) < z.im := hz.1
      linarith
  have hmero : ∀ s ∈ ({Complex.I} : Finset ℂ), s ∈ Ω → MeromorphicAt f s := by
    intro s hs _
    rcases Finset.mem_singleton.mp hs with rfl
    have hcongr : f = fun z : ℂ ↦
        (Complex.exp (Complex.I * (a : ℂ) * z) * (z + Complex.I) ^ (-((m + 1 : ℕ) : ℤ))) /
          (z - Complex.I) ^ (m + 1) := by
      ext z
      have hsq : (1 + z ^ 2 : ℂ) = (z - Complex.I) * (z + Complex.I) := by
        ring_nf; rw [Complex.I_sq]; ring
      have hzpow1 : ((z - Complex.I) * (z + Complex.I)) ^ (-((m + 1 : ℕ) : ℤ)) =
          (z - Complex.I) ^ (-((m + 1 : ℕ) : ℤ)) *
            (z + Complex.I) ^ (-((m + 1 : ℕ) : ℤ)) :=
        mul_zpow (z - Complex.I) (z + Complex.I) (-((m + 1 : ℕ) : ℤ))
      have hzpow2 : (z - Complex.I) ^ (-((m + 1 : ℕ) : ℤ)) =
          ((z - Complex.I) ^ (m + 1))⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      dsimp only [f]
      rw [hsq, hzpow1, hzpow2]
      ring
    rw [hcongr]
    exact (((analyticAt_const.mul analyticAt_id).cexp.mul
      ((analyticAt_id.add analyticAt_const).zpow (by
        intro h; have := congrArg Complex.im h; simp at this))).meromorphicAt.div
      ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt)
  have harc_lim : Tendsto (fun R : ℝ ↦
      ∫ θ in (0 : ℝ)..π, f (circleMap 0 R θ) * deriv (circleMap 0 R) θ) atTop (𝓝 0) := by
    let g : ℂ → ℂ := fun z ↦ (1 + z ^ 2) ^ (-((m + 1 : ℕ) : ℤ))
    have hlim := tendsto_integral_semicircle_exp_mul_nhds_zero (f := g)
      (M := fun R : ℝ ↦ (R ^ 2 - 1)⁻¹) ha
      (eventually_gt_atTop (2 : ℝ) |>.mono fun _ hR ↦ by linarith) ?_ ?_
    · refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with R _
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [f, g]
      rw [smul_eq_mul]
      ring
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with R hR θ _
      have hnormz : ‖circleMap 0 R θ‖ = R := by simp [abs_of_pos (by linarith : 0 < R)]
      have hlow : R ^ 2 - 1 ≤ ‖1 + circleMap 0 R θ ^ 2‖ := by
        have htri : ‖circleMap 0 R θ ^ 2‖ - ‖(-1 : ℂ)‖ ≤
            ‖circleMap 0 R θ ^ 2 - (-1 : ℂ)‖ := norm_sub_norm_le _ _
        have hsub : circleMap 0 R θ ^ 2 - (-1 : ℂ) = 1 + circleMap 0 R θ ^ 2 := by ring
        rw [hsub, norm_pow, norm_neg, norm_one, hnormz] at htri
        exact htri
      have hpos1 : 0 < R ^ 2 - 1 := by nlinarith
      have hge1 : 1 ≤ R ^ 2 - 1 := by nlinarith
      dsimp only [g]
      rw [norm_zpow, zpow_neg, zpow_natCast]
      have hpow : R ^ 2 - 1 ≤ ‖1 + circleMap 0 R θ ^ 2‖ ^ (m + 1) :=
        le_trans (le_self_pow₀ hge1 (by omega))
          (pow_le_pow_left₀ hpos1.le hlow (m + 1))
      exact inv_anti₀ hpos1 hpow
    · have hsq : Tendsto (fun R : ℝ ↦ R ^ 2 - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      exact tendsto_inv_atTop_zero.comp hsq
  have hint_full := integrable_cexp_mul_one_add_sq_pow m a
  have hdiam_lim : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, f (t : ℂ)) atTop
      (𝓝 (∫ t : ℝ, f (t : ℂ))) := by
    have hbot : Tendsto (fun R : ℝ ↦ -R) atTop atBot := tendsto_neg_atTop_atBot
    exact intervalIntegral_tendsto_integral hint_full hbot tendsto_id
  have hconst_R : ∀ R : ℝ, 2 < R →
      (∫ t in (-R)..R, f (t : ℂ)) +
        (∫ θ in (0 : ℝ)..π, f (circleMap 0 R θ) * deriv (circleMap 0 R) θ) =
      2 * (π : ℂ) * Complex.I * residue f Complex.I := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hγ := (isPwC1ImmersionOn_halfDiscBoundary hR0).isPiecewiseC1On
    have hγΩ : ∀ t ∈ uIcc (-R) (R + π), halfDiscBoundary R t ∈ Ω := by
      intro t ht
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have him := im_halfDiscBoundary_nonneg hR0.le ht.2
      rw [Set.mem_ofPred_eq]
      linarith
    have hoff : ∀ t ∈ uIcc (-R) (R + π),
        halfDiscBoundary R t ∉ (({Complex.I} : Finset ℂ) : Set ℂ) := by
      intro t _ hmem
      rw [Finset.mem_coe, Finset.mem_singleton] at hmem
      rcases halfDiscBoundary_im_eq_zero_or_norm_eq hR0.le t with him | hnorm
      · rw [hmem] at him; simp at him
      · rw [hmem] at hnorm; simp at hnorm; linarith
    have hres_thm := classicalResidueTheorem_starConvex (hΩ_conv.starConvex h0Ω) hΩ_open hdiff
      hmero hγ hγΩ ((halfDiscBoundary_left hR0.le).trans (halfDiscBoundary_right R).symm) hoff
    have hwind : windingNumber (halfDiscBoundary R) (-R) (R + π) Complex.I = 1 :=
      windingNumber_halfDiscBoundary_eq_one (by simp) (by simp; linarith)
    rw [Finset.sum_singleton, hwind, one_mul] at hres_thm
    have hint_f : IntervalIntegrable (fun t : ℝ ↦ deriv (halfDiscBoundary R) t •
        f (halfDiscBoundary R t)) volume (-R) (R + π) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ f (halfDiscBoundary R t)) (uIcc (-R) (R + π)) :=
        hdiff.continuousOn.comp (continuous_halfDiscBoundary R).continuousOn
          fun t ht ↦ ⟨hγΩ t ht, hoff t ht⟩
      simpa [smul_eq_mul, mul_comm] using hγ.intervalIntegrable_deriv.continuousOn_mul hcont
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_f.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [Real.pi_pos]⟩))))
      (hint_f.mono_set (uIcc_subset_uIcc
        (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [Real.pi_pos]⟩)) right_mem_uIcc))
    have hdiam_eq : (∫ t in (-R)..R, deriv (halfDiscBoundary R) t • f (halfDiscBoundary R t)) =
        ∫ t in (-R)..R, f (t : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t : ℝ, t ≠ R := ae_iff.mpr (by simp)
      filter_upwards [hne] with t hneR ht
      rw [uIoc_of_le (by linarith)] at ht
      have hlt : t < R := lt_of_le_of_ne ht.2 hneR
      rw [halfDiscBoundary_of_le hlt.le, deriv_halfDiscBoundary_of_lt_radius hlt, smul_eq_mul]
      change deriv Complex.ofRealCLM t * f (t : ℂ) = f (t : ℂ)
      rw [Complex.ofRealCLM.hasDerivAt.deriv]
      simp
    have harc_eq : (∫ t in R..(R + π), deriv (halfDiscBoundary R) t • f (halfDiscBoundary R t)) =
        ∫ θ in (0 : ℝ)..π, f (circleMap 0 R θ) * deriv (circleMap 0 R) θ := by
      have h := integral_halfDiscBoundary_arc f R
      simp only [smul_eq_mul]
      simpa [mul_comm] using h
    rw [← hres_thm, ← hsplit, hdiam_eq, harc_eq]
  have hsum_lim : Tendsto (fun R : ℝ ↦ (∫ t in (-R)..R, f (t : ℂ)) +
      (∫ θ in (0 : ℝ)..π, f (circleMap 0 R θ) * deriv (circleMap 0 R) θ))
      atTop (𝓝 (2 * (π : ℂ) * Complex.I * residue f Complex.I)) :=
    tendsto_const_nhds.congr' (eventually_gt_atTop (2 : ℝ) |>.mono fun R hR ↦ (hconst_R R hR).symm)
  have hint_eq : (∫ t : ℝ, f (t : ℂ)) =
      2 * (π : ℂ) * Complex.I * residue f Complex.I := by
    have h2 := hdiam_lim.add harc_lim
    rw [add_zero] at h2
    exact tendsto_nhds_unique h2 hsum_lim
  rw [hint_eq, residue_cexp_mul_one_add_sq_pow_I]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  push_cast
  calc (1 / (2 * (π : ℂ))) *
        (2 * (π : ℂ) * Complex.I *
          ((-Complex.I : ℂ) * Complex.exp (-(a : ℂ)) / ((2 : ℂ) ^ (m + 1) * (m ! : ℂ)) *
            (halfIntegerBesselDesingPoly m a : ℂ)))
      = (-(Complex.I * Complex.I)) *
          (Complex.exp (-(a : ℂ)) / ((2 : ℂ) ^ (m + 1) * (m ! : ℂ)) *
            (halfIntegerBesselDesingPoly m a : ℂ)) := by
          field_simp [hpi]
    _ = Complex.exp (-(a : ℂ)) / ((2 : ℂ) ^ (m + 1) * (m ! : ℂ)) *
          (halfIntegerBesselDesingPoly m a : ℂ) := by
          rw [Complex.I_mul_I]; ring

end OneDimContour

section OneDimKernel

private lemma rpow_neg_natCast_add_one (x : ℝ) (m : ℕ) :
    (1 + x ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) = (1 + x ^ 2) ^ (-((m + 1 : ℕ) : ℤ)) := by
  rw [← rpow_intCast]
  congr 1
  simp

private lemma doubleFactorial_two_mul_sub_one_eq (m : ℕ) :
    ((2 * m - 1)‼ : ℝ) * (2 ^ m * (m ! : ℝ)) = ((2 * m)! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hfac : (2 * (m + 1))! = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ (2 * m)]
      ring
    rw [hsub, Nat.doubleFactorial_add_one, hfac, Nat.factorial_succ m, pow_succ]
    push_cast
    linear_combination (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ih

/-- Real cosine evaluation of the 1D Fourier integral for all `m : ℕ` and all `a : ℝ`:
`(2π)⁻¹ ∫_ℝ cos(a ξ) (1 + ξ²)^(-(m + 1)) dξ = exp (-|a|) / (2^(m + 1) m!) * P_m(|a|)`. -/
theorem integral_cos_mul_one_add_sq_pow (m : ℕ) (a : ℝ) :
    (2 * π) ^ (-(1 : ℝ)) *
        ∫ ξ : ℝ, Real.cos (a * ξ) * (1 + ξ ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) =
      Real.exp (-|a|) / (2 ^ (m + 1) * (m ! : ℝ)) *
        halfIntegerBesselDesingPoly m |a| := by
  have hint_pos : ∀ b : ℝ, 0 < b →
      (2 * π) ^ (-(1 : ℝ)) *
        ∫ ξ : ℝ, Real.cos (b * ξ) * (1 + ξ ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) =
      Real.exp (-b) / (2 ^ (m + 1) * (m ! : ℝ)) *
        halfIntegerBesselDesingPoly m b := by
    intro b hb
    have hc := integral_cexp_mul_one_add_sq_pow_contour m hb
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re, Complex.mul_re] at hre
    have hc1 : (1 / (2 * (π : ℂ))).re = (2 * π) ^ (-(1 : ℝ)) := by
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      rw [rpow_neg h2pi.le, rpow_one, one_div]
      norm_cast
    have hc2 : (1 / (2 * (π : ℂ))).im = 0 := by norm_cast
    have hint_c := integrable_cexp_mul_one_add_sq_pow m b
    have hint_re : (∫ ξ : ℝ, Complex.exp (Complex.I * (b : ℂ) * (ξ : ℂ)) *
        (1 + (ξ : ℂ) ^ 2) ^ (-((m + 1 : ℕ) : ℤ))).re =
        ∫ ξ : ℝ, Real.cos (b * ξ) * (1 + ξ ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) := by
      change Complex.reCLM (∫ ξ : ℝ, Complex.exp (Complex.I * (b : ℂ) * (ξ : ℂ)) *
        (1 + (ξ : ℂ) ^ 2) ^ (-((m + 1 : ℕ) : ℤ))) = _
      rw [← Complex.reCLM.integral_comp_comm hint_c]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      change (Complex.exp (Complex.I * (b : ℂ) * (ξ : ℂ)) *
        (1 + (ξ : ℂ) ^ 2) ^ (-((m + 1 : ℕ) : ℤ))).re = _
      have h1 : Complex.I * (b : ℂ) * (ξ : ℂ) = ((b * ξ : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_mul]; ring
      have h2 : (1 + (ξ : ℂ) ^ 2) ^ (-((m + 1 : ℕ) : ℤ)) =
          (((1 + ξ ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        rw [rpow_neg_natCast_add_one]
        push_cast
        ring
      rw [h1, h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hc1, hc2, zero_mul, sub_zero, hint_re] at hre
    exact hre
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hcos : (fun ξ : ℝ ↦ Real.cos (a * ξ) * (1 + ξ ^ 2) ^ (-((m + 1 : ℕ) : ℝ))) =
        fun ξ : ℝ ↦ Real.cos ((-a) * ξ) * (1 + ξ ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) := by
      ext ξ
      rw [neg_mul, Real.cos_neg]
    rw [hcos, abs_of_neg ha]
    exact hint_pos (-a) (neg_pos.mpr ha)
  · rw [abs_zero, neg_zero, Real.exp_zero, halfIntegerBesselDesingPoly_at_zero]
    let E1 := EuclideanSpace ℝ (Fin 1)
    let e : ℝ ≃ₗᵢ[ℝ] E1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
    have hmp : MeasurePreserving (e.toHomeomorph.toMeasurableEquiv : ℝ ≃ᵐ E1) volume volume :=
      (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
    have hs1 : (Module.finrank ℝ E1 : ℝ) / 2 < ((m + 1 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin, Nat.cast_one, Nat.cast_add, Nat.cast_one]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hself1 := reproducingKernel_eq_integral_cos hs1 (0 : E1) (0 : E1)
    have hself2 := reproducingKernel_self hs1 (0 : E1)
    rw [hself2, finrank_euclideanSpace_fin, Nat.cast_one] at hself1
    have hint_eq : (∫ ξ : ℝ, Real.cos (0 * ξ) * (1 + ξ ^ 2) ^ (-((m + 1 : ℕ) : ℝ))) =
        ∫ ξ : E1, Real.cos ⟪(0 : E1) - 0, ξ⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) := by
      rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      have hnorm : ‖e ξ‖ = |ξ| := by rw [e.norm_map, Real.norm_eq_abs]
      simp [hnorm]
    rw [hint_eq, ← hself1]
    have hm1_nat : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hgamma_num : Real.Gamma (((m : ℝ) + 1) - 1 / 2) =
        ((2 * m - 1)‼ : ℝ) * √π / 2 ^ m := by
      rw [show ((m : ℝ) + 1) - 1 / 2 = (m : ℝ) + 1 / 2 by ring]
      exact Real.Gamma_nat_add_half m
    have hgamma_den : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := Real.Gamma_nat_eq_factorial m
    have h4pi : (4 * π) ^ ((1 : ℝ) / 2) = 2 * √π := by
      rw [← sqrt_eq_rpow, sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hm1_nat, hgamma_num, hgamma_den, h4pi]
    have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hpi_ne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
    have hfac_eq := doubleFactorial_two_mul_sub_one_eq m
    field_simp [hm_ne, h2m_ne, hpi_ne]
    rw [pow_succ', show ((2 * m - 1)‼ : ℝ) * (m ! : ℝ) * (2 * 2 ^ m) =
        2 * (((2 * m - 1)‼ : ℝ) * (2 ^ m * (m ! : ℝ))) by ring, hfac_eq]
  · rw [abs_of_pos ha]
    exact hint_pos a ha

/-- **Lemma 2.1 (Global 1D formula)**: for every integer Sobolev order `s ≥ 1` (`m = s - 1 : ℕ`)
and all `x, y : EuclideanSpace ℝ (Fin 1)`, the reproducing kernel of `H_s(ℝ)` equals
`exp (-|x 0 - y 0|) / (2^(m + 1) * m!) * halfIntegerBesselDesingPoly m |x 0 - y 0|`. -/
theorem reproducingKernel_fin1 (m : ℕ)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 < ((m + 1 : ℕ) : ℝ)}
    (x y : EuclideanSpace ℝ (Fin 1)) :
    reproducingKernel (EuclideanSpace ℝ (Fin 1)) hs x y =
      Real.exp (-|x 0 - y 0|) / (2 ^ (m + 1) * (m ! : ℝ)) *
        halfIntegerBesselDesingPoly m |x 0 - y 0| := by
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have hmp : MeasurePreserving (e.toHomeomorph.toMeasurableEquiv :
      ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)) volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  rw [reproducingKernel_eq_integral_cos hs x y, finrank_euclideanSpace_fin, Nat.cast_one]
  have hint : (∫ ξ : EuclideanSpace ℝ (Fin 1),
      Real.cos ⟪x - y, ξ⟫_ℝ * (1 + ‖ξ‖ ^ 2) ^ (-((m + 1 : ℕ) : ℝ))) =
      ∫ ξ : ℝ, Real.cos ((x 0 - y 0) * ξ) * (1 + ξ ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hinner : ⟪x - y, (e.toHomeomorph.toMeasurableEquiv ξ)⟫_ℝ = (x 0 - y 0) * ξ := by
      change ⟪x - y, e ξ⟫_ℝ = (x 0 - y 0) * ξ
      let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
      have hrep : (e ξ) 0 = ξ := OrthonormalBasis.singleton_repr ξ 0
      have he_eq : e ξ = ξ • e1 := by
        apply PiLp.ext
        intro i
        rw [Fin.fin_one_eq_zero i]
        change (e ξ) 0 = (ξ • e1) 0
        rw [hrep]
        simp [e1]
      have he1_inner : ⟪x - y, e1⟫_ℝ = x 0 - y 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
        simp [e1]
      rw [he_eq, real_inner_smul_right, he1_inner, mul_comm]
    have hnorm : ‖(e.toHomeomorph.toMeasurableEquiv ξ)‖ = |ξ| := by
      change ‖e ξ‖ = |ξ|
      rw [e.norm_map, Real.norm_eq_abs]
    dsimp only
    rw [hinner, hnorm, sq_abs]
  rw [hint]
  exact integral_cos_mul_one_add_sq_pow m (x 0 - y 0)

/-- **Lemma 2.1 (Off-diagonal 1D formula)**: for `x ≠ y` and `m : ℕ` (`s = m + 1`),
`d_x(y) = exp(-|x - y|) |x - y|^m / (2^(m + 1) m!) * halfIntegerBesselPoly m |x - y|`. -/
theorem reproducingKernel_fin1_of_ne (m : ℕ)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 < ((m + 1 : ℕ) : ℝ)}
    {x y : EuclideanSpace ℝ (Fin 1)} (hxy : x ≠ y) :
    reproducingKernel (EuclideanSpace ℝ (Fin 1)) hs x y =
      Real.exp (-|x 0 - y 0|) * |x 0 - y 0| ^ m / (2 ^ (m + 1) * (m ! : ℝ)) *
        halfIntegerBesselPoly m |x 0 - y 0| := by
  have hne : |x 0 - y 0| ≠ 0 := by
    rw [abs_ne_zero, sub_ne_zero]
    intro h0
    apply hxy
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact h0
  rw [reproducingKernel_fin1 m x y, halfIntegerBesselDesingPoly_eq_pow_mul m hne]
  ring

/-- **Lemma 2.1 (Diagonal 1D formula)**: for `m : ℕ` (`s = m + 1`),
`d_x(x) = Nat.choose (2 * m) m * 2 ^ (-(2 * m + 1))`. -/
theorem reproducingKernel_fin1_self (m : ℕ)
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 < ((m + 1 : ℕ) : ℝ)}
    (x : EuclideanSpace ℝ (Fin 1)) :
    reproducingKernel (EuclideanSpace ℝ (Fin 1)) hs x x =
      (Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℝ)) := by
  rw [reproducingKernel_fin1 m x x, sub_self, abs_zero, neg_zero, Real.exp_zero,
    halfIntegerBesselDesingPoly_at_zero]
  have hchoose : (Nat.choose (2 * m) m : ℝ) = ((2 * m)! : ℝ) / ((m ! : ℝ) * (m ! : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at hnat
    have hcast : ((Nat.choose (2 * m) m * m ! * m ! : ℕ) : ℝ) = (((2 * m)! : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination hcast
  have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℝ)) =
      1 / ((2 : ℝ) ^ m * (2 : ℝ) ^ m * 2) := by
    rw [rpow_neg zero_le_two, rpow_natCast, one_div]
    congr 1
    rw [show 2 * m + 1 = m + m + 1 by omega, pow_add, pow_add, pow_one]
  rw [hchoose, h2pow]
  have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hm_ne, h2_ne]
  ring

/-- **Remark 2.2 (Watson Bessel-cosine cross-check)**: combining `besselK_eq_cos_integral` and
`besselK_nat_add_half` evaluates `∫ t in Ioi 0, cos (a * t) * (1 + t ^ 2) ^ (-(m + 1 : ℝ))` for
every `m : ℕ` and `0 < a`. -/
theorem bessel_remark_integral_eq (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.cos (a * t) * (1 + t ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) =
      (π * Real.exp (-a) / (2 ^ (m + 1) * (m ! : ℝ))) *
        halfIntegerBesselDesingPoly m a := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
  have hcos := besselK_eq_cos_integral hm_pos one_pos ha
  have hbess := besselK_nat_add_half m ha
  rw [hcos, one_div, rpow_neg zero_le_one, one_rpow, inv_one, div_one] at hbess
  let f : ℝ → ℝ := fun t ↦ Real.cos t * (t ^ 2 + a ^ 2) ^ (-((m : ℝ) + 1))
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi f 0 ha
  rw [mul_zero] at hscale
  have hscale' : (∫ x in Set.Ioi (0 : ℝ), f (a * x)) =
      a⁻¹ • ∫ t in Set.Ioi (0 : ℝ), f t := hscale
  have hsolve : (∫ t in Set.Ioi (0 : ℝ), f t) = a * ∫ x in Set.Ioi (0 : ℝ), f (a * x) := by
    rw [hscale', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hI_eq : (∫ t in Set.Ioi (0 : ℝ),
      Real.cos (1 * t) * 1 * (t ^ 2 + a ^ 2) ^ (-((m : ℝ) + 2⁻¹) - 2⁻¹)) =
      a ^ (-(2 * (m : ℝ) + 1)) *
        ∫ u in Set.Ioi (0 : ℝ), Real.cos (a * u) * (1 + u ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) := by
    have hI_f : (∫ t in Set.Ioi (0 : ℝ),
        Real.cos (1 * t) * 1 * (t ^ 2 + a ^ 2) ^ (-((m : ℝ) + 2⁻¹) - 2⁻¹)) =
        ∫ t in Set.Ioi (0 : ℝ), f t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [f]
      rw [one_mul, mul_one]
      congr 2
      ring
    have hmul_int : a * ∫ x in Set.Ioi (0 : ℝ), f (a * x) =
        ∫ u in Set.Ioi (0 : ℝ), a * f (a * u) :=
      (MeasureTheory.integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ))) a
        fun u ↦ f (a * u)).symm
    have hmul_rhs : a ^ (-(2 * (m : ℝ) + 1)) *
        (∫ u in Set.Ioi (0 : ℝ), Real.cos (a * u) * (1 + u ^ 2) ^ (-((m + 1 : ℕ) : ℝ))) =
        ∫ u in Set.Ioi (0 : ℝ),
          a ^ (-(2 * (m : ℝ) + 1)) * (Real.cos (a * u) * (1 + u ^ 2) ^ (-((m + 1 : ℕ) : ℝ))) :=
      (MeasureTheory.integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (a ^ (-(2 * (m : ℝ) + 1))) _).symm
    rw [hI_f, hsolve, hmul_int, hmul_rhs]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (_ : u ∈ Set.Ioi (0 : ℝ)) ↦ ?_
    dsimp only [f]
    have h1u : 0 < 1 + u ^ 2 := by positivity
    have ha2 : 0 < a ^ 2 := by positivity
    have hfac : (a * u) ^ 2 + a ^ 2 = a ^ 2 * (1 + u ^ 2) := by ring
    have hm1 : -((m : ℝ) + 1) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have ha_sq : (a ^ 2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) =
        a ^ ((2 : ℝ) * -((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le, Nat.cast_ofNat]
    have ha_pow : a * a ^ ((2 : ℝ) * -((m + 1 : ℕ) : ℝ)) = a ^ (-(2 * (m : ℝ) + 1)) := by
      conv_lhs =>
        lhs
        rw [← rpow_one a]
      rw [← rpow_add ha]
      congr 1
      push_cast
      ring
    rw [hm1, hfac, mul_rpow ha2.le h1u.le, ha_sq]
    calc a * (Real.cos (a * u) * (a ^ ((2 : ℝ) * -((m + 1 : ℕ) : ℝ)) *
          (1 + u ^ 2) ^ (-((m + 1 : ℕ) : ℝ))))
        = (a * a ^ ((2 : ℝ) * -((m + 1 : ℕ) : ℝ))) *
            (Real.cos (a * u) * (1 + u ^ 2) ^ (-((m + 1 : ℕ) : ℝ))) := by ring
      _ = a ^ (-(2 * (m : ℝ) + 1)) *
            (Real.cos (a * u) * (1 + u ^ 2) ^ (-((m + 1 : ℕ) : ℝ))) := by rw [ha_pow]
  rw [hI_eq] at hbess
  have hgamma : Real.Gamma (((m : ℝ) + 2⁻¹) + 2⁻¹) = (m ! : ℝ) := by
    rw [show ((m : ℝ) + 2⁻¹) + 2⁻¹ = (m : ℝ) + 1 by ring]
    exact Real.Gamma_nat_eq_factorial m
  rw [hgamma] at hbess
  have h2a_rpow : (2 * a) ^ ((m : ℝ) + 2⁻¹) =
      2 ^ (m : ℝ) * √2 * (a ^ (m : ℝ) * √a) := by
    rw [mul_rpow zero_le_two ha.le, rpow_add two_pos, rpow_add ha, ← one_div,
      ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  have hsqrt : √(π / (2 * a)) = √π / (√2 * √a) := by
    rw [sqrt_div pi_pos.le, sqrt_mul zero_le_two]
  have ha_cancel : a ^ m * √a * a ^ (-(2 * (m : ℝ) + 1)) =
      (a ^ m * √a)⁻¹ := by
    rw [← rpow_natCast a m]
    have ha_rpow_ne : a ^ (m : ℝ) ≠ 0 := (rpow_pos_of_pos ha _).ne'
    have hsq_ne : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
    have hsum : a ^ (m : ℝ) * a ^ (m : ℝ) * a = a ^ (2 * (m : ℝ) + 1) := by
      conv_lhs =>
        rhs
        rw [← rpow_one a]
      rw [← rpow_add ha, ← rpow_add ha]
      congr 1
      ring
    have hinv : a ^ (-(2 * (m : ℝ) + 1)) = (a ^ (m : ℝ) * a ^ (m : ℝ) * a)⁻¹ := by
      rw [hsum, rpow_neg ha.le]
    rw [hinv]
    field_simp [ha_rpow_ne, hsq_ne]
    exact Real.sq_sqrt ha.le
  rw [h2a_rpow, hsqrt] at hbess
  have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have ha_ne : a ^ m ≠ 0 := pow_ne_zero m ha.ne'
  have hs2_ne : √2 ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
  have hsa_ne : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
  have hspi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  set J : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    Real.cos (a * u) * (1 + u ^ 2) ^ (-((m + 1 : ℕ) : ℝ))
  have hbess' : ((m ! : ℝ) * (2 ^ m * √2 * (a ^ m * √a)) / √π *
      (a ^ (-(2 * (m : ℝ) + 1)) * J)) =
      √π / (√2 * √a) * Real.exp (-a) * halfIntegerBesselPoly m a := by
    simpa [rpow_natCast] using hbess
  have h1 : (m ! : ℝ) * 2 ^ m * √2 / √π * (a ^ m * √a)⁻¹ * J =
      √π / (√2 * √a) * Real.exp (-a) * halfIntegerBesselPoly m a := by
    calc (m ! : ℝ) * 2 ^ m * √2 / √π * (a ^ m * √a)⁻¹ * J
        = (m ! : ℝ) * (2 ^ m * √2 * (a ^ m * √a)) / √π *
            (a ^ (-(2 * (m : ℝ) + 1)) * J) := by
          rw [← ha_cancel]; ring
      _ = √π / (√2 * √a) * Real.exp (-a) * halfIntegerBesselPoly m a := hbess'
  have h2 : (m ! : ℝ) * 2 ^ (m + 1) * J =
      π * Real.exp (-a) * halfIntegerBesselDesingPoly m a := by
    have hmul := congrArg (fun z : ℝ ↦ z * (√π * √2 * (a ^ m * √a))) h1
    have hlhs : ((m ! : ℝ) * 2 ^ m * √2 / √π * (a ^ m * √a)⁻¹ * J) *
        (√π * √2 * (a ^ m * √a)) = (m ! : ℝ) * 2 ^ (m + 1) * J := by
      calc ((m ! : ℝ) * 2 ^ m * √2 / √π * (a ^ m * √a)⁻¹ * J) *
            (√π * √2 * (a ^ m * √a))
          = (m ! : ℝ) * 2 ^ m * (√2 * √2) * (√π / √π) *
              ((a ^ m * √a)⁻¹ * (a ^ m * √a)) * J := by ring
        _ = (m ! : ℝ) * 2 ^ m * 2 * 1 * 1 * J := by
              rw [Real.mul_self_sqrt zero_le_two, div_self hspi_ne,
                inv_mul_cancel₀ (mul_ne_zero ha_ne hsa_ne)]
        _ = (m ! : ℝ) * 2 ^ (m + 1) * J := by rw [pow_succ]; ring
    have hrhs : (√π / (√2 * √a) * Real.exp (-a) * halfIntegerBesselPoly m a) *
        (√π * √2 * (a ^ m * √a)) =
        π * Real.exp (-a) * halfIntegerBesselDesingPoly m a := by
      calc (√π / (√2 * √a) * Real.exp (-a) * halfIntegerBesselPoly m a) *
            (√π * √2 * (a ^ m * √a))
          = (√π * √π) * (√2 / √2) * (√a / √a) * Real.exp (-a) *
              (a ^ m * halfIntegerBesselPoly m a) := by ring
        _ = π * 1 * 1 * Real.exp (-a) * halfIntegerBesselDesingPoly m a := by
              rw [Real.mul_self_sqrt pi_pos.le, div_self hs2_ne, div_self hsa_ne,
                ← halfIntegerBesselDesingPoly_eq_pow_mul m ha.ne']
        _ = π * Real.exp (-a) * halfIntegerBesselDesingPoly m a := by ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hden : (2 : ℝ) ^ (m + 1) * (m ! : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  linear_combination h2

end OneDimKernel

section DimensionReduction

/-- Existence of a special orthogonal transformation `B ∈ SO(n)` mapping the last standard basis
vector `e_{n-1}` to `(1 / ‖v‖) • v` for any `n ≥ 2` and nonzero `v : EuclideanSpace ℝ (Fin n)`. -/
theorem exists_specialOrthogonal_mulVec_eq {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ∃ B : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      WithLp.toLp 2 (B.1 *ᵥ (EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)).ofLp) =
        (1 / ‖v‖) • v := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let iZero : Fin n := ⟨0, by omega⟩
  have hi_ne : iZero ≠ iLast := by
    intro h
    have hval := congrArg Fin.val h
    simp [iZero, iLast] at hval
    omega
  let u : EuclideanSpace ℝ (Fin n) := (1 / ‖v‖) • v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have horth_sub : Orthonormal ℝ (({iLast} : Set (Fin n)).domRestrict
      (fun _ : Fin n ↦ u)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj⟩ ⟨k, hk⟩
    rcases Set.mem_singleton_iff.mp hj with rfl
    rcases Set.mem_singleton_iff.mp hk with rfl
    simp [hu_norm]
  obtain ⟨b, hb⟩ := horth_sub.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hbiLast : b iLast = u := hb iLast (Set.mem_singleton iLast)
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hM_mul : Mᵀ * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M, Matrix.of_apply]
    have hinner : ⟪b i, b j⟫_ℝ = ∑ k : Fin n, (b i).ofLp k * (b j).ofLp k := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hinner]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have mul_transpose_eq_one : ∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ * A = 1 → A * Aᵀ = 1 := by
    intro A hmul
    have hinj : Function.Injective (fun x : Fin n → ℝ ↦ A *ᵥ x) := by
      intro x y hxy
      have h1 := congrArg (fun z : Fin n → ℝ ↦ Aᵀ *ᵥ z) hxy
      rwa [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_mulVec, hmul,
        Matrix.one_mulVec] at h1
    have hlin_inj : Function.Injective A.mulVecLin := hinj
    obtain ⟨R, hR⟩ := (LinearMap.injective_iff_surjective.mp hlin_inj).hasRightInverse
    let e : Fin n → Fin n → ℝ := fun j k ↦ if k = j then 1 else 0
    let Rmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ R (e j) i
    have hAR : A * Rmat = 1 := by
      ext i j
      have hrow : (A * Rmat) i j = e j i := by
        simpa [Matrix.mul_apply, Rmat, Matrix.mulVec, dotProduct] using
          congrFun (hR (e j)) i
      rw [hrow, Matrix.one_apply]
    calc A * Aᵀ = A * (Aᵀ * (A * Rmat)) := by rw [hAR, mul_one]
      _ = A * ((Aᵀ * A) * Rmat) := by simp only [Matrix.mul_assoc]
      _ = A * Rmat := by rw [hmul, one_mul]
      _ = 1 := hAR
  let mkSO : ∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ * A = 1 → A.det = 1 →
      Matrix.specialOrthogonalGroup (Fin n) ℝ := fun A hmul hdet ↦
    ⟨A, ⟨by simpa [Matrix.star_eq_conjTranspose] using hmul,
      by simpa [Matrix.star_eq_conjTranspose] using mul_transpose_eq_one A hmul⟩, hdet⟩
  have hdet2 : M.det * M.det = 1 := by
    simpa [Matrix.det_transpose] using congrArg Matrix.det hM_mul
  have hdet_sq : M.det = 1 ∨ M.det = -1 := mul_self_eq_one_iff.mp hdet2
  have hcol_single : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      (A *ᵥ (EuclideanSpace.single iLast (1 : ℝ)).ofLp) i = A i iLast := by
    intro A i
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  rcases hdet_sq with hdet1 | hdetm1
  · refine ⟨mkSO M hM_mul hdet1, ?_⟩
    ext i
    rw [WithLp.ofLp_toLp, hcol_single]
    change M i iLast = ((1 / ‖v‖) • v).ofLp i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hbiLast
  · let B : Matrix (Fin n) (Fin n) ℝ := M.updateCol iZero ((-1 : ℝ) • fun i ↦ M i iZero)
    have hB_eq : ∀ i j : Fin n, B i j = if j = iZero then -M i iZero else M i j := by
      intro i j
      by_cases hj : j = iZero
      · subst hj; simp [B]
      · simp [B, hj]
    have hB_mul : Bᵀ * B = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, hB_eq]
      by_cases hi : i = iZero <;> by_cases hj : j = iZero
      · subst hi hj
        simp only [ite_true, neg_mul_neg]
        have h := congrFun (congrFun hM_mul iZero) iZero
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      · subst hi
        have hne : iZero ≠ j := Ne.symm hj
        simp only [ite_true, hj, ite_false, neg_mul, Finset.sum_neg_distrib,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        have h := congrFun (congrFun hM_mul iZero) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h
        rw [h, neg_zero]
      · subst hj
        simp only [hi, ite_false, ite_true, mul_neg, Finset.sum_neg_distrib]
        have h := congrFun (congrFun hM_mul i) iZero
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi] at h
        rw [h, neg_zero]
      · simp only [hi, hj, ite_false]
        have h := congrFun (congrFun hM_mul i) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    have hB_det : B.det = 1 := by
      have hupd : (M.updateCol iZero fun i ↦ M i iZero) = M := by
        ext i j
        by_cases hj : j = iZero <;> simp [hj]
      rw [Matrix.det_updateCol_smul, hupd, hdetm1]
      ring
    refine ⟨mkSO B hB_mul hB_det, ?_⟩
    ext i
    rw [WithLp.ofLp_toLp, hcol_single]
    change B i iLast = ((1 / ‖v‖) • v).ofLp i
    rw [hB_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne.symm]
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hbiLast

private lemma integrable_one_add_norm_sq_rpow (m : ℕ) {p : ℝ} (hp : (m : ℝ) / 2 < p) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ (1 + ‖ξ‖ ^ 2) ^ (-p)) := by
  have hm := Real.integrable_maternSpectralDensity (E := EuclideanSpace ℝ (Fin m))
    (sub_pos.mpr hp) one_pos
  rw [finrank_euclideanSpace_fin] at hm
  set ν : ℝ := p - (m : ℝ) / 2
  have hν : 0 < ν := sub_pos.mpr hp
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  set C : ℝ := Real.Gamma p / (π ^ ((m : ℝ) / 2) * Real.Gamma ν)
  have hC : 0 < C := by
    have := Real.Gamma_pos_of_pos hν
    have := Real.Gamma_pos_of_pos hp_pos
    positivity
  have heq : (fun ξ : EuclideanSpace ℝ (Fin m) ↦ (1 + ‖ξ‖ ^ 2) ^ (-p)) =
      fun ξ : EuclideanSpace ℝ (Fin m) ↦ C⁻¹ * Real.maternSpectralDensity m ν 1 ξ := by
    ext ξ
    rw [Real.maternSpectralDensity_def, show ν + (m : ℝ) / 2 = p by dsimp [ν]; ring,
      one_rpow, one_pow, one_div, ← rpow_neg (add_nonneg zero_le_one (sq_nonneg _))]
    change (1 + ‖ξ‖ ^ 2) ^ (-p) = C⁻¹ * (C * (1 + ‖ξ‖ ^ 2) ^ (-p))
    rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  rw [heq]
  exact hm.const_mul C⁻¹

private lemma integrable_real_one_add_sq_rpow {q : ℝ} (hq : q < -(1 : ℝ) / 2) :
    Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ q) := by
  have hp : (1 : ℝ) / 2 < -q := by linarith
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have hmp : MeasurePreserving
      (e.toHomeomorph.toMeasurableEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)) volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hint := integrable_one_add_norm_sq_rpow 1 (by simpa using hp)
  have hcomp := (hmp.integrable_comp_emb
    (e.toHomeomorph.toMeasurableEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)).measurableEmbedding).mpr
    hint
  refine hcomp.congr (.of_forall fun ξ ↦ ?_)
  have hnorm : ‖e.toHomeomorph.toMeasurableEquiv ξ‖ = |ξ| := by
    change ‖e ξ‖ = |ξ|
    rw [e.norm_map, Real.norm_eq_abs]
  rw [Function.comp_apply, hnorm, sq_abs, neg_neg]

/-- **Dimension reduction (`dxi.tex` Eq. `(2)`)**: for `n ≥ 2`, real `s > n / 2`,
and distinct points `x ≠ y` in `EuclideanSpace ℝ (Fin n)`,
`∫_{ℝ^n} exp(i ⟪x - y, ξ⟫) (1 + ‖ξ‖²)^(-s) dξ` factors into the product of a 1D Fourier integral
of order `s - (n - 1) / 2`, the radial Beta integral `∫_0^∞ (1 + r²)^(-s) r^(n - 2) dr`, and the
surface volume `2 π^((n - 1) / 2) / Γ((n - 1) / 2)` of `S^(n - 2)`. -/
theorem integral_cexp_inner_factorization {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : (n : ℝ) / 2 < s)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    (∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp ((⟪x - y, ξ⟫_ℝ : ℂ) * Complex.I) * ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ)) =
      (∫ ξn : ℝ, Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
          ((1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2) : ℝ)) *
        Complex.ofReal (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ (n - 2)) *
        Complex.ofReal (2 * π ^ (((n - 1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((n - 1 : ℕ) : ℝ) / 2)) := by
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsub_ne
  obtain ⟨B, hB⟩ := exists_specialOrthogonal_mulVec_eq hn hsub_ne
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single iLast (1 : ℝ)
  have hB_left : B.1ᵀ * B.1 = 1 := by
    have h := B.2.1.1
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hB_right : B.1 * B.1ᵀ = 1 := by
    have h := B.2.1.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hΦ_inner : ∀ ξ η : EuclideanSpace ℝ (Fin n),
      ⟪WithLp.toLp 2 (B.1 *ᵥ ξ.ofLp), WithLp.toLp 2 (B.1 *ᵥ η.ofLp)⟫_ℝ = ⟪ξ, η⟫_ℝ := by
    intro ξ η
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [show ∀ i k : Fin n,
        (B.1 i k * η.ofLp k) * (B.1 i j * ξ.ofLp j) =
          (B.1ᵀ j i * B.1 i k) * (ξ.ofLp j * η.ofLp k) by
        intro i k; simp [Matrix.transpose_apply]; ring,
      ← Finset.sum_mul]
    have hmul_eq : ∀ k : Fin n,
        (∑ i : Fin n, B.1ᵀ j i * B.1 i k) = if j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun hB_left j) k
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp only [hmul_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  let Φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun ξ ↦ WithLp.toLp 2 (B.1 *ᵥ ξ.ofLp)
      invFun := fun ξ ↦ WithLp.toLp 2 (B.1ᵀ *ᵥ ξ.ofLp)
      left_inv := fun ξ ↦ by ext i; simp [Matrix.mulVec_mulVec, hB_left]
      right_inv := fun ξ ↦ by ext i; simp [Matrix.mulVec_mulVec, hB_right]
      map_add' := fun a b ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c a ↦ by ext i; simp [Matrix.mulVec_smul]
      norm_map' := fun ξ ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        exact hΦ_inner ξ ξ }
  have hΦ_eLast : Φ eLast = (1 / ‖x - y‖) • (x - y) := hB
  have hrot : (∫ ξ : EuclideanSpace ℝ (Fin n),
      Complex.exp ((⟪x - y, ξ⟫_ℝ : ℂ) * Complex.I) * ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        Complex.exp (((‖x - y‖ * ξ iLast : ℝ) : ℂ) * Complex.I) *
          ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) := by
    have hΦ_mp : MeasurePreserving (Φ.toHomeomorph.toMeasurableEquiv) volume volume :=
      Φ.measurePreserving
    rw [← hΦ_mp.integral_comp']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hxy_eq : x - y = ‖x - y‖ • Φ eLast := by
      rw [hΦ_eLast, smul_smul, mul_one_div_cancel hnorm_pos.ne', one_smul]
    have hinner : ⟪x - y, Φ ξ⟫_ℝ = ‖x - y‖ * ξ iLast := by
      conv_lhs => rw [hxy_eq]
      rw [real_inner_smul_left, Φ.inner_map_map, PiLp.inner_apply]
      simp [eLast, EuclideanSpace.single]
    change Complex.exp ((⟪x - y, Φ ξ⟫_ℝ : ℂ) * Complex.I) * ((1 + ‖Φ ξ‖ ^ 2) ^ (-s) : ℝ) = _
    rw [hinner, Φ.norm_map]
  rw [hrot]
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  subst hd_eq
  have hd_pos : 0 < d := by omega
  have hd_sub : (d + 1 : ℕ) - 1 = d := Nat.add_sub_cancel d 1
  have hd_sub2 : (d + 1 : ℕ) - 2 = d - 1 := by omega
  rw [hd_sub, hd_sub2]
  let iLast' : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let ePi : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
  have hePi : MeasurePreserving ePi volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  let eSplit : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) iLast'
  have heSplit : MeasurePreserving eSplit volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) iLast'
  let eTail : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have heTail : MeasurePreserving eTail volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  let eFull : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin d) :=
    ePi.trans (eSplit.trans (MeasurableEquiv.refl ℝ |>.prodCongr eTail))
  have heFull : MeasurePreserving eFull volume volume :=
    ((MeasurePreserving.id volume).prod heTail).comp (heSplit.comp hePi)
  have hsplit_int : (∫ ξ : EuclideanSpace ℝ (Fin (d + 1)),
      Complex.exp (((‖x - y‖ * ξ iLast : ℝ) : ℂ) * Complex.I) *
        ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ)) =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
        Complex.exp (((‖x - y‖ * p.1 : ℝ) : ℂ) * Complex.I) *
          ((1 + p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (-s) : ℝ) := by
    rw [← heFull.integral_comp']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hp1 : (eFull ξ).1 = ξ.ofLp iLast' := rfl
    have hp2 : ∀ j : Fin d, (eFull ξ).2.ofLp j = ξ.ofLp (iLast'.succAbove j) := fun _ ↦ rfl
    have hi_eq : iLast = iLast' := Fin.ext (Nat.add_sub_cancel d 1)
    have hnorm : ‖ξ‖ ^ 2 = (eFull ξ).1 ^ 2 + ‖(eFull ξ).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hp1, hp2]
      rw [← Fin.sum_univ_succAbove (fun j : Fin (d + 1) ↦ ξ.ofLp j ^ 2) iLast']
    change Complex.exp (((‖x - y‖ * ξ.ofLp iLast : ℝ) : ℂ) * Complex.I) *
      ((1 + ‖ξ‖ ^ 2) ^ (-s) : ℝ) = _
    rw [hi_eq, ← hp1, hnorm, ← add_assoc]
  rw [hsplit_int]
  have hs_sub : ((d : ℝ) / 2) < s - 1 / 2 := by
    have : ((d + 1 : ℕ) : ℝ) / 2 < s := hs
    push_cast at this
    linarith
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := by linarith
  have hint_tail : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖η‖ ^ 2) ^ (-s)) :=
    integrable_one_add_norm_sq_rpow d (by linarith)
  have hinner_scale : ∀ ξn : ℝ,
      (∫ η : EuclideanSpace ℝ (Fin d),
        Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
          ((1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s) : ℝ)) =
      (Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
          Complex.ofReal ((1 + ξn ^ 2) ^ (-s + (d : ℝ) / 2))) *
        Complex.ofReal (∫ η : EuclideanSpace ℝ (Fin d), (1 + ‖η‖ ^ 2) ^ (-s)) := by
    intro ξn
    rw [integral_const_mul]
    set c : ℝ := √(1 + ξn ^ 2)
    have hc : 0 < c := sqrt_pos.mpr (by positivity)
    have hcomp := Measure.integral_comp_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ξn ^ 2 + ‖u‖ ^ 2) ^ (-s)) c
    have hcomp' : (∫ u : EuclideanSpace ℝ (Fin d), (1 + ξn ^ 2 + ‖u‖ ^ 2) ^ (-s)) =
        c ^ d * ∫ η : EuclideanSpace ℝ (Fin d), (1 + ξn ^ 2 + ‖c • η‖ ^ 2) ^ (-s) := by
      rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hc d), smul_eq_mul] at hcomp
      have hmul := congrArg (fun z : ℝ ↦ c ^ d * z) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hc d).ne', one_mul] at hmul
      exact hmul.symm
    have heq_sub : (∫ η : EuclideanSpace ℝ (Fin d), (1 + ξn ^ 2 + ‖c • η‖ ^ 2) ^ (-s)) =
        (1 + ξn ^ 2) ^ (-s) * ∫ η : EuclideanSpace ℝ (Fin d), (1 + ‖η‖ ^ 2) ^ (-s) := by
      rw [← MeasureTheory.integral_const_mul ((1 + ξn ^ 2) ^ (-s))]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow,
        show c ^ 2 = 1 + ξn ^ 2 by dsimp [c]; exact sq_sqrt (by positivity),
        show 1 + ξn ^ 2 + (1 + ξn ^ 2) * ‖η‖ ^ 2 = (1 + ξn ^ 2) * (1 + ‖η‖ ^ 2) by ring,
        mul_rpow (by positivity) (by positivity)]
    have hpow_combine : c ^ d * (1 + ξn ^ 2) ^ (-s) = (1 + ξn ^ 2) ^ (-s + (d : ℝ) / 2) := by
      rw [← rpow_natCast c d]
      dsimp only [c]
      rw [sqrt_eq_rpow, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
      congr 1
      ring
    have hreal_int : (∫ η : EuclideanSpace ℝ (Fin d),
        ((1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s) : ℝ) : ℂ) =
        Complex.ofReal (∫ η : EuclideanSpace ℝ (Fin d), (1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s)) :=
      integral_complex_ofReal
    rw [hreal_int, hcomp', heq_sub, ← mul_assoc, hpow_combine]
    simp only [Complex.ofReal_mul, mul_assoc]
  have hint_outer : Integrable (fun ξn : ℝ ↦ (1 + ξn ^ 2) ^ (-s + (d : ℝ) / 2)) :=
    integrable_real_one_add_sq_rpow (by linarith)
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (((‖x - y‖ * p.1 : ℝ) : ℂ) * Complex.I) *
        ((1 + p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (-s) : ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    have haesm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (((‖x - y‖ * p.1 : ℝ) : ℂ) * Complex.I) *
          ((1 + p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (-s) : ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
      refine ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)).mul
          continuous_const)).mul
        (Complex.continuous_ofReal.comp
          (((continuous_const.add (continuous_fst.pow 2)).add
            (continuous_snd.norm.pow 2)).rpow_const fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            Or.inl (by positivity : 1 + p.1 ^ 2 + ‖p.2‖ ^ 2 ≠ 0)))).aestronglyMeasurable
    rw [integrable_prod_iff haesm]
    refine ⟨?_, ?_⟩
    · refine ae_of_all _ fun ξn ↦ ?_
      have hsub_int : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
          ((1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s) : ℝ)) := by
        have hdom : ∀ η : EuclideanSpace ℝ (Fin d),
            ‖(1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s)‖ ≤ (1 + ‖η‖ ^ 2) ^ (-s) := by
          intro η
          rw [Real.norm_of_nonneg (rpow_nonneg (by positivity) _)]
          exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg ξn])
            (neg_nonpos.mpr hs_pos.le)
        have haesm_sub : AEStronglyMeasurable
            (fun η : EuclideanSpace ℝ (Fin d) ↦ (1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s)) volume :=
          ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
            Or.inl (by positivity : 1 + ξn ^ 2 + ‖η‖ ^ 2 ≠ 0)).aestronglyMeasurable
        exact hint_tail.mono' haesm_sub (.of_forall hdom)
      simpa using hsub_int.ofReal.const_mul (Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I))
    · have hnorm_bound : ∀ ξn : ℝ,
          (∫ η : EuclideanSpace ℝ (Fin d),
            ‖Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
              ((1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s) : ℝ)‖) =
          (1 + ξn ^ 2) ^ (-s + (d : ℝ) / 2) *
            ∫ η : EuclideanSpace ℝ (Fin d), (1 + ‖η‖ ^ 2) ^ (-s) := by
        intro ξn
        have heq_integrand : (fun η : EuclideanSpace ℝ (Fin d) ↦
            ‖Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
              ((1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s) : ℝ)‖) =
            fun η : EuclideanSpace ℝ (Fin d) ↦ (1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s) := by
          ext η
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (rpow_nonneg (by positivity) _)]
        rw [heq_integrand]
        set c : ℝ := √(1 + ξn ^ 2)
        have hpos_c : 0 < c := sqrt_pos.mpr (by positivity)
        have hcomp := Measure.integral_comp_smul
          (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ξn ^ 2 + ‖u‖ ^ 2) ^ (-s)) c
        have hcomp' : (∫ u : EuclideanSpace ℝ (Fin d), (1 + ξn ^ 2 + ‖u‖ ^ 2) ^ (-s)) =
            c ^ d * ∫ η : EuclideanSpace ℝ (Fin d), (1 + ξn ^ 2 + ‖c • η‖ ^ 2) ^ (-s) := by
          rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hpos_c d),
            smul_eq_mul] at hcomp
          have hmul := congrArg (fun z : ℝ ↦ c ^ d * z) hcomp
          rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hpos_c d).ne', one_mul] at hmul
          exact hmul.symm
        have heq_sub : (∫ η : EuclideanSpace ℝ (Fin d), (1 + ξn ^ 2 + ‖c • η‖ ^ 2) ^ (-s)) =
            (1 + ξn ^ 2) ^ (-s) * ∫ η : EuclideanSpace ℝ (Fin d), (1 + ‖η‖ ^ 2) ^ (-s) := by
          rw [← MeasureTheory.integral_const_mul ((1 + ξn ^ 2) ^ (-s))]
          refine integral_congr_ae (.of_forall fun η ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg hpos_c.le, mul_pow,
            show c ^ 2 = 1 + ξn ^ 2 by dsimp [c]; exact sq_sqrt (by positivity),
            show 1 + ξn ^ 2 + (1 + ξn ^ 2) * ‖η‖ ^ 2 = (1 + ξn ^ 2) * (1 + ‖η‖ ^ 2) by ring,
            mul_rpow (by positivity) (by positivity)]
        have hpow_combine : c ^ d * (1 + ξn ^ 2) ^ (-s) = (1 + ξn ^ 2) ^ (-s + (d : ℝ) / 2) := by
          rw [← rpow_natCast c d]
          dsimp only [c]
          rw [sqrt_eq_rpow, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
          congr 1; ring
        rw [hcomp', heq_sub, ← mul_assoc, hpow_combine]
      refine (hint_outer.mul_const _).congr (.of_forall fun ξn ↦ (hnorm_bound ξn).symm)
  have hprod_eq : (∫ p : ℝ × EuclideanSpace ℝ (Fin d),
      Complex.exp (((‖x - y‖ * p.1 : ℝ) : ℂ) * Complex.I) *
        ((1 + p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (-s) : ℝ)) =
      ∫ ξn : ℝ, ∫ η : EuclideanSpace ℝ (Fin d),
        Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
          ((1 + ξn ^ 2 + ‖η‖ ^ 2) ^ (-s) : ℝ) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ hint_prod
  rw [hprod_eq]
  simp_rw [hinner_scale]
  rw [integral_mul_const]
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by rw [finrank_euclideanSpace_fin]; exact hd_pos)
  have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun η ↦ (1 + ‖η‖ ^ 2) ^ (-s)) hint_tail
  have hrad : (∫ η : EuclideanSpace ℝ (Fin d), (1 + ‖η‖ ^ 2) ^ (-s)) =
      (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ (d - 1)) *
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ) := by
    rw [hpolar, finrank_euclideanSpace_fin]
    have hconst_sph : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ r in Set.Ioi (0 : ℝ),
          r ^ (d - 1) • (1 + ‖r • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-s))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) =
        ∫ _u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ((∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ (d - 1)) : ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      have hu1 : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere u
      rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr0.le, smul_eq_mul, mul_comm]
    rw [hconst_sph, integral_const, smul_eq_mul, mul_comm]
  have hsphere : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ =
      2 * π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def,
      InnerProductSpace.volume_ball, finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
    have hd_pos_real : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    rw [Real.Gamma_add_one hd_pos_real.ne', ← rpow_natCast (√π) d, sqrt_eq_rpow,
      ← rpow_mul pi_pos.le, mul_comm (1 / 2 : ℝ) (d : ℝ)]
    have h2 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hpi : π ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
    have hgam : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos_real).ne'
    field_simp [h2, hpi, hgam]
  rw [hrad, hsphere]
  simp only [Complex.ofReal_mul, mul_assoc]

/-- Real cosine version of dimension reduction (`dxi.tex` Eq. `(2)`): for `n ≥ 2`,
`s > n / 2`, and `x ≠ y`, expresses `reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y` in
terms of the 1D cosine integral, the radial Beta integral, and `vol(S^(n - 2))`. -/
theorem reproducingKernel_eq_factorization {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    {hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 < s}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    reproducingKernel (EuclideanSpace ℝ (Fin n)) hs x y =
      (1 / (2 * π) ^ n) *
        (∫ ξn : ℝ, Real.cos (‖x - y‖ * ξn) * (1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2)) *
        (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ (n - 2)) *
        (2 * π ^ (((n - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n - 1 : ℕ) : ℝ) / 2)) := by
  have hs' : (n : ℝ) / 2 < s := by
    rwa [finrank_euclideanSpace_fin] at hs
  have hc := integral_cexp_inner_factorization hn hs' hxy
  have hk := reproducingKernel_eq_integral_cexp hs x y
  rw [finrank_euclideanSpace_fin, hc] at hk
  have hre := congrArg Complex.re hk
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) / 2 := by
    have : 1 ≤ n - 1 := by omega
    positivity
  have hn1_nonneg : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 2 := hn1_pos.le
  have h12 : -s + ((n - 1 : ℕ) : ℝ) / 2 < -(1 : ℝ) / 2 := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]
    linarith
  have hint1 : Integrable (fun ξn : ℝ ↦ (1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2)) :=
    integrable_real_one_add_sq_rpow h12
  have hint_c : Integrable (fun ξn : ℝ ↦
      Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
        ((1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2) : ℝ)) := by
    refine hint1.mono' ?_ (.of_forall fun ξn ↦ ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).mul
        (Complex.continuous_ofReal.comp
          ((continuous_const.add (continuous_id.pow 2)).rpow_const
            fun ξn : ℝ ↦ Or.inl (by positivity : 1 + ξn ^ 2 ≠ 0)))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (rpow_nonneg (by positivity) _)]
  have hint_re : (∫ ξn : ℝ, Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
      ((1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2) : ℝ)).re =
      ∫ ξn : ℝ, Real.cos (‖x - y‖ * ξn) * (1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2) := by
    change Complex.reCLM (∫ ξn : ℝ, Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
      ((1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2) : ℝ)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (.of_forall fun ξn ↦ ?_)
    change (Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
      (((1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [Complex.ofReal_re] at hre
  have hrhs_re : ((1 / (2 * (π : ℂ)) ^ n) *
      ((∫ ξn : ℝ, Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
          ((1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2) : ℝ)) *
        ((∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ (n - 2) : ℝ) : ℂ) *
        ((2 * π ^ (((n - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))).re =
      (1 / (2 * π) ^ n) *
        (∫ ξn : ℝ, Real.cos (‖x - y‖ * ξn) * (1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2)) *
        (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ (n - 2)) *
        (2 * π ^ (((n - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n - 1 : ℕ) : ℝ) / 2)) := by
    set R1 : ℝ := ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ (n - 2)
    set R2 : ℝ := 2 * π ^ (((n - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n - 1 : ℕ) : ℝ) / 2)
    set Z : ℂ := ∫ ξn : ℝ, Complex.exp (((‖x - y‖ * ξn : ℝ) : ℂ) * Complex.I) *
      ((1 + ξn ^ 2) ^ (-s + ((n - 1 : ℕ) : ℝ) / 2) : ℝ)
    have hprod : (1 / (2 * (π : ℂ)) ^ n) * (Z * (R1 : ℂ) * (R2 : ℂ)) =
        (((1 / (2 * π) ^ n * R1 * R2 : ℝ) : ℂ)) * Z := by
      push_cast
      ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hint_re]
    ring
  rw [← hrhs_re, hre]

/-- **Radial Beta integral**: for every `m : ℕ` and every real `s` with `(m + 1) / 2 < s`,
`∫ r in Ioi 0, (1 + r ^ 2) ^ (-s) * r ^ m = Γ((m + 1) / 2) * Γ(s - (m + 1) / 2) / (2 * Γ(s))`. -/
theorem integral_Ioi_one_add_sq_rpow_mul_pow (m : ℕ) {s : ℝ}
    (hs : ((m + 1 : ℕ) : ℝ) / 2 < s) :
    ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ m =
      Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma (s - ((m + 1 : ℕ) : ℝ) / 2) /
        (2 * Real.Gamma s) := by
  let Em := EuclideanSpace ℝ (Fin (m + 1))
  have _ : Nontrivial Em :=
    (Module.finrank_pos_iff (R := ℝ)).mp (by rw [finrank_euclideanSpace_fin]; omega)
  set ν : ℝ := s - ((m + 1 : ℕ) : ℝ) / 2
  have hν : 0 < ν := sub_pos.mpr hs
  have hm_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 2 := by positivity
  have hs_pos : 0 < s := by linarith
  have hm_int := Real.integrable_maternSpectralDensity (E := Em) hν one_pos
  have hm_one := Real.integral_maternSpectralDensity (E := Em) hν one_pos
  rw [finrank_euclideanSpace_fin] at hm_int hm_one
  have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi
    (μ := (volume : Measure Em)) (Real.maternSpectralDensity (m + 1) ν 1) hm_int
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hpolar
  have hsphere_const : (∫ u : Metric.sphere (0 : Em) 1,
      (∫ r in Set.Ioi (0 : ℝ), r ^ m • Real.maternSpectralDensity (m + 1) ν 1 (r • (u : Em)))
      ∂(volume : Measure Em).toSphere) =
      ∫ _u : Metric.sphere (0 : Em) 1,
        ((Real.Gamma s / (π ^ (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ν)) *
          (∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ m : ℝ))
      ∂(volume : Measure Em).toSphere := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hu1 : ‖(u : Em)‖ = 1 := norm_eq_of_mem_sphere u
    rw [smul_eq_mul, Real.maternSpectralDensity_def, norm_smul, hu1, mul_one,
      Real.norm_of_nonneg hr0.le, sub_add_cancel, one_rpow, one_pow, one_div,
      ← rpow_neg (add_nonneg zero_le_one (sq_nonneg r))]
    ring
  rw [hsphere_const, integral_const, smul_eq_mul] at hpolar
  have hsphere : (volume : Measure Em).toSphere.real Set.univ =
      2 * π ^ (((m + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def,
      InnerProductSpace.volume_ball, finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
    have hm_pos_real : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / 2 := by positivity
    rw [Real.Gamma_add_one hm_pos_real.ne', ← rpow_natCast (√π) (m + 1), sqrt_eq_rpow,
      ← rpow_mul pi_pos.le, mul_comm (1 / 2 : ℝ) ((m + 1 : ℕ) : ℝ)]
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hpi : π ^ (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
    have hgam : Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos_real).ne'
    field_simp [hm1_ne, hpi, hgam]
  have heq1 : (2 * π ^ (((m + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2)) *
      ((Real.Gamma s / (π ^ (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ν)) *
        ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ m) = 1 := by
    rw [← hsphere, ← hpolar, hm_one]
  have hm_pos_real : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / 2 := by positivity
  have hgam_m : Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos_real).ne'
  have hgam_ν : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hgam_s : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  have hpi : π ^ (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  set Rint : ℝ := ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ 2) ^ (-s) * r ^ m
  have heq2 : 2 * Real.Gamma s / (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ν) * Rint =
      1 := by
    calc 2 * Real.Gamma s / (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ν) * Rint
        = (2 * π ^ (((m + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((m + 1 : ℕ) : ℝ) / 2)) *
            ((Real.Gamma s / (π ^ (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ν)) * Rint) := by
          field_simp [hgam_m, hgam_ν, hgam_s, hpi]
      _ = 1 := heq1
  calc Rint
      = (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ν / (2 * Real.Gamma s)) *
          (2 * Real.Gamma s / (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ν) * Rint) := by
        field_simp [hgam_m, hgam_ν, hgam_s]
    _ = Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * Real.Gamma ν / (2 * Real.Gamma s) := by
        rw [heq2, mul_one]

end DimensionReduction

end Papers.arxiv_2307_08696

end
