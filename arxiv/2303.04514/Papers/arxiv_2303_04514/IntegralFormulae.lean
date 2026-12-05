module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michel Waldschmidt, "Lidstone interpolation I. One variable", arXiv:2303.04514v1,
https://arxiv.org/abs/2303.04514v1. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_04514/README.md. -/

public import PaperLib.Analysis.Complex.ThreeCircles
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2303_04514.GeneratingSeries
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Complex.ExponentialType.BorelTransform
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Integral Formulae for Lidstone Polynomials and Whittaker's Interpolation Theorem

This module formalizes Section 7 of Michel Waldschmidt's *"Lidstone interpolation I. One variable"*
(`arXiv:2303.04514v1`), proving the contour integral representations for $\Lambda_{2n, 1}(z)$ and
$\Lambda_{2n, 0}(z)$, Whittaker's asymptotic estimates on $|\zeta| = 3\pi / 2$, global circle-norm
bounds, and Whittaker's necessary and sufficient condition for the Lidstone interpolation series to
converge to an entire interpolant.

## Main declarations

- `Lidstone.residue_zpow_mul_sinh_div_sinh`: simple-pole residue
  $(-1)^k i^{-t} (k\pi)^{-t-1} \sin(k\pi z)$ of $\zeta^{-t-1} \sinh(\zeta z)/\sinh(\zeta)$ at
  $\zeta = k \pi i$ ($k \in \mathbb{Z} \setminus \{0\}$).
- `Lidstone.lidstonePolyOne_integral_formula_of_lt`, `Lidstone.lidstonePolyOne_integral_formula`:
  contour integral representation of $\Lambda_{2n, 1}(z)$ on $|\zeta| = R$ for
  $K\pi < R < (K + 1)\pi$ and at $R = (2K + 1)\pi/2$.
- `Lidstone.one_le_norm_sinh_of_norm_eq`: lower bound $|\sinh(\zeta)| \ge 1$ on
  $|\zeta| = 3\pi / 2$.
- `Lidstone.norm_lidstonePolyOne_sub_mainTerm_le`,
  `Lidstone.norm_lidstonePolyZero_sub_mainTerm_le`: Whittaker's $K = 1$ remainder bounds.
- `Lidstone.norm_lidstonePolyOne_le`, `Lidstone.norm_lidstonePolyZero_le`,
  `Lidstone.circleMaxNorm_lidstonePolyOne_le`, `Lidstone.circleMaxNorm_lidstonePolyZero_le`:
  pointwise and circle maximum norm upper bounds for $\Lambda_{2n, 1}$ and $\Lambda_{2n, 0}$.
- `Lidstone.whittaker_lidstone_interpolation_sufficient`,
  `Lidstone.whittaker_lidstone_interpolation_necessary`: sufficiency and necessity of convergence of
  $\sum_{n \ge 0} (-1)^n a_{2n}/\pi^{2n}$ and $\sum_{n \ge 0} (-1)^n b_{2n}/\pi^{2n}$ for the
  Lidstone interpolation series.
- `Lidstone.residue_zpow_mul_sinh_mul_coth`, `Lidstone.lidstonePolyZero_integral_formula`:
  simple-pole residue and contour integral representation of $\Lambda_{2n, 0}(z)$.

## Source correspondence

Corresponds to Section 7 (, lines 717–862) of
`arXiv:2303.04514v1`:
- `Prop:IntegralFormulaLidstone`, `\eqref{equation:residu}`:
  `residue_zpow_mul_sinh_div_sinh`, `lidstonePolyOne_integral_formula_of_lt`,
  `lidstonePolyOne_integral_formula`.
- `\eqref{Equation:MajorationLambdat1}`: `one_le_norm_sinh_of_norm_eq`,
  `norm_lidstonePolyOne_sub_mainTerm_le`, `norm_lidstonePolyZero_sub_mainTerm_le`.
- Whittaker interpolation theorem (`\eqref{Equation:LidstoneInterpolationSolution}`,
  lines 780–809): `whittaker_lidstone_interpolation_sufficient`,
  `whittaker_lidstone_interpolation_necessary`.
- `\eqref{Equation:BoundLambda}`: `norm_lidstonePolyOne_le`, `norm_lidstonePolyZero_le`,
  `circleMaxNorm_lidstonePolyOne_le`, `circleMaxNorm_lidstonePolyZero_le`.
- `Prop:IntegralFormula2`, `\eqref{equation:residupsi}`:
  `residue_zpow_mul_sinh_mul_coth`, `lidstonePolyZero_integral_formula`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_04514.Lidstone

open Complex Filter Metric PaperLib Set Topology
open scoped BigOperators

/-! ### Residues and contour integral formula for `Λ_{2n, 1}` -/

private lemma cosh_int_mul_pi_mul_I (k : ℤ) :
    Complex.cosh ((k : ℂ) * Real.pi * Complex.I) = (-1 : ℂ) ^ k := by
  rw [Complex.cosh_mul_I, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
    Real.cos_int_mul_pi k]
  cases k with
  | ofNat m => simp
  | negSucc m => simp [zpow_negSucc]

private lemma sinh_int_mul_pi_mul_I (k : ℤ) :
    Complex.sinh ((k : ℂ) * Real.pi * Complex.I) = 0 :=
  (sinh_eq_zero_iff _).mpr ⟨k, rfl⟩

private lemma deriv_sinh_int_mul_pi_mul_I (k : ℤ) :
    deriv Complex.sinh ((k : ℂ) * Real.pi * Complex.I) = (-1 : ℂ) ^ k := by
  rw [Complex.deriv_sinh, cosh_int_mul_pi_mul_I]

/-- Residue of $\zeta \mapsto \zeta^{-t - 1} \sinh(\zeta z) / \sinh(\zeta)$ at a nonzero pole
$\zeta = k \pi i$ ($k \in \mathbb{Z} \setminus \{0\}$):
$\mathrm{Res}_{k\pi i} = (-1)^k i^{-t} (k\pi)^{-t-1} \sin(k\pi z)$. -/
theorem residue_zpow_mul_sinh_div_sinh (t : ℤ) {k : ℤ} (hk : k ≠ 0) (z : ℂ) :
    TauCeti.Contour.residue
        (fun ζ : ℂ ↦ ζ ^ (-t - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ))
        ((k : ℂ) * Real.pi * Complex.I) =
      (-1 : ℂ) ^ k * Complex.I ^ (-t) * ((k : ℂ) * Real.pi) ^ (-t - 1) *
        Complex.sin ((k : ℂ) * Real.pi * z) := by
  let ζ₀ : ℂ := (k : ℂ) * Real.pi * Complex.I
  have hζ₀ : ζ₀ ≠ 0 := by
    dsimp [ζ₀]
    exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have heq : (fun ζ : ℂ ↦ ζ ^ (-t - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ)) =
      fun ζ : ℂ ↦ (ζ ^ (-t - 1) * Complex.sinh (ζ * z)) / Complex.sinh ζ := by
    funext ζ
    ring
  rw [heq]
  have hg : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ ^ (-t - 1) * Complex.sinh (ζ * z)) ζ₀ :=
    (analyticAt_id.zpow hζ₀).mul
      (Complex.analyticAt_sinh.comp (analyticAt_id.mul analyticAt_const))
  have hh0 : Complex.sinh ζ₀ = 0 := sinh_int_mul_pi_mul_I k
  have hh' : deriv Complex.sinh ζ₀ ≠ 0 := by
    rw [deriv_sinh_int_mul_pi_mul_I]
    exact zpow_ne_zero k (by norm_num)
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg Complex.analyticAt_sinh hh0 hh',
    deriv_sinh_int_mul_pi_mul_I]
  have hsinh : Complex.sinh (ζ₀ * z) = Complex.sin ((k : ℂ) * Real.pi * z) * Complex.I := by
    dsimp [ζ₀]
    rw [show (k : ℂ) * Real.pi * Complex.I * z = ((k : ℂ) * Real.pi * z) * Complex.I by ring,
      Complex.sinh_mul_I]
  have hzpow : ζ₀ ^ (-t - 1) = ((k : ℂ) * Real.pi) ^ (-t - 1) * Complex.I ^ (-t - 1) := by
    dsimp [ζ₀]
    exact mul_zpow ((k : ℂ) * Real.pi) Complex.I (-t - 1)
  have hzpowI : Complex.I ^ (-t - 1) * Complex.I = Complex.I ^ (-t) := by
    calc Complex.I ^ (-t - 1) * Complex.I
        = Complex.I ^ (-t - 1) * Complex.I ^ (1 : ℤ) := by rw [zpow_one]
      _ = Complex.I ^ ((-t - 1) + 1) := (zpow_add₀ Complex.I_ne_zero _ _).symm
      _ = Complex.I ^ (-t) := by ring_nf
  have hneg1 : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + k = 2 * k by ring, zpow_mul]
    simp
  rw [hsinh, hzpow, div_eq_mul_inv, hneg1]
  calc ((k : ℂ) * Real.pi) ^ (-t - 1) * Complex.I ^ (-t - 1) *
        (Complex.sin ((k : ℂ) * Real.pi * z) * Complex.I) * (-1 : ℂ) ^ k
      = (-1 : ℂ) ^ k * (Complex.I ^ (-t - 1) * Complex.I) *
          ((k : ℂ) * Real.pi) ^ (-t - 1) * Complex.sin ((k : ℂ) * Real.pi * z) := by ring
    _ = (-1 : ℂ) ^ k * Complex.I ^ (-t) * ((k : ℂ) * Real.pi) ^ (-t - 1) *
          Complex.sin ((k : ℂ) * Real.pi * z) := by rw [hzpowI]

/-- Integral formula for $\Lambda_{2n, 1}(z)$ on any circle $|\zeta| = R$ with
$K\pi < R < (K + 1)\pi$. -/
theorem lidstonePolyOne_integral_formula_of_lt {K : ℕ} {R : ℝ}
    (hKR : (K : ℝ) * Real.pi < R) (hRK : R < ((K + 1 : ℕ) : ℝ) * Real.pi)
    (n : ℕ) (z : ℂ) :
    (lidstonePolyOne n).eval z =
      (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) *
        (∑ k ∈ Finset.Icc 1 K,
          ((-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) *
            Complex.sin ((k : ℂ) * Real.pi * z)) +
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(0, R),
          ζ ^ (-(2 * n : ℤ) - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ)) := by
  let f : ℂ → ℂ := fun ζ ↦ ζ ^ (-(2 * n : ℤ) - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ)
  let p : ℤ → ℂ := fun k ↦ (k : ℂ) * Real.pi * Complex.I
  let S : Finset ℂ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).image p
  have hR_pos : 0 < R := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg K) Real.pi_pos.le) hKR
  have hp_inj : Function.Injective p := by
    intro a b hab
    have h1 : (a : ℂ) * ((Real.pi : ℂ) * Complex.I) = (b : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp [p] at hab
      linear_combination hab
    have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    exact Int.cast_injective (mul_right_cancel₀ hpiI h1)
  have hS_ball : (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) R := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    rcases hw with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    rw [Metric.mem_ball, dist_zero_right]
    have hk_abs : |(k : ℝ)| ≤ K := by
      have : |k| ≤ (K : ℤ) := abs_le.mpr ⟨hk.1, hk.2⟩
      exact_mod_cast this
    have hnorm : ‖p k‖ = |(k : ℝ)| * Real.pi := by
      dsimp [p]
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [hnorm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk_abs Real.pi_pos.le) hKR
  have hf_mero : MeromorphicOn f (Metric.closedBall (0 : ℂ) R) := by
    intro ζ _
    have h1 : MeromorphicAt (fun w : ℂ ↦ w ^ (-(2 * n : ℤ) - 1)) ζ :=
      MeromorphicAt.zpow (analyticAt_id.meromorphicAt) _
    have h2 : MeromorphicAt (fun w : ℂ ↦ Complex.sinh (w * z)) ζ :=
      (Complex.analyticAt_sinh.comp (analyticAt_id.mul analyticAt_const)).meromorphicAt
    have h3 : MeromorphicAt Complex.sinh ζ := Complex.analyticAt_sinh.meromorphicAt
    exact h1.mul (h2.fun_div h3)
  have hf_supp : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, meromorphicOrderAt f ζ < 0 → ζ ∈ S := by
    intro ζ hζ hord
    by_contra hnotS
    have hζ0 : ζ ≠ 0 := by
      intro h0
      subst h0
      apply hnotS
      exact Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [p]⟩
    have hsinh : Complex.sinh ζ ≠ 0 := by
      intro h0
      rcases (sinh_eq_zero_iff ζ).mp h0 with ⟨k, rfl⟩
      have hnorm : ‖(k : ℂ) * Real.pi * Complex.I‖ = |(k : ℝ)| * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hleR : |(k : ℝ)| * Real.pi ≤ R := by
        rw [← hnorm]
        simpa [Metric.mem_closedBall, dist_zero_right] using hζ
      have hlt_K1 : |k| < (K : ℤ) + 1 := by
        have hltR : |(k : ℝ)| * Real.pi < ((K + 1 : ℕ) : ℝ) * Real.pi := hleR.trans_lt hRK
        have hlt_real : |(k : ℝ)| < ((K + 1 : ℕ) : ℝ) :=
          (mul_lt_mul_iff_left₀ Real.pi_pos).mp hltR
        exact_mod_cast hlt_real
      have hk_le : |k| ≤ (K : ℤ) := Int.lt_add_one_iff.mp hlt_K1
      apply hnotS
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr (abs_le.mp hk_le), rfl⟩
    have han : AnalyticAt ℂ f ζ :=
      (analyticAt_id.zpow hζ0).mul
        ((Complex.analyticAt_sinh.comp (analyticAt_id.mul analyticAt_const)).div
          Complex.analyticAt_sinh hsinh)
    exact (han.meromorphicOrderAt_nonneg.not_gt) hord
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hR_pos S hf_mero hS_ball hf_supp
  have hres_zero : TauCeti.Contour.residue f 0 = (lidstonePolyOne n).eval z := by
    have hfg : f =ᶠ[𝓝[≠] 0]
        fun ζ : ℂ ↦ (ζ - 0) ^ (-(2 * n : ℤ) - 1) • lidstoneKernelOne ζ z := by
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      dsimp [f]
      rw [sub_zero, lidstoneKernelOne_of_ne_zero (mem_compl_singleton_iff.mp hζ)]
    have han : AnalyticAt ℂ (fun ζ : ℂ ↦ lidstoneKernelOne ζ z) 0 :=
      analyticAt_lidstoneKernelOne (by simpa using Real.pi_pos) z
    have hle : (-(2 * n : ℤ) - 1 : ℤ) ≤ -1 := by omega
    rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul hle han hfg,
      show (-1 - (-(2 * n : ℤ) - 1)).toNat = 2 * n by omega,
      smul_eq_mul, inv_mul_eq_div, iteratedDeriv_lidstoneKernelOne_zero_even z n]
  have hres_pair : ∀ k : ℕ, 1 ≤ k →
      TauCeti.Contour.residue f (p k) + TauCeti.Contour.residue f (p (-k)) =
        -((-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) *
          (((-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) *
            Complex.sin ((k : ℂ) * Real.pi * z))) := by
    intro k hk
    have hk_ne : (k : ℤ) ≠ 0 := by omega
    have hnk_ne : -(k : ℤ) ≠ 0 := by omega
    have hpos := residue_zpow_mul_sinh_div_sinh (2 * n : ℤ) hk_ne z
    have hneg := residue_zpow_mul_sinh_div_sinh (2 * n : ℤ) hnk_ne z
    have hI : Complex.I ^ (-(2 * n : ℤ)) = (-1 : ℂ) ^ n := by
      rw [show (-(2 * n : ℤ)) = (2 : ℤ) * (-n : ℤ) by ring, zpow_mul,
        show (Complex.I ^ (2 : ℤ)) = -1 by norm_num, zpow_neg, zpow_natCast]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsin_neg : Complex.sin (((-(k : ℤ) : ℤ) : ℂ) * Real.pi * z) =
        -Complex.sin ((k : ℂ) * Real.pi * z) := by
      rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_mul, Complex.sin_neg]
    have hkpi : ((k : ℂ) * Real.pi) ^ (-(2 * n : ℤ) - 1) =
        ((k : ℂ) ^ (2 * n + 1))⁻¹ * ((Real.pi : ℂ) ^ (2 * n + 1))⁻¹ := by
      rw [show (-(2 * n : ℤ) - 1) = -((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, mul_pow, mul_inv]
    have hnkpi : (((-(k : ℤ) : ℤ) : ℂ) * Real.pi) ^ (-(2 * n : ℤ) - 1) =
        -(((k : ℂ) * Real.pi) ^ (-(2 * n : ℤ) - 1)) := by
      have hodd : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [Int.cast_neg, Int.cast_natCast, neg_mul,
        show (-(2 * n : ℤ) - 1) = -((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, neg_pow, hodd, neg_one_mul, inv_neg, zpow_neg, zpow_natCast]
    have hm1_neg : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, zpow_natCast]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hm1_pos : (-1 : ℂ) ^ (k : ℤ) = -((-1 : ℂ) ^ (k + 1)) := by
      rw [zpow_natCast, pow_succ, mul_neg_one, neg_neg]
    dsimp only [f, p]
    change TauCeti.Contour.residue
          (fun ζ ↦ ζ ^ (-(2 * (n : ℤ)) - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ))
          (((k : ℤ) : ℂ) * Real.pi * Complex.I) +
        TauCeti.Contour.residue
          (fun ζ ↦ ζ ^ (-(2 * (n : ℤ)) - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ))
          (((-(k : ℤ) : ℤ) : ℂ) * Real.pi * Complex.I) = _
    rw [hpos, hneg, hI, Int.cast_natCast, hm1_neg, hnkpi, hsin_neg, hkpi, hm1_pos]
    ring
  have hS_sum : (∑ s ∈ S, TauCeti.Contour.residue f s) =
      TauCeti.Contour.residue f 0 +
        ∑ k ∈ Finset.Icc 1 K,
          (TauCeti.Contour.residue f (p k) + TauCeti.Contour.residue f (p (-k))) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hp_inj h)]
    have hsplit : Finset.Icc (-(K : ℤ)) (K : ℤ) =
        insert 0 (Finset.Icc (1 : ℤ) K ∪ (Finset.Icc (1 : ℤ) K).image Neg.neg) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hm
        rcases lt_trichotomy m 0 with hlt | rfl | hgt
        · right; right; exact ⟨-m, ⟨by omega, by omega⟩, by ring⟩
        · left; rfl
        · right; left; exact ⟨by omega, hm.2⟩
      · rintro (rfl | ⟨h1, h2⟩ | ⟨a, ⟨h1, h2⟩, rfl⟩) <;> constructor <;> omega
    have h0_notin : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) K ∪ (Finset.Icc (1 : ℤ) K).image Neg.neg := by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) K) ((Finset.Icc (1 : ℤ) K).image Neg.neg) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc, Finset.mem_image] at hm1 hm2
      omega
    rw [hsplit, Finset.sum_insert h0_notin, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h),
      show p 0 = 0 by simp [p], ← Finset.sum_add_distrib]
    congr 1
    have hnat : Finset.Icc (1 : ℤ) K = (Finset.Icc 1 K).image Int.ofNat := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Int.ofNat_eq_natCast]
      constructor
      · intro hm
        exact ⟨m.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hnat, Finset.sum_image (fun a _ b _ h ↦ Int.ofNat.inj h)]
    rfl
  rw [hS_sum, hres_zero] at hres_thm
  have hsum_pair :
      (∑ k ∈ Finset.Icc 1 K,
        (TauCeti.Contour.residue f (p k) + TauCeti.Contour.residue f (p (-k)))) =
      -((-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) *
        ∑ k ∈ Finset.Icc 1 K,
          ((-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) *
            Complex.sin ((k : ℂ) * Real.pi * z)) := by
    have hrew : (∑ k ∈ Finset.Icc 1 K,
        (TauCeti.Contour.residue f (p k) + TauCeti.Contour.residue f (p (-k)))) =
        ∑ k ∈ Finset.Icc 1 K,
          -((-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) *
            (((-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) *
              Complex.sin ((k : ℂ) * Real.pi * z))) :=
      Finset.sum_congr rfl fun k hk ↦ hres_pair k (Finset.mem_Icc.mp hk).1
    rw [hrew, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hsum_pair] at hres_thm
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv := congrArg ((2 * Real.pi * Complex.I)⁻¹ * ·) hres_thm
  dsimp only [f] at hdiv
  rw [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul] at hdiv
  linear_combination -hdiv

/-- **Contour integral formula for $\Lambda_{2n, 1}(z)$ (`Prop:IntegralFormulaLidstone`)**:
for every $z \in \mathbb{C}$, $n \in \mathbb{N}$ ($t = 2n$), and $K \in \mathbb{N}$,
$\Lambda_{2n, 1}(z) = (-1)^n \frac{2}{\pi^{2n + 1}} \sum_{k=1}^K \frac{(-1)^{k+1}}{k^{2n+1}}
\sin(k\pi z) + \frac{1}{2\pi i} \oint_{|\zeta| = (2K + 1)\pi/2}
\zeta^{-2n - 1} \frac{\sinh(\zeta z)}{\sinh(\zeta)} \,\mathrm{d}\zeta$. -/
theorem lidstonePolyOne_integral_formula (n K : ℕ) (z : ℂ) :
    (lidstonePolyOne n).eval z =
      (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) *
        (∑ k ∈ Finset.Icc 1 K,
          ((-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) *
            Complex.sin ((k : ℂ) * Real.pi * z)) +
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(0, ((2 * K + 1 : ℕ) : ℝ) * Real.pi / 2),
          ζ ^ (-(2 * n : ℤ) - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ)) := by
  have h1 : (K : ℝ) * Real.pi < ((2 * K + 1 : ℕ) : ℝ) * Real.pi / 2 := by
    push_cast
    nlinarith [Real.pi_pos]
  have h2 : ((2 * K + 1 : ℕ) : ℝ) * Real.pi / 2 < ((K + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast
    nlinarith [Real.pi_pos]
  exact lidstonePolyOne_integral_formula_of_lt h1 h2 n z

/-! ### Lower bound for `|sinh ζ|` on `|ζ| = 3π/2` and remainder estimates -/

private lemma normSq_sinh_eq (ζ : ℂ) :
    ‖Complex.sinh ζ‖ ^ 2 = (Real.sinh ζ.re) ^ 2 + (Real.sin ζ.im) ^ 2 := by
  have hζ : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  have hsinh_val : Complex.sinh ζ =
      (Real.sinh ζ.re * Real.cos ζ.im : ℝ) + (Real.cosh ζ.re * Real.sin ζ.im : ℝ) * Complex.I := by
    conv_lhs => rw [hζ, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hsinh_val]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  have hcs := Real.cos_sq_add_sin_sq ζ.im
  have hch : (Real.cosh ζ.re) ^ 2 - (Real.sinh ζ.re) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ζ.re
  nlinarith

private lemma abs_le_abs_sinh (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
    exact Real.self_le_sinh_iff.mpr hx
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [abs_of_nonpos hx, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx), ← Real.sinh_neg]
    exact Real.self_le_sinh_iff.mpr hnx

/-- Lower bound on the circle $|\zeta| = 3\pi / 2$: $|\sinh(\zeta)| \ge 1$. -/
theorem one_le_norm_sinh_of_norm_eq {ζ : ℂ} (hζ : ‖ζ‖ = 3 * Real.pi / 2) :
    1 ≤ ‖Complex.sinh ζ‖ := by
  suffices hsq : 1 ≤ ‖Complex.sinh ζ‖ ^ 2 by
    nlinarith [norm_nonneg (Complex.sinh ζ)]
  rw [normSq_sinh_eq]
  let x : ℝ := ζ.re
  let y : ℝ := ζ.im
  have hxy : x ^ 2 + y ^ 2 = (3 * Real.pi / 2) ^ 2 := by
    have hnormSq : Complex.normSq ζ = (3 * Real.pi / 2) ^ 2 := by
      rw [← Complex.sq_norm, hζ]
    simpa [Complex.normSq_apply, x, y, sq] using hnormSq
  by_cases hx : 1 ≤ |x|
  · have hsinh1 : 1 ≤ |Real.sinh x| := hx.trans (abs_le_abs_sinh x)
    have hsinh_sq : 1 ≤ (Real.sinh x) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sinh x)]
    linarith [sq_nonneg (Real.sin y)]
  · push Not at hx
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hy_gt : (16 : ℝ) < y ^ 2 := by
      have hx_sq : x ^ 2 < 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      nlinarith
    have hy_abs_gt : 4 < |y| := by
      by_contra hle
      push Not at hle
      have hsq_le : y ^ 2 ≤ 16 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg y]
      linarith
    have hy_abs_le : |y| ≤ 3 * Real.pi / 2 := by
      have hsq_le : |y| ^ 2 ≤ (3 * Real.pi / 2) ^ 2 := by
        rw [sq_abs]
        linarith [sq_nonneg x]
      nlinarith [abs_nonneg y, Real.pi_pos]
    let δ : ℝ := 3 * Real.pi / 2 - |y|
    have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hy_abs_le
    have hden_gt : 8 < 3 * Real.pi / 2 + |y| := by linarith
    have hδ_mul : δ * (3 * Real.pi / 2 + |y|) = x ^ 2 := by
      dsimp [δ]
      rw [show (3 * Real.pi / 2 - |y|) * (3 * Real.pi / 2 + |y|) =
        (3 * Real.pi / 2) ^ 2 - y ^ 2 by rw [← sq_abs y]; ring]
      linarith
    have hδ_le : δ ≤ x ^ 2 / 8 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hδ_nn]
    have hδ_sq_le : δ ^ 2 ≤ x ^ 2 := by
      have h1 : δ ^ 2 ≤ (x ^ 2 / 8) ^ 2 := pow_le_pow_left₀ hδ_nn hδ_le 2
      have hx_sq : x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      nlinarith [sq_nonneg x]
    have hsin_sq_eq : (Real.sin y) ^ 2 = (Real.cos δ) ^ 2 := by
      have habs : (Real.sin |y|) ^ 2 = (Real.sin y) ^ 2 := by
        rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]
        · rw [abs_of_nonpos hy0, Real.sin_neg, neg_sq]
      rw [← habs, show |y| = 3 * Real.pi / 2 - δ by dsimp [δ]; ring]
      have hsin_sub : Real.sin (3 * Real.pi / 2 - δ) = -Real.cos δ := by
        rw [show 3 * Real.pi / 2 - δ = (Real.pi - δ) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two, Real.cos_pi_sub]
      rw [hsin_sub, neg_sq]
    have hcos_ge : 1 - x ^ 2 ≤ (Real.cos δ) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq δ
      have hsin_le : (Real.sin δ) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs (Real.sin δ), ← sq_abs δ]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      linarith
    have hsinh_ge : x ^ 2 ≤ (Real.sinh x) ^ 2 := by
      rw [← sq_abs x, ← sq_abs (Real.sinh x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_sinh x) 2
    linarith

/-- First estimate of `\eqref{Equation:MajorationLambdat1}`: for $n \in \mathbb{N}$, $r \ge 0$,
and $z \in \mathbb{C}$ with $\|z\| \le r$,
$\left|\Lambda_{2n, 1}(z) - (-1)^n \frac{2}{\pi^{2n + 1}} \sin(\pi z)\right| \le
\left(\frac{2}{3\pi}\right)^{2n} \mathrm{e}^{3\pi r / 2}$. -/
theorem norm_lidstonePolyOne_sub_mainTerm_le {n : ℕ} {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(lidstonePolyOne n).eval z -
        (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) * Complex.sin (Real.pi * z)‖ ≤
      (2 / (3 * Real.pi)) ^ (2 * n) * Real.exp (3 * Real.pi * r / 2) := by
  let R : ℝ := 3 * Real.pi / 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hform := lidstonePolyOne_integral_formula n 1 z
  have hsum1 :
      (∑ k ∈ Finset.Icc (1 : ℕ) 1,
        ((-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) * Complex.sin ((k : ℂ) * Real.pi * z)) =
      Complex.sin (Real.pi * z) := by
    simp
  have hR_eq : (((2 * 1 + 1 : ℕ) : ℝ) * Real.pi / 2) = R := by
    norm_num [R]
  rw [hsum1, hR_eq] at hform
  have hdiff : (lidstonePolyOne n).eval z -
      (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) * Complex.sin (Real.pi * z) =
      (2 * Real.pi * Complex.I)⁻¹ •
        (∮ ζ in C(0, R), ζ ^ (-(2 * n : ℤ) - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ)) := by
    rw [hform, smul_eq_mul]
    ring
  rw [hdiff]
  have hbd : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      ‖ζ ^ (-(2 * n : ℤ) - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ)‖ ≤
        (2 / (3 * Real.pi)) ^ (2 * n + 1) * Real.exp (3 * Real.pi * r / 2) := by
    intro ζ hζ
    have hnormζ : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have hsinh1 : 1 ≤ ‖Complex.sinh ζ‖ := one_le_norm_sinh_of_norm_eq hnormζ
    have hsinh_z : ‖Complex.sinh (ζ * z)‖ ≤ Real.exp (3 * Real.pi * r / 2) := by
      have hexp : ∀ w : ℂ, ‖Complex.sinh w‖ ≤ Real.exp ‖w‖ := fun w ↦ by
        have hdef : Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 := rfl
        rw [hdef]
        have h1 : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
        have h2 : ‖Complex.exp (-w)‖ ≤ Real.exp ‖w‖ := by
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm (-w)).trans (by rw [norm_neg]))
        calc ‖(Complex.exp w - Complex.exp (-w)) / 2‖
            = ‖Complex.exp w - Complex.exp (-w)‖ / 2 := by
              rw [norm_div, Complex.norm_ofNat]
          _ ≤ (‖Complex.exp w‖ + ‖Complex.exp (-w)‖) / 2 := by
              gcongr; exact norm_sub_le _ _
          _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr
          _ = Real.exp ‖w‖ := by ring
      calc ‖Complex.sinh (ζ * z)‖ ≤ Real.exp ‖ζ * z‖ := hexp (ζ * z)
        _ = Real.exp (R * ‖z‖) := by rw [norm_mul, hnormζ]
        _ ≤ Real.exp (R * r) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hR_pos.le)
        _ = Real.exp (3 * Real.pi * r / 2) := by dsimp [R]; ring_nf
    have hdiv : ‖Complex.sinh (ζ * z) / Complex.sinh ζ‖ ≤ Real.exp (3 * Real.pi * r / 2) := by
      rw [norm_div]
      calc ‖Complex.sinh (ζ * z)‖ / ‖Complex.sinh ζ‖
          ≤ ‖Complex.sinh (ζ * z)‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hsinh1
        _ = ‖Complex.sinh (ζ * z)‖ := div_one _
        _ ≤ Real.exp (3 * Real.pi * r / 2) := hsinh_z
    have hzpow_norm : ‖ζ ^ (-(2 * n : ℤ) - 1)‖ = (2 / (3 * Real.pi)) ^ (2 * n + 1) := by
      rw [norm_zpow, hnormζ, show (-(2 * n : ℤ) - 1) = -((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, ← inv_pow]
      dsimp [R]
      rw [inv_div]
    rw [norm_mul, hzpow_norm]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le hbd
  calc ‖(2 * Real.pi * Complex.I)⁻¹ •
          (∮ ζ in C(0, R), ζ ^ (-(2 * n : ℤ) - 1) * (Complex.sinh (ζ * z) / Complex.sinh ζ))‖
      ≤ R * ((2 / (3 * Real.pi)) ^ (2 * n + 1) * Real.exp (3 * Real.pi * r / 2)) := hci
    _ = (2 / (3 * Real.pi)) ^ (2 * n) * Real.exp (3 * Real.pi * r / 2) := by
        dsimp [R]
        rw [pow_succ']
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]

/-- Second estimate of `\eqref{Equation:MajorationLambdat1}`: for $n \in \mathbb{N}$, $r \ge 0$,
and $z \in \mathbb{C}$ with $\|z\| \le r$,
$\left|\Lambda_{2n, 0}(z) - (-1)^n \frac{2}{\pi^{2n + 1}} \sin(\pi z)\right| \le
\mathrm{e}^{3\pi / 2} \left(\frac{2}{3\pi}\right)^{2n} \mathrm{e}^{3\pi r / 2}$. -/
theorem norm_lidstonePolyZero_sub_mainTerm_le {n : ℕ} {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(lidstonePolyZero n).eval z -
        (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) * Complex.sin (Real.pi * z)‖ ≤
      Real.exp (3 * Real.pi / 2) * (2 / (3 * Real.pi)) ^ (2 * n) *
        Real.exp (3 * Real.pi * r / 2) := by
  have h1z : ‖1 - z‖ ≤ r + 1 :=
    (norm_sub_le 1 z).trans (by rw [norm_one]; linarith)
  have hsin : Complex.sin (Real.pi * (1 - z)) = Complex.sin (Real.pi * z) := by
    rw [mul_sub, mul_one, Complex.sin_pi_sub]
  have hbound := norm_lidstonePolyOne_sub_mainTerm_le (n := n) (r := r + 1) h1z
  rw [← lidstonePolyZero_eval_eq_one_sub n z, hsin] at hbound
  calc ‖(lidstonePolyZero n).eval z -
          (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) * Complex.sin (Real.pi * z)‖
      ≤ (2 / (3 * Real.pi)) ^ (2 * n) * Real.exp (3 * Real.pi * (r + 1) / 2) := hbound
    _ = Real.exp (3 * Real.pi / 2) * (2 / (3 * Real.pi)) ^ (2 * n) *
          Real.exp (3 * Real.pi * r / 2) := by
        rw [show 3 * Real.pi * (r + 1) / 2 = 3 * Real.pi / 2 + 3 * Real.pi * r / 2 by ring,
          Real.exp_add]
        ring

/-! ### Global bounds `\eqref{Equation:BoundLambda}` -/

private lemma norm_sin_pi_mul_le {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (3 * Real.pi * r / 2) := by
  have hexp : ∀ w : ℂ, ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := fun w ↦ by
    rw [Complex.sin]
    have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr
        ((Complex.re_le_norm (w * Complex.I)).trans (by rw [norm_mul, Complex.norm_I, mul_one]))
    have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr
        ((Complex.re_le_norm (-w * Complex.I)).trans
          (by rw [norm_mul, norm_neg, Complex.norm_I, mul_one]))
    calc ‖(Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2‖
        = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ * 1 / 2 := by
          rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat]
      _ ≤ (‖Complex.exp (-w * Complex.I)‖ + ‖Complex.exp (w * Complex.I)‖) / 2 := by
          rw [mul_one]
          gcongr
          exact norm_sub_le _ _
      _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr
      _ = Real.exp ‖w‖ := by ring
  calc ‖Complex.sin (Real.pi * z)‖
      ≤ Real.exp ‖(Real.pi : ℂ) * z‖ := hexp _
    _ = Real.exp (Real.pi * ‖z‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ Real.exp (3 * Real.pi * r / 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [Real.pi_pos]

private lemma norm_mainTerm_le {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖(-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) * Complex.sin (Real.pi * z)‖ ≤
      Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2) := by
  have hnorm_pref : ‖(-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1))‖ =
      (2 / Real.pi) * Real.pi ^ (-(2 * n : ℤ)) := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, Complex.norm_ofNat,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show -(2 * n : ℤ) = -((2 * n : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_succ]
    field_simp [Real.pi_ne_zero]
  have h2pi : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    exact Real.two_le_pi
  rw [norm_mul, hnorm_pref]
  calc (2 / Real.pi) * Real.pi ^ (-(2 * n : ℤ)) * ‖Complex.sin (Real.pi * z)‖
      ≤ (1 * Real.pi ^ (-(2 * n : ℤ))) * Real.exp (3 * Real.pi * r / 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h2pi (by positivity))
          (norm_sin_pi_mul_le hr hz) (norm_nonneg _) (by positivity)
    _ = Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2) := by rw [one_mul]

/-- Pointwise norm bound from `\eqref{Equation:BoundLambda}`: for $n \in \mathbb{N}$, $r \ge 0$,
and $\|z\| \le r$, $|\Lambda_{2n, 1}(z)| \le 2 \pi^{-2n} \mathrm{e}^{3\pi r / 2}$. -/
theorem norm_lidstonePolyOne_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(lidstonePolyOne n).eval z‖ ≤
      2 * Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2) := by
  let main : ℂ := (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) * Complex.sin (Real.pi * z)
  have htri : ‖(lidstonePolyOne n).eval z‖ ≤ ‖(lidstonePolyOne n).eval z - main‖ + ‖main‖ := by
    calc ‖(lidstonePolyOne n).eval z‖ = ‖((lidstonePolyOne n).eval z - main) + main‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖(lidstonePolyOne n).eval z - main‖ + ‖main‖ := norm_add_le _ _
  have h1 : ‖(lidstonePolyOne n).eval z - main‖ ≤
      Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2) := by
    have hsub := norm_lidstonePolyOne_sub_mainTerm_le (n := n) hz
    have hpow : (2 / (3 * Real.pi)) ^ (2 * n) ≤ Real.pi ^ (-(2 * n : ℤ)) := by
      rw [div_pow, mul_pow, show -(2 * n : ℤ) = -((2 * n : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, inv_eq_one_div]
      have h23 : (2 : ℝ) ^ (2 * n) ≤ 3 ^ (2 * n) := by gcongr; norm_num
      rw [div_le_div_iff₀ (mul_pos (by positivity) (pow_pos Real.pi_pos _)) (pow_pos Real.pi_pos _)]
      nlinarith [pow_pos Real.pi_pos (2 * n)]
    exact hsub.trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
  have h2 : ‖main‖ ≤ Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2) :=
    norm_mainTerm_le hr hz n
  linarith

/-- Pointwise norm bound from `\eqref{Equation:BoundLambda}`: for $n \in \mathbb{N}$, $r \ge 0$,
and $\|z\| \le r$,
$|\Lambda_{2n, 0}(z)| \le 2 \mathrm{e}^{3\pi / 2} \pi^{-2n} \mathrm{e}^{3\pi r / 2}$. -/
theorem norm_lidstonePolyZero_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(lidstonePolyZero n).eval z‖ ≤
      2 * Real.exp (3 * Real.pi / 2) * Real.pi ^ (-(2 * n : ℤ)) *
        Real.exp (3 * Real.pi * r / 2) := by
  let main : ℂ := (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) * Complex.sin (Real.pi * z)
  have htri : ‖(lidstonePolyZero n).eval z‖ ≤ ‖(lidstonePolyZero n).eval z - main‖ + ‖main‖ := by
    calc ‖(lidstonePolyZero n).eval z‖ = ‖((lidstonePolyZero n).eval z - main) + main‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖(lidstonePolyZero n).eval z - main‖ + ‖main‖ := norm_add_le _ _
  have h1 : ‖(lidstonePolyZero n).eval z - main‖ ≤
      Real.exp (3 * Real.pi / 2) * Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2) := by
    have hsub := norm_lidstonePolyZero_sub_mainTerm_le (n := n) hz
    have hpow : (2 / (3 * Real.pi)) ^ (2 * n) ≤ Real.pi ^ (-(2 * n : ℤ)) := by
      rw [div_pow, mul_pow, show -(2 * n : ℤ) = -((2 * n : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, inv_eq_one_div]
      have h23 : (2 : ℝ) ^ (2 * n) ≤ 3 ^ (2 * n) := by gcongr; norm_num
      rw [div_le_div_iff₀ (mul_pos (by positivity) (pow_pos Real.pi_pos _)) (pow_pos Real.pi_pos _)]
      nlinarith [pow_pos Real.pi_pos (2 * n)]
    calc ‖(lidstonePolyZero n).eval z - main‖
        ≤ Real.exp (3 * Real.pi / 2) * (2 / (3 * Real.pi)) ^ (2 * n) *
            Real.exp (3 * Real.pi * r / 2) := hsub
      _ ≤ Real.exp (3 * Real.pi / 2) * Real.pi ^ (-(2 * n : ℤ)) *
            Real.exp (3 * Real.pi * r / 2) := by
          gcongr
  have hexp1 : 1 ≤ Real.exp (3 * Real.pi / 2) := Real.one_le_exp (by positivity)
  have h2 : ‖main‖ ≤
      Real.exp (3 * Real.pi / 2) * Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2) := by
    calc ‖main‖ ≤ 1 * (Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2)) := by
            rw [one_mul]
            exact norm_mainTerm_le hr hz n
      _ ≤ Real.exp (3 * Real.pi / 2) *
            (Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2)) :=
            mul_le_mul_of_nonneg_right hexp1 (by positivity)
      _ = Real.exp (3 * Real.pi / 2) * Real.pi ^ (-(2 * n : ℤ)) *
            Real.exp (3 * Real.pi * r / 2) := by ring
  linarith

/-- First circle maximum norm bound of `\eqref{Equation:BoundLambda}`: for $n \in \mathbb{N}$ and
$r \ge 0$, $|\Lambda_{2n, 1}|_r \le 2 \pi^{-2n} \mathrm{e}^{3\pi r / 2}$. -/
theorem circleMaxNorm_lidstonePolyOne_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Complex.circleMaxNorm (fun z ↦ (lidstonePolyOne n).eval z) 0 r ≤
      2 * Real.pi ^ (-(2 * n : ℤ)) * Real.exp (3 * Real.pi * r / 2) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (lidstonePolyOne n).eval z) (Metric.sphere 0 r) :=
    (lidstonePolyOne n).differentiable.continuous.continuousOn
  refine (Complex.circleMaxNorm_le_iff hr hcont).mpr fun z hz ↦ ?_
  exact norm_lidstonePolyOne_le hr (by rw [mem_sphere_zero_iff_norm.mp hz])

/-- Second circle maximum norm bound of `\eqref{Equation:BoundLambda}`: for $n \in \mathbb{N}$ and
$r \ge 0$, $|\Lambda_{2n, 0}|_r \le 2 \mathrm{e}^{3\pi / 2} \pi^{-2n} \mathrm{e}^{3\pi r / 2}$. -/
theorem circleMaxNorm_lidstonePolyZero_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Complex.circleMaxNorm (fun z ↦ (lidstonePolyZero n).eval z) 0 r ≤
      2 * Real.exp (3 * Real.pi / 2) * Real.pi ^ (-(2 * n : ℤ)) *
        Real.exp (3 * Real.pi * r / 2) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (lidstonePolyZero n).eval z) (Metric.sphere 0 r) :=
    (lidstonePolyZero n).differentiable.continuous.continuousOn
  refine (Complex.circleMaxNorm_le_iff hr hcont).mpr fun z hz ↦ ?_
  exact norm_lidstonePolyZero_le hr (by rw [mem_sphere_zero_iff_norm.mp hz])

/-! ### Whittaker's solution of the Lidstone interpolation problem -/

private lemma tendsto_zero_of_partialSum_tendsto {u : ℕ → ℂ} {L : ℂ}
    (h : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u k) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 0) := by
  have hshift : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), u k) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hdiff := hshift.sub h
  rw [sub_self] at hdiff
  refine hdiff.congr fun N ↦ ?_
  rw [Finset.sum_range_succ, add_sub_cancel_left]

private lemma tendstoUniformlyOn_partialSum_mul_of_bdd {u : ℕ → ℂ} {L : ℂ}
    (hu : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u k) atTop (𝓝 L))
    {φ : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hφ : ContinuousOn φ K) :
    TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range N, u k * φ z)
      (fun z : ℂ ↦ L * φ z) atTop K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨C, hC⟩ := hK.bddAbove_image hφ.norm
    let C₁ : ℝ := max C 1
    have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu (ε / C₁) (div_pos hε hC₁)
    rw [eventually_atTop]
    refine ⟨N₀, fun N hN z hz ↦ ?_⟩
    have hφ_le : ‖φ z‖ ≤ C₁ := (hC ⟨z, hz, rfl⟩).trans (le_max_left C 1)
    have hsum_eq : (∑ k ∈ Finset.range N, u k * φ z) = (∑ k ∈ Finset.range N, u k) * φ z :=
      (Finset.sum_mul _ _ _).symm
    rw [dist_eq_norm, hsum_eq, ← sub_mul, norm_mul, norm_sub_rev]
    calc ‖(∑ k ∈ Finset.range N, u k) - L‖ * ‖φ z‖
        ≤ ‖(∑ k ∈ Finset.range N, u k) - L‖ * C₁ :=
          mul_le_mul_of_nonneg_left hφ_le (norm_nonneg _)
      _ < (ε / C₁) * C₁ := by
          have hdist : ‖(∑ k ∈ Finset.range N, u k) - L‖ < ε / C₁ := by
            simpa [dist_eq_norm] using hN₀ N hN
          exact mul_lt_mul_of_pos_right hdist hC₁
      _ = ε := div_mul_cancel₀ ε hC₁.ne'
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    simp [TendstoUniformlyOn]

private lemma lidstonePolyOne_split_term (b : ℕ → ℂ) (k : ℕ) (z : ℂ) :
    b k * (lidstonePolyOne k).eval z =
      ((-1 : ℂ) ^ k * b k / (Real.pi : ℂ) ^ (2 * k)) *
        ((2 / (Real.pi : ℂ)) * Complex.sin (Real.pi * z) +
          (-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) *
            ((lidstonePolyOne k).eval z -
              (-1 : ℂ) ^ k * (2 / (Real.pi : ℂ) ^ (2 * k + 1)) * Complex.sin (Real.pi * z))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi2 : (Real.pi : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hpi
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hinner :
      (2 / (Real.pi : ℂ)) * Complex.sin (Real.pi * z) +
        (-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) *
          ((lidstonePolyOne k).eval z -
            (-1 : ℂ) ^ k * (2 / (Real.pi : ℂ) ^ (2 * k + 1)) * Complex.sin (Real.pi * z)) =
      (-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) * (lidstonePolyOne k).eval z := by
    have hmul :
        (-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) *
          ((-1 : ℂ) ^ k * (2 / (Real.pi : ℂ) ^ (2 * k + 1)) * Complex.sin (Real.pi * z)) =
        (2 / (Real.pi : ℂ)) * Complex.sin (Real.pi * z) := by
      calc (-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) *
            ((-1 : ℂ) ^ k * (2 / (Real.pi : ℂ) ^ (2 * k + 1)) * Complex.sin (Real.pi * z))
          = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
              ((Real.pi : ℂ) ^ (2 * k) * (2 / ((Real.pi : ℂ) ^ (2 * k) * Real.pi))) *
              Complex.sin (Real.pi * z) := by rw [pow_succ]; ring
        _ = 1 * (2 / (Real.pi : ℂ)) * Complex.sin (Real.pi * z) := by
              rw [hsign]; congr 1; field_simp [hpi, hpi2]
        _ = (2 / (Real.pi : ℂ)) * Complex.sin (Real.pi * z) := by rw [one_mul]
    rw [mul_sub, hmul]
    ring
  rw [hinner]
  calc b k * (lidstonePolyOne k).eval z
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (b k * (lidstonePolyOne k).eval z) := by
          rw [hsign, one_mul]
    _ = ((-1 : ℂ) ^ k * b k / (Real.pi : ℂ) ^ (2 * k)) *
          ((-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) * (lidstonePolyOne k).eval z) := by
          field_simp [hpi2]

private lemma norm_lidstoneRemainder_le (k : ℕ) {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) *
        ((lidstonePolyOne k).eval z -
          (-1 : ℂ) ^ k * (2 / (Real.pi : ℂ) ^ (2 * k + 1)) * Complex.sin (Real.pi * z))‖ ≤
      (4 / 9 : ℝ) ^ k * Real.exp (3 * Real.pi * r / 2) := by
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hmaj := norm_lidstonePolyOne_sub_mainTerm_le (n := k) hz
  have hmul : Real.pi ^ (2 * k) * (2 / (3 * Real.pi)) ^ (2 * k) = (4 / 9 : ℝ) ^ k := by
    rw [div_pow, mul_pow, ← mul_div_assoc, mul_comm (Real.pi ^ (2 * k)),
      mul_div_mul_right _ _ (pow_ne_zero _ Real.pi_ne_zero), pow_mul, pow_mul, ← div_pow]
    norm_num
  calc Real.pi ^ (2 * k) * ‖(lidstonePolyOne k).eval z -
          (-1 : ℂ) ^ k * (2 / (Real.pi : ℂ) ^ (2 * k + 1)) * Complex.sin (Real.pi * z)‖
      ≤ Real.pi ^ (2 * k) * ((2 / (3 * Real.pi)) ^ (2 * k) * Real.exp (3 * Real.pi * r / 2)) :=
        mul_le_mul_of_nonneg_left hmaj (pow_nonneg Real.pi_pos.le _)
    _ = (4 / 9 : ℝ) ^ k * Real.exp (3 * Real.pi * r / 2) := by rw [← mul_assoc, hmul]

private lemma tendstoLocallyUniformlyOn_one_series_of_partialSum {b : ℕ → ℂ} {B : ℂ}
    (hb : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℂ) ^ k * b k / (Real.pi : ℂ) ^ (2 * k)) atTop (𝓝 B)) :
    ∃ f₁ : ℂ → ℂ, Differentiable ℂ f₁ ∧
      TendstoLocallyUniformlyOn
        (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range N, b k * (lidstonePolyOne k).eval z)
        f₁ atTop Set.univ := by
  let u : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * b k / (Real.pi : ℂ) ^ (2 * k)
  let R₁ : ℕ → ℂ → ℂ := fun k z ↦
    (-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) *
      ((lidstonePolyOne k).eval z -
        (-1 : ℂ) ^ k * (2 / (Real.pi : ℂ) ^ (2 * k + 1)) * Complex.sin (Real.pi * z))
  let φ : ℂ → ℂ := fun z ↦ (2 / (Real.pi : ℂ)) * Complex.sin (Real.pi * z)
  have hsplit_term : ∀ k z, b k * (lidstonePolyOne k).eval z = u k * φ z + u k * R₁ k z :=
    fun k z ↦ (lidstonePolyOne_split_term b k z).trans (mul_add _ _ _)
  obtain ⟨M, hM⟩ := (tendsto_zero_of_partialSum_tendsto hb).norm.bddAbove_range
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hterm_bd : ∀ (r : ℝ) (k : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) r →
      ‖u k * R₁ k z‖ ≤ (M₀ * Real.exp (3 * Real.pi * r / 2)) * (4 / 9 : ℝ) ^ k := by
    intro r k z hz
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    have hu_le : ‖u k‖ ≤ M₀ := (hM ⟨k, rfl⟩).trans (le_max_left M 0)
    have hR₁_le := norm_lidstoneRemainder_le k hzr
    rw [norm_mul]
    calc ‖u k‖ * ‖R₁ k z‖
        ≤ M₀ * ((4 / 9 : ℝ) ^ k * Real.exp (3 * Real.pi * r / 2)) :=
          mul_le_mul hu_le hR₁_le (norm_nonneg _) hM₀_nn
      _ = (M₀ * Real.exp (3 * Real.pi * r / 2)) * (4 / 9 : ℝ) ^ k := by ring
  let g : ℂ → ℂ := fun z ↦ B * φ z + ∑' k : ℕ, u k * R₁ k z
  have hloc : TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range N, b k * (lidstonePolyOne k).eval z)
      g atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let w : ℕ → ℝ := fun k ↦ (M₀ * Real.exp (3 * Real.pi * r / 2)) * (4 / 9 : ℝ) ^ k
    have hw : Summable w :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hφ_cont : ContinuousOn φ K :=
      ((Complex.continuous_sin.comp
        (continuous_const.mul continuous_id)).const_mul _).continuousOn
    have ht1 : TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range N, u k * φ z)
        (fun z : ℂ ↦ B * φ z) atTop K :=
      tendstoUniformlyOn_partialSum_mul_of_bdd hb hK hφ_cont
    have ht2 : TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range N, u k * R₁ k z)
        (fun z : ℂ ↦ ∑' k : ℕ, u k * R₁ k z) atTop K :=
      tendstoUniformlyOn_tsum_nat hw fun k z hz ↦ hterm_bd r k z (hr hz)
    have hadd := ht1.add ht2
    refine hadd.congr (Eventually.of_forall fun N z _ ↦ ?_)
    change (∑ k ∈ Finset.range N, u k * φ z) + (∑ k ∈ Finset.range N, u k * R₁ k z) =
      ∑ k ∈ Finset.range N, b k * (lidstonePolyOne k).eval z
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (hsplit_term k z).symm
  have hg_diff : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    refine hloc.differentiableOn ?_ isOpen_univ
    filter_upwards with N
    refine DifferentiableOn.fun_sum fun k _ ↦ ?_
    exact (((lidstonePolyOne k).differentiable).const_mul _).differentiableOn
  exact ⟨g, hg_diff, hloc⟩

private lemma tendstoLocallyUniformlyOn_zero_series_of_partialSum {a : ℕ → ℂ} {A : ℂ}
    (ha : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℂ) ^ k * a k / (Real.pi : ℂ) ^ (2 * k)) atTop (𝓝 A)) :
    ∃ f₀ : ℂ → ℂ, Differentiable ℂ f₀ ∧
      TendstoLocallyUniformlyOn
        (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range N, a k * (lidstonePolyZero k).eval z)
        f₀ atTop Set.univ := by
  obtain ⟨g, hg_diff, hg_loc⟩ := tendstoLocallyUniformlyOn_one_series_of_partialSum ha
  refine ⟨fun z ↦ g (1 - z), hg_diff.comp ((differentiable_const 1).sub differentiable_id), ?_⟩
  have hcomp := hg_loc.comp (t := Set.univ) (fun z : ℂ ↦ 1 - z) (mapsTo_univ _ _)
    (continuous_const.sub continuous_id).continuousOn
  refine hcomp.congr fun N z _ ↦ ?_
  dsimp only [Function.comp_def]
  simp_rw [lidstonePolyZero_eval_eq_one_sub]

private lemma tendsto_iteratedDeriv_locallyUniform {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ N : ℕ, Differentiable ℂ (F N))
    (hloc : TendstoLocallyUniformlyOn F f atTop Set.univ) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun N : ℕ ↦ iteratedDeriv m (F N))
      (iteratedDeriv m f) atTop Set.univ := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hloc
  | succ m ih =>
    have hdiff : ∀ᶠ N : ℕ in atTop, DifferentiableOn ℂ (iteratedDeriv m (F N)) Set.univ :=
      Eventually.of_forall fun N ↦
        (((hF N).contDiff (n := ⊤)).differentiable_iteratedDeriv m (by simp)).differentiableOn
    have hderiv := ih.deriv hdiff isOpen_univ
    refine (hderiv.congr fun N z _ ↦ ?_).congr_right fun z _ ↦
      congrFun iteratedDeriv_succ.symm z
    exact congrFun iteratedDeriv_succ.symm z

/-- **Whittaker's interpolation theorem (sufficiency)**: if
$\sum_{k = 0}^{\infty} (-1)^k a_{2k} / \pi^{2k}$ and
$\sum_{k = 0}^{\infty} (-1)^k b_{2k} / \pi^{2k}$ converge, then the two series
$\sum_{k = 0}^{\infty} a_{2k} \Lambda_{2k, 0}(z)$ and
$\sum_{k = 0}^{\infty} b_{2k} \Lambda_{2k, 1}(z)$ (and hence their sum) converge uniformly on
every compact subset of $\mathbb{C}$ to an entire function $f$ satisfying
$f^{(2j)}(0) = a_{2j}$ and $f^{(2j)}(1) = b_{2j}$ for all $j \in \mathbb{N}$. -/
theorem whittaker_lidstone_interpolation_sufficient {a b : ℕ → ℂ}
    (ha : ∃ A : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℂ) ^ k * a k / (Real.pi : ℂ) ^ (2 * k)) atTop (𝓝 A))
    (hb : ∃ B : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℂ) ^ k * b k / (Real.pi : ℂ) ^ (2 * k)) atTop (𝓝 B)) :
    ∃ f₀ f₁ : ℂ → ℂ,
      Differentiable ℂ f₀ ∧ Differentiable ℂ f₁ ∧
      (∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range N, a k * (lidstonePolyZero k).eval z)
          f₀ atTop K ∧
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range N, b k * (lidstonePolyOne k).eval z)
          f₁ atTop K ∧
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦
            ∑ k ∈ Finset.range N, a k * (lidstonePolyZero k).eval z +
            ∑ k ∈ Finset.range N, b k * (lidstonePolyOne k).eval z)
          (fun z ↦ f₀ z + f₁ z) atTop K) ∧
      (∀ j : ℕ,
        iteratedDeriv (2 * j) (fun z ↦ f₀ z + f₁ z) 0 = a j ∧
        iteratedDeriv (2 * j) (fun z ↦ f₀ z + f₁ z) 1 = b j) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  obtain ⟨f₀, hf₀_diff, hf₀_loc⟩ := tendstoLocallyUniformlyOn_zero_series_of_partialSum hA
  obtain ⟨f₁, hf₁_diff, hf₁_loc⟩ := tendstoLocallyUniformlyOn_one_series_of_partialSum hB
  let S : ℕ → ℂ → ℂ := fun N z ↦
    ∑ k ∈ Finset.range N, a k * (lidstonePolyZero k).eval z +
    ∑ k ∈ Finset.range N, b k * (lidstonePolyOne k).eval z
  have hS_diff : ∀ N : ℕ, Differentiable ℂ (S N) := fun N ↦
    (Differentiable.fun_sum fun k _ ↦ (lidstonePolyZero k).differentiable.const_mul _).add
      (Differentiable.fun_sum fun k _ ↦ (lidstonePolyOne k).differentiable.const_mul _)
  have hS_loc : TendstoLocallyUniformlyOn S (fun z ↦ f₀ z + f₁ z) atTop Set.univ :=
    hf₀_loc.add hf₁_loc
  refine ⟨f₀, f₁, hf₀_diff, hf₁_diff, fun K hK ↦ ?_, fun j ↦ ?_⟩
  · have ht0 := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hf₀_loc)
      K (Set.subset_univ K) hK
    have ht1 := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hf₁_loc)
      K (Set.subset_univ K) hK
    exact ⟨ht0, ht1, ht0.add ht1⟩
  · have ht_deriv0 :=
      (tendsto_iteratedDeriv_locallyUniform hS_diff hS_loc (2 * j)).tendsto_at (Set.mem_univ 0)
    have ht_deriv1 :=
      (tendsto_iteratedDeriv_locallyUniform hS_diff hS_loc (2 * j)).tendsto_at (Set.mem_univ 1)
    have hS_deriv_eq : ∀ N : ℕ, j < N →
        iteratedDeriv (2 * j) (S N) 0 = a j ∧ iteratedDeriv (2 * j) (S N) 1 = b j := by
      intro N hjN
      have hcd₀ : ∀ k ∈ Finset.range N,
          ContDiffAt ℂ (2 * j) (fun z ↦ a k * (lidstonePolyZero k).eval z) 0 := fun k _ ↦
        (((lidstonePolyZero k).differentiable.const_mul _).contDiff.contDiffAt.of_le
          (by exact_mod_cast le_top))
      have hcd₁ : ∀ k ∈ Finset.range N,
          ContDiffAt ℂ (2 * j) (fun z ↦ b k * (lidstonePolyOne k).eval z) 0 := fun k _ ↦
        (((lidstonePolyOne k).differentiable.const_mul _).contDiff.contDiffAt.of_le
          (by exact_mod_cast le_top))
      have hcd₀' : ∀ k ∈ Finset.range N,
          ContDiffAt ℂ (2 * j) (fun z ↦ a k * (lidstonePolyZero k).eval z) 1 := fun k _ ↦
        (((lidstonePolyZero k).differentiable.const_mul _).contDiff.contDiffAt.of_le
          (by exact_mod_cast le_top))
      have hcd₁' : ∀ k ∈ Finset.range N,
          ContDiffAt ℂ (2 * j) (fun z ↦ b k * (lidstonePolyOne k).eval z) 1 := fun k _ ↦
        (((lidstonePolyOne k).differentiable.const_mul _).contDiff.contDiffAt.of_le
          (by exact_mod_cast le_top))
      have hS₀ : Differentiable ℂ
          (fun z ↦ ∑ k ∈ Finset.range N, a k * (lidstonePolyZero k).eval z) :=
        Differentiable.fun_sum fun k _ ↦ (lidstonePolyZero k).differentiable.const_mul _
      have hS₁ : Differentiable ℂ
          (fun z ↦ ∑ k ∈ Finset.range N, b k * (lidstonePolyOne k).eval z) :=
        Differentiable.fun_sum fun k _ ↦ (lidstonePolyOne k).differentiable.const_mul _
      constructor
      · have hadd : iteratedDeriv (2 * j) (S N) 0 =
            iteratedDeriv (2 * j) (fun z ↦ ∑ k ∈ Finset.range N,
              a k * (lidstonePolyZero k).eval z) 0 +
            iteratedDeriv (2 * j) (fun z ↦ ∑ k ∈ Finset.range N,
              b k * (lidstonePolyOne k).eval z) 0 :=
          iteratedDeriv_fun_add ((hS₀.contDiff.contDiffAt).of_le (by exact_mod_cast le_top))
            ((hS₁.contDiff.contDiffAt).of_le (by exact_mod_cast le_top))
        rw [hadd, iteratedDeriv_fun_sum hcd₀, iteratedDeriv_fun_sum hcd₁]
        simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_even_lidstonePolyZero_eval_zero,
          iteratedDeriv_even_lidstonePolyOne_eval_zero, mul_zero, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [hkj.symm]
        · intro hj_not
          exact absurd (Finset.mem_range.mpr hjN) hj_not
      · have hadd : iteratedDeriv (2 * j) (S N) 1 =
            iteratedDeriv (2 * j) (fun z ↦ ∑ k ∈ Finset.range N,
              a k * (lidstonePolyZero k).eval z) 1 +
            iteratedDeriv (2 * j) (fun z ↦ ∑ k ∈ Finset.range N,
              b k * (lidstonePolyOne k).eval z) 1 :=
          iteratedDeriv_fun_add ((hS₀.contDiff.contDiffAt).of_le (by exact_mod_cast le_top))
            ((hS₁.contDiff.contDiffAt).of_le (by exact_mod_cast le_top))
        rw [hadd, iteratedDeriv_fun_sum hcd₀', iteratedDeriv_fun_sum hcd₁']
        simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_even_lidstonePolyZero_eval_one,
          iteratedDeriv_even_lidstonePolyOne_eval_one, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [hkj.symm]
        · intro hj_not
          exact absurd (Finset.mem_range.mpr hjN) hj_not
    have hev0 : ∀ᶠ N : ℕ in atTop, iteratedDeriv (2 * j) (S N) 0 = a j :=
      eventually_atTop.mpr ⟨j + 1, fun N hN ↦ (hS_deriv_eq N hN).1⟩
    have hev1 : ∀ᶠ N : ℕ in atTop, iteratedDeriv (2 * j) (S N) 1 = b j :=
      eventually_atTop.mpr ⟨j + 1, fun N hN ↦ (hS_deriv_eq N hN).2⟩
    exact ⟨tendsto_nhds_unique (ht_deriv0.congr' hev0) tendsto_const_nhds,
      tendsto_nhds_unique (ht_deriv1.congr' hev1) tendsto_const_nhds⟩

private lemma partialSum_one_series_conv_iff {b : ℕ → ℂ} {z : ℂ}
    (hz : z ∉ Set.range ((↑) : ℤ → ℂ)) :
    (∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      b k * (lidstonePolyOne k).eval z) atTop (𝓝 L)) →
    (∃ B : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℂ) ^ k * b k / (Real.pi : ℂ) ^ (2 * k)) atTop (𝓝 B)) := by
  rintro ⟨L, hL⟩
  have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 := by
    intro hsin
    rcases Complex.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    apply hz
    refine ⟨k, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heq : (Real.pi : ℂ) * z = (Real.pi : ℂ) * (k : ℂ) := by
      rw [hk, mul_comm]
    exact (mul_left_cancel₀ hpi heq).symm
  let c : ℂ := (2 / (Real.pi : ℂ)) * Complex.sin (Real.pi * z)
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hsin_ne
  let u : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * b k / (Real.pi : ℂ) ^ (2 * k)
  let R₁ : ℕ → ℂ := fun k ↦
    (-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) *
      ((lidstonePolyOne k).eval z -
        (-1 : ℂ) ^ k * (2 / (Real.pi : ℂ) ^ (2 * k + 1)) * Complex.sin (Real.pi * z))
  have hR₁_bd : ∀ k : ℕ, ‖R₁ k‖ ≤ Real.exp (3 * Real.pi * ‖z‖ / 2) * (4 / 9 : ℝ) ^ k :=
    fun k ↦ (norm_lidstoneRemainder_le k le_rfl).trans_eq (mul_comm _ _)
  have hR₁_zero : Tendsto R₁ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow0 : Tendsto (fun k : ℕ ↦ Real.exp (3 * Real.pi * ‖z‖ / 2) * (4 / 9 : ℝ) ^ k)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
          (Real.exp (3 * Real.pi * ‖z‖ / 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun _ ↦ norm_nonneg _) hR₁_bd
  have hfac_tend : Tendsto (fun k : ℕ ↦ c + R₁ k) atTop (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add hR₁_zero
  have hterm_zero : Tendsto (fun k : ℕ ↦ b k * (lidstonePolyOne k).eval z) atTop (𝓝 0) :=
    tendsto_zero_of_partialSum_tendsto hL
  have hsplit : ∀ k : ℕ, b k * (lidstonePolyOne k).eval z = u k * (c + R₁ k) :=
    fun k ↦ lidstonePolyOne_split_term b k z
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ b k * (lidstonePolyOne k).eval z / (c + R₁ k))
        atTop (𝓝 (0 / c)) := hterm_zero.div hfac_tend hc_ne
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hfac_tend.eventually_ne hc_ne] with k hk
    rw [hsplit k, mul_div_cancel_right₀ _ hk]
  obtain ⟨M, hM⟩ := hu_zero.norm.bddAbove_range
  have hrem_sum : Summable (fun k : ℕ ↦ u k * R₁ k) := by
    have hgeom : Summable (fun k : ℕ ↦ M * (Real.exp (3 * Real.pi * ‖z‖ / 2) * (4 / 9 : ℝ) ^ k)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left M
    refine (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    rw [norm_mul]
    exact mul_le_mul (hM ⟨k, rfl⟩) (hR₁_bd k) (norm_nonneg _)
      ((norm_nonneg (u 0)).trans (hM ⟨0, rfl⟩))
  have hrem_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u k * R₁ k)
      atTop (𝓝 (∑' k : ℕ, u k * R₁ k)) :=
    hrem_sum.hasSum.tendsto_sum_nat
  have huc_tend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u k * c)
      atTop (𝓝 (L - ∑' k : ℕ, u k * R₁ k)) := by
    have hsub := hL.sub hrem_tend
    refine hsub.congr fun N ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsplit k]
    ring
  refine ⟨(L - ∑' k : ℕ, u k * R₁ k) / c, ?_⟩
  have hdiv := huc_tend.div_const c
  refine hdiv.congr fun N ↦ ?_
  rw [← Finset.sum_mul, mul_div_cancel_right₀ _ hc_ne]

/-- **Whittaker's interpolation theorem (necessity)**: if either scalar series
$\sum_{k = 0}^{\infty} (-1)^k a_{2k} / \pi^{2k}$ or
$\sum_{k = 0}^{\infty} (-1)^k b_{2k} / \pi^{2k}$ diverges, then for every non-integral
$z \in \mathbb{C} \setminus \mathbb{Z}$, the two Lidstone series
$\sum_{k = 0}^{\infty} a_{2k} \Lambda_{2k, 0}(z)$ and
$\sum_{k = 0}^{\infty} b_{2k} \Lambda_{2k, 1}(z)$ cannot both converge. -/
theorem whittaker_lidstone_interpolation_necessary {a b : ℕ → ℂ}
    (hdiv : (¬ ∃ A : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * a k / (Real.pi : ℂ) ^ (2 * k)) atTop (𝓝 A)) ∨
      (¬ ∃ B : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * b k / (Real.pi : ℂ) ^ (2 * k)) atTop (𝓝 B)))
    {z : ℂ} (hz : z ∉ Set.range ((↑) : ℤ → ℂ)) :
    ¬ ((∃ L₀ : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        a k * (lidstonePolyZero k).eval z) atTop (𝓝 L₀)) ∧
      (∃ L₁ : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        b k * (lidstonePolyOne k).eval z) atTop (𝓝 L₁))) := by
  rintro ⟨hL₀, hL₁⟩
  rcases hdiv with ha_div | hb_div
  · apply ha_div
    have h1z : 1 - z ∉ Set.range ((↑) : ℤ → ℂ) := by
      rintro ⟨m, hm⟩
      apply hz
      refine ⟨1 - m, ?_⟩
      push_cast
      linear_combination -hm
    have hL₀' : ∃ L₀ : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        a k * (lidstonePolyOne k).eval (1 - z)) atTop (𝓝 L₀) := by
      simpa only [lidstonePolyZero_eval_eq_one_sub] using hL₀
    exact partialSum_one_series_conv_iff h1z hL₀'
  · exact hb_div (partialSum_one_series_conv_iff hz hL₁)

/-! ### Residues and contour integral formula for `Λ_{2n, 0}` -/

/-- Residue `\eqref{equation:residupsi}` of
$\zeta \mapsto \zeta^{-t - 1} \sinh(\zeta z) \coth(\zeta)$ at a nonzero pole
$\zeta = k \pi i$ ($k \in \mathbb{Z} \setminus \{0\}$):
$\mathrm{Res}_{k\pi i} = i^{-t} (k\pi)^{-t-1} \sin(k\pi z)$. -/
theorem residue_zpow_mul_sinh_mul_coth (t : ℤ) {k : ℤ} (hk : k ≠ 0) (z : ℂ) :
    TauCeti.Contour.residue
        (fun ζ : ℂ ↦ ζ ^ (-t - 1) * Complex.sinh (ζ * z) * (Complex.cosh ζ / Complex.sinh ζ))
        ((k : ℂ) * Real.pi * Complex.I) =
      Complex.I ^ (-t) * ((k : ℂ) * Real.pi) ^ (-t - 1) *
        Complex.sin ((k : ℂ) * Real.pi * z) := by
  let ζ₀ : ℂ := (k : ℂ) * Real.pi * Complex.I
  have hζ₀ : ζ₀ ≠ 0 := by
    dsimp [ζ₀]
    exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have heq : (fun ζ : ℂ ↦
      ζ ^ (-t - 1) * Complex.sinh (ζ * z) * (Complex.cosh ζ / Complex.sinh ζ)) =
      fun ζ : ℂ ↦ (ζ ^ (-t - 1) * Complex.sinh (ζ * z) * Complex.cosh ζ) / Complex.sinh ζ := by
    funext ζ
    ring
  rw [heq]
  have hg : AnalyticAt ℂ
      (fun ζ : ℂ ↦ ζ ^ (-t - 1) * Complex.sinh (ζ * z) * Complex.cosh ζ) ζ₀ :=
    ((analyticAt_id.zpow hζ₀).mul
      (Complex.analyticAt_sinh.comp (analyticAt_id.mul analyticAt_const))).mul
      Complex.analyticAt_cosh
  have hh0 : Complex.sinh ζ₀ = 0 := sinh_int_mul_pi_mul_I k
  have hh' : deriv Complex.sinh ζ₀ ≠ 0 := by
    rw [deriv_sinh_int_mul_pi_mul_I]
    exact zpow_ne_zero k (by norm_num)
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg Complex.analyticAt_sinh hh0 hh',
    deriv_sinh_int_mul_pi_mul_I, cosh_int_mul_pi_mul_I]
  have hmul_div : ∀ a : ℂ, a * (-1 : ℂ) ^ k / (-1 : ℂ) ^ k = a := fun a ↦
    mul_div_cancel_right₀ a (zpow_ne_zero k (by norm_num))
  rw [hmul_div]
  have hsinh : Complex.sinh (ζ₀ * z) = Complex.sin ((k : ℂ) * Real.pi * z) * Complex.I := by
    dsimp [ζ₀]
    rw [show (k : ℂ) * Real.pi * Complex.I * z = ((k : ℂ) * Real.pi * z) * Complex.I by ring,
      Complex.sinh_mul_I]
  have hzpow : ζ₀ ^ (-t - 1) = ((k : ℂ) * Real.pi) ^ (-t - 1) * Complex.I ^ (-t - 1) := by
    dsimp [ζ₀]
    exact mul_zpow ((k : ℂ) * Real.pi) Complex.I (-t - 1)
  have hzpowI : Complex.I ^ (-t - 1) * Complex.I = Complex.I ^ (-t) := by
    calc Complex.I ^ (-t - 1) * Complex.I
        = Complex.I ^ (-t - 1) * Complex.I ^ (1 : ℤ) := by rw [zpow_one]
      _ = Complex.I ^ ((-t - 1) + 1) := (zpow_add₀ Complex.I_ne_zero _ _).symm
      _ = Complex.I ^ (-t) := by ring_nf
  rw [hsinh, hzpow]
  calc ((k : ℂ) * Real.pi) ^ (-t - 1) * Complex.I ^ (-t - 1) *
        (Complex.sin ((k : ℂ) * Real.pi * z) * Complex.I)
      = (Complex.I ^ (-t - 1) * Complex.I) * ((k : ℂ) * Real.pi) ^ (-t - 1) *
          Complex.sin ((k : ℂ) * Real.pi * z) := by ring
    _ = Complex.I ^ (-t) * ((k : ℂ) * Real.pi) ^ (-t - 1) *
          Complex.sin ((k : ℂ) * Real.pi * z) := by rw [hzpowI]

/-- **Contour integral formula for $\Lambda_{2n, 0}(z)$ (`Prop:IntegralFormula2`)**: for every
$n \in \mathbb{N}$ ($t = 2n$), $K \in \mathbb{N}$, and $z \in \mathbb{C}$,
$\Lambda_{2n, 0}(z) = \frac{z^{2n}}{(2n)!} + (-1)^n \frac{2}{\pi^{2n + 1}} \sum_{k=1}^K
\frac{1}{k^{2n + 1}} \sin(k\pi z) - \frac{1}{2\pi i} \oint_{|\zeta| = (2K + 1)\pi/2}
\zeta^{-2n - 1} \sinh(\zeta z) \coth(\zeta) \,\mathrm{d}\zeta$. -/
theorem lidstonePolyZero_integral_formula (n K : ℕ) (z : ℂ) :
    (lidstonePolyZero n).eval z =
      z ^ (2 * n) / ((2 * n).factorial : ℂ) +
      (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) *
        (∑ k ∈ Finset.Icc 1 K,
          (1 / (k : ℂ) ^ (2 * n + 1)) * Complex.sin ((k : ℂ) * Real.pi * z)) -
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(0, ((2 * K + 1 : ℕ) : ℝ) * Real.pi / 2),
          ζ ^ (-(2 * n : ℤ) - 1) * Complex.sinh (ζ * z) * (Complex.cosh ζ / Complex.sinh ζ)) := by
  let R : ℝ := ((2 * K + 1 : ℕ) : ℝ) * Real.pi / 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_sinh_ne : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, Complex.sinh ζ ≠ 0 := by
    intro ζ hζ h0
    rcases (sinh_eq_zero_iff ζ).mp h0 with ⟨k, rfl⟩
    have hnorm : ‖(k : ℂ) * Real.pi * Complex.I‖ = |(k : ℝ)| * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have heq : |(k : ℝ)| * Real.pi = R := by
      rw [← hnorm, mem_sphere_zero_iff_norm.mp hζ]
    have hmul : (2 : ℝ) * |(k : ℝ)| = ((2 * K + 1 : ℕ) : ℝ) := by
      dsimp [R] at heq
      have h1 : (2 : ℝ) * |(k : ℝ)| * Real.pi = ((2 * K + 1 : ℕ) : ℝ) * Real.pi := by linarith
      exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hnat : 2 * Int.natAbs k = 2 * K + 1 := by
      have hcast : |(k : ℝ)| = (Int.natAbs k : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast] at hmul
      exact_mod_cast hmul
    omega
  have hform1 := lidstonePolyOne_integral_formula n K (1 - z)
  rw [← lidstonePolyZero_eval_eq_one_sub n z] at hform1
  have hsin_sum :
      (∑ k ∈ Finset.Icc 1 K,
        ((-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) *
          Complex.sin ((k : ℂ) * Real.pi * (1 - z))) =
      ∑ k ∈ Finset.Icc 1 K,
        (1 / (k : ℂ) ^ (2 * n + 1)) * Complex.sin ((k : ℂ) * Real.pi * z) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsin_k : Complex.sin ((k : ℂ) * Real.pi * (1 - z)) =
        (-1 : ℂ) ^ (k + 1) * Complex.sin ((k : ℂ) * Real.pi * z) := by
      have hsub : (k : ℂ) * Real.pi * (1 - z) = (k : ℂ) * Real.pi - (k : ℂ) * Real.pi * z := by
        ring
      have hsin_pi : Complex.sin ((k : ℂ) * Real.pi) = 0 :=
        Complex.sin_eq_zero_iff.mpr ⟨k, by simp⟩
      have hcos_pi : Complex.cos ((k : ℂ) * Real.pi) = (-1 : ℂ) ^ k := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
          Real.cos_nat_mul_pi k]
        simp
      rw [hsub, Complex.sin_sub, hsin_pi, zero_mul, zero_sub, hcos_pi, pow_succ, mul_neg_one]
      ring
    have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) *
          Complex.sin ((k : ℂ) * Real.pi * (1 - z))
        = ((-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) *
            ((-1 : ℂ) ^ (k + 1) * Complex.sin ((k : ℂ) * Real.pi * z)) := by rw [hsin_k]
      _ = ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) / (k : ℂ) ^ (2 * n + 1)) *
            Complex.sin ((k : ℂ) * Real.pi * z) := by ring
      _ = (1 / (k : ℂ) ^ (2 * n + 1)) * Complex.sin ((k : ℂ) * Real.pi * z) := by rw [hsign]
  have hcosh_int : (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C(0, R), ζ ^ (-(2 * n : ℤ) - 1) * Complex.cosh (ζ * z)) =
      z ^ (2 * n) / ((2 * n).factorial : ℂ) := by
    have hsplit : (∮ ζ in C(0, R), ζ ^ (-(2 * n : ℤ) - 1) * Complex.cosh (ζ * z)) =
        (2 : ℂ)⁻¹ * ((∮ ζ in C(0, R), Complex.exp (ζ * z) * ζ ^ (-(2 * n : ℤ) - 1)) +
         (∮ ζ in C(0, R), Complex.exp (ζ * (-z)) * ζ ^ (-(2 * n : ℤ) - 1))) := by
      have hc_add : ∀ w : ℂ, CircleIntegrable
          (fun ζ : ℂ ↦ Complex.exp (ζ * w) * ζ ^ (-(2 * n : ℤ) - 1)) 0 R := by
        intro w
        refine ContinuousOn.circleIntegrable hR_pos.le ?_
        refine (Complex.continuous_exp.comp
          (continuous_id.mul continuous_const)).continuousOn.mul ?_
        refine ContinuousOn.zpow₀ continuousOn_id _ fun ζ hζ ↦ Or.inl ?_
        exact norm_pos_iff.mp (by rw [id_eq, mem_sphere_zero_iff_norm.mp hζ]; exact hR_pos)
      rw [← circleIntegral.integral_add (hc_add z) (hc_add (-z)), ← smul_eq_mul (2 : ℂ)⁻¹,
        ← circleIntegral.integral_smul]
      refine circleIntegral.integral_congr hR_pos.le fun ζ _ ↦ ?_
      have hcosh : ∀ w : ℂ, Complex.cosh w = (Complex.exp w + Complex.exp (-w)) / 2 :=
        fun _ ↦ rfl
      rw [smul_eq_mul, hcosh (ζ * z), mul_neg]
      ring
    have hexp : -(2 * (n : ℤ)) - 1 = -((2 * n : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [hsplit, hexp, mul_left_comm, mul_add,
      Complex.circleIntegral_cexp_mul_zpow hR_pos z (2 * n),
      Complex.circleIntegral_cexp_mul_zpow hR_pos (-z) (2 * n)]
    rw [neg_pow, show (-1 : ℂ) ^ (2 * n) = 1 by simp, one_mul]
    ring
  have hc_cosh : CircleIntegrable
      (fun ζ : ℂ ↦ ζ ^ (-(2 * n : ℤ) - 1) * Complex.cosh (ζ * z)) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    refine (ContinuousOn.zpow₀ continuousOn_id _ fun ζ hζ ↦ Or.inl ?_).mul
      (Complex.continuous_cosh.comp (continuous_id.mul continuous_const)).continuousOn
    exact norm_pos_iff.mp (by rw [id_eq, mem_sphere_zero_iff_norm.mp hζ]; exact hR_pos)
  have hc_coth : CircleIntegrable
      (fun ζ : ℂ ↦ ζ ^ (-(2 * n : ℤ) - 1) * Complex.sinh (ζ * z) *
        (Complex.cosh ζ / Complex.sinh ζ)) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    refine ((ContinuousOn.zpow₀ continuousOn_id _ fun ζ hζ ↦ Or.inl ?_).mul
      (Complex.continuous_sinh.comp (continuous_id.mul continuous_const)).continuousOn).mul ?_
    · exact norm_pos_iff.mp (by rw [id_eq, mem_sphere_zero_iff_norm.mp hζ]; exact hR_pos)
    · exact Complex.continuous_cosh.continuousOn.div Complex.continuous_sinh.continuousOn
        fun ζ hζ ↦ hR_sinh_ne ζ hζ
  have hint_sub : (∮ ζ in C(0, R),
        ζ ^ (-(2 * n : ℤ) - 1) * (Complex.sinh (ζ * (1 - z)) / Complex.sinh ζ)) =
      (∮ ζ in C(0, R), ζ ^ (-(2 * n : ℤ) - 1) * Complex.cosh (ζ * z)) -
      (∮ ζ in C(0, R), ζ ^ (-(2 * n : ℤ) - 1) * Complex.sinh (ζ * z) *
        (Complex.cosh ζ / Complex.sinh ζ)) := by
    rw [← circleIntegral.integral_sub hc_cosh hc_coth]
    refine circleIntegral.integral_congr hR_pos.le fun ζ hζ ↦ ?_
    rw [sinh_mul_one_sub_div_sinh_eq (hR_sinh_ne ζ hζ)]
    ring
  have hform2 : (lidstonePolyZero n).eval z =
      (-1 : ℂ) ^ n * (2 / (Real.pi : ℂ) ^ (2 * n + 1)) *
        (∑ k ∈ Finset.Icc 1 K,
          (1 / (k : ℂ) ^ (2 * n + 1)) * Complex.sin ((k : ℂ) * Real.pi * z)) +
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(0, R),
          ζ ^ (-(2 * n : ℤ) - 1) * (Complex.sinh (ζ * (1 - z)) / Complex.sinh ζ)) := by
    rw [← hsin_sum]
    exact hform1
  rw [hform2, hint_sub, mul_sub, hcosh_int]
  ring

end Papers.arxiv_2303_04514.Lidstone
